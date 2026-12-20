"""Native multi-row transfer regression: real SQLite, HTTP, process crash, and keyed recovery.

Run after building ralc; receipts are written to a new --out directory. This is
finite execution evidence, not proof of compiler/SQLite or power-loss safety.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import selectors
import signal
import sqlite3
import subprocess
import time
import urllib.error
import urllib.request

ROOT = Path(__file__).resolve().parents[2]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--compiler', type=Path, default=ROOT / 'target/debug/ralc')
    parser.add_argument('--out', type=Path, required=True)
    options = parser.parse_args()
    out = options.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    binary, database = out / 'transfer', out / 'transfer.sqlite'
    records, servers, logs = [], [], []

    def command(*args):
        result = subprocess.run(list(map(str, args)), capture_output=True, text=True, timeout=300)
        records.append({'command': list(map(str, args)), 'exit': result.returncode,
                        'stdout': result.stdout, 'stderr': result.stderr})
        assert result.returncode == 0, (args, result.stderr)

    def native(executable, db, route, payload):
        result = subprocess.run([str(executable), 'call', str(db), route, json.dumps(payload)],
                                capture_output=True, text=True, timeout=30)
        records.append({'native': route, 'exit': result.returncode, 'stdout': result.stdout,
                        'stderr': result.stderr})
        assert result.returncode == 0, (route, result.stderr)
        return json.loads(result.stdout)

    def start():
        logfile = (out / f'server-{len(logs)}.stderr').open('w')
        logs.append(logfile)
        server = subprocess.Popen([str(binary), 'serve', str(database), '127.0.0.1:0'],
                                  stdout=subprocess.PIPE, stderr=logfile, text=True)
        servers.append(server)
        with selectors.DefaultSelector() as selector:
            selector.register(server.stdout, selectors.EVENT_READ)
            assert selector.select(15), 'server startup deadline'
            address = server.stdout.readline().strip()
        assert address.startswith('127.0.0.1:')
        return f'http://{address}'

    def request(base, method, route, payload=None):
        data = payload if isinstance(payload, bytes) else json.dumps(payload).encode() if payload is not None else None
        action = urllib.request.Request(base + route, data=data, method=method,
                                        headers={'Content-Type': 'application/json'})
        try:
            response = urllib.request.urlopen(action, timeout=20)
        except urllib.error.HTTPError as error:
            response = error
        with response:
            result = response.status, json.loads(response.read())
        records.append({'method': method, 'route': route, 'status': result[0], 'response': result[1]})
        return result

    def values():
        with sqlite3.connect(database) as db:
            return db.execute('SELECT id,balance FROM Account ORDER BY id').fetchall()

    def transfer(base, key, amount, event=None, inbox=None):
        payload = {'key': key, 'rows': {'from': 1, 'to': 2}, 'args': {'amount': amount}}
        if event is not None:
            payload['outbox'] = {'id': event, 'payload': 'dispatch:shipment'}
        if inbox is not None:
            payload['inbox'] = inbox
        return request(base, 'POST', '/transactions/transfer', payload)

    try:
        command(options.compiler.resolve(strict=True), 'build', ROOT / 'examples/transfer.ral', '-o', binary)
        command(binary, 'init', database)
        base, other = start(), start()
        for row, balance in [(1, 70), (2, 30)]:
            assert request(base, 'POST', f'/Account/{row}', {'balance': balance})[0] == 201
        initial = transfer(base, 'transfer-1', 10, 'event-1', 'inbox-1')
        assert initial == (200, {'from': {'id': 1, 'balance': 60}, 'to': {'id': 2, 'balance': 40}})
        assert transfer(other, 'transfer-1', 10, 'event-1', 'inbox-1') == initial
        assert request(base, 'POST', '/transactions/transfer/status/transfer-1', {'from': 1, 'to': 2}) == \
            (200, {'status': 'committed', 'result': initial[1]})
        assert transfer(base, 'transfer-1', 11)[1]['error']['code'] == 'key_conflict'
        assert transfer(base, 'transfer-2', 10, inbox='inbox-1')[1]['error']['code'] == 'event_conflict'
        assert transfer(base, 'insufficient', 61)[1]['error']['code'] == 'guard_rejected'
        assert transfer(base, 'insufficient', 1)[0] == 200  # Rejection did not consume key.
        assert values() == [(1, 59), (2, 41)]
        with sqlite3.connect(database) as db:
            assert db.execute('SELECT event_id,payload,delivered FROM ral_internal_outbox').fetchall() == \
                [('event-1', 'dispatch:shipment', 0)]
            assert db.execute('SELECT count(*) FROM ral_internal_inbox').fetchone() == (1,)

        # Two servers contend for the same SQLite writer lock; all distinct
        # successful transfers conserve the sum, and one key applies once.
        with ThreadPoolExecutor(max_workers=12) as pool:
            results = list(pool.map(lambda i: transfer(base if i % 2 else other, 'concurrent', 2), range(12)))
        assert results == [results[0]] * 12 and results[0][0] == 200
        with ThreadPoolExecutor(max_workers=8) as pool:
            results = list(pool.map(lambda i: transfer(base if i % 2 else other, f'other-{i}', 1), range(8)))
        assert all(status == 200 for status, _ in results)
        assert values() == [(1, 49), (2, 51)]

        # Block stdout after the native call committed, then kill it before it
        # can publish the response. This probes the real lost-response boundary.
        read_fd, write_fd = os.pipe()
        child = None
        try:
            os.set_blocking(write_fd, False)
            while True:
                try:
                    os.write(write_fd, b'x' * 65536)
                except BlockingIOError:
                    break
            os.set_blocking(write_fd, True)
            payload = json.dumps({'key': 'lost-response', 'rows': {'from': 1, 'to': 2},
                                  'args': {'amount': 3},
                                  'outbox': {'id': 'event-lost', 'payload': 'dispatch:lost'}})
            child = subprocess.Popen([str(binary), 'call', str(database), '/transactions/transfer', payload],
                                     stdout=write_fd, stderr=subprocess.PIPE)
            os.close(write_fd)
            write_fd = -1
            deadline = time.monotonic() + 15
            while values() != [(1, 46), (2, 54)]:
                assert child.poll() is None and time.monotonic() < deadline, 'commit did not become visible'
                time.sleep(0.01)
            assert child.poll() is None, 'response was not blocked after commit'
            child.kill()
            assert child.wait(timeout=5) == -signal.SIGKILL
            records.append({'scenario': 'commit-then-sigkill-before-response', 'passed': True})
        finally:
            if child is not None:
                if child.poll() is None:
                    child.kill()
                child.wait(timeout=5)
                child.stderr.close()
            os.close(read_fd)
            if write_fd >= 0:
                os.close(write_fd)
        for server in servers:
            server.terminate()
            server.wait(timeout=10)
        restarted = start()
        assert transfer(restarted, 'lost-response', 3, 'event-lost')[1]['error']['code'] == 'key_conflict'
        assert request(restarted, 'POST', '/transactions/transfer', payload.encode()) == \
            (200, {'from': {'id': 1, 'balance': 46}, 'to': {'id': 2, 'balance': 54}})
        assert values() == [(1, 46), (2, 54)]
        with sqlite3.connect(database) as db:
            assert db.execute('SELECT count(*) FROM ral_internal_outbox WHERE event_id = ?', ('event-lost',)).fetchone() == (1,)
            assert db.execute('PRAGMA integrity_check').fetchone() == ('ok',)
        reserve_binary, reserve_db = out / 'reservation', out / 'reservation.sqlite'
        command(options.compiler.resolve(strict=True), 'build', ROOT / 'examples/reservation-atomic.ral',
                '-o', reserve_binary)
        command(reserve_binary, 'init', reserve_db)
        native(reserve_binary, reserve_db, '/Stock/1', {'available': 9})
        native(reserve_binary, reserve_db, '/Reservation/2', {'held': 1})
        reserve = {'key': 'reservation-1', 'rows': {'stock': 1, 'reservation': 2},
                   'args': {'units': 4}, 'outbox': {'id': 'reservation-event', 'payload': 'reserved'}}
        first_reservation = native(reserve_binary, reserve_db, '/transactions/reserve', reserve)
        assert first_reservation['stock']['available'] == 5
        assert first_reservation['reservation']['held'] == 5
        assert native(reserve_binary, reserve_db, '/transactions/reserve', reserve) == first_reservation
        with sqlite3.connect(reserve_db) as db:
            assert db.execute('SELECT (SELECT available FROM Stock WHERE id=1) + '
                              '(SELECT held FROM Reservation WHERE id=2)').fetchone() == (10,)
            assert db.execute('SELECT count(*) FROM ral_internal_outbox').fetchone() == (1,)
        records.append({'scenario': 'native-cross-table-reservation-and-outbox-replay', 'passed': True})
        (out / 'result.json').write_text(json.dumps({'passed': True, 'records': records}, indent=2) + '\n')
        print(json.dumps({'passed': True, 'receipts': str(out)}))
    finally:
        for server in servers:
            if server.poll() is None:
                server.terminate()
                server.wait(timeout=10)
            server.stdout.close()
        for logfile in logs:
            logfile.close()


if __name__ == '__main__':
    main()
