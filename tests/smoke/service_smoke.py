"""Exercise an actual generated, authenticated inventory service and retain secret-free receipts.

Usage: python3 tests/smoke/service_smoke.py --compiler target/debug/ralc --out verification/service-RUN
The receipt deliberately contains no bearer headers, tokens, auth-file bytes, or environment.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
from http.client import HTTPConnection
import json
import os
from pathlib import Path
import secrets
import selectors
import signal
import socket
import sqlite3
import subprocess
import tempfile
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
    compiler = options.compiler.resolve(strict=True)
    binary, db = out / 'service-inventory', out / 'inventory.sqlite'
    records, servers = [], []
    private = tempfile.TemporaryDirectory(prefix='ral-service-credentials-')
    secret_path = Path(private.name)
    owner1, owner2, replacement = (secrets.token_urlsafe(48) for _ in range(3))
    clean_env = os.environ.copy()
    clean_env.pop('RAL_AUTH_FILE', None)
    clean_env.pop('RAL_AUTH_TOKEN', None)
    passed = False

    def credential_file(name, entries, *, mode=0o600):
        path = secret_path / name
        descriptor = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o600)
        with os.fdopen(descriptor, 'w') as stream:
            json.dump({'credentials': entries}, stream)
        os.chmod(path, mode)
        return path

    def environment(auth_file=None, token=None):
        result = clean_env.copy()
        if auth_file is not None:
            result['RAL_AUTH_FILE'] = str(auth_file)
        if token is not None:
            result['RAL_AUTH_TOKEN'] = token
        return result

    def command(label, arguments, env=None, success=True, expected=None):
        result = subprocess.run([str(value) for value in arguments], env=env or clean_env,
                                capture_output=True, text=True, timeout=300)
        records.append({'command': label, 'exit': result.returncode,
                        'output': json.loads(result.stdout) if expected is not None and result.returncode == 0 else None})
        assert (result.returncode == 0) == success, label
        if expected is not None:
            assert json.loads(result.stdout) == expected, label
        elif not success:
            assert not result.stdout, label
        return result

    def launch(auth_file):
        process = subprocess.Popen([str(binary), 'serve', str(db), '127.0.0.1:0'],
                                   env=environment(auth_file), stdout=subprocess.PIPE,
                                   stderr=subprocess.DEVNULL, text=True)
        servers.append(process)
        with selectors.DefaultSelector() as selector:
            selector.register(process.stdout, selectors.EVENT_READ)
            assert selector.select(10), 'protected server startup timed out'
            address = process.stdout.readline().strip()
        assert address.startswith('127.0.0.1:') and address[10:].isdigit(), 'invalid server address'
        assert process.poll() is None, 'server exited before first request'
        return 'http://' + address

    def denied_start(label, auth_file):
        process = subprocess.Popen([str(binary), 'serve', str(db), '127.0.0.1:0'],
                                   env=environment(auth_file), stdout=subprocess.PIPE,
                                   stderr=subprocess.DEVNULL, text=True)
        servers.append(process)
        with selectors.DefaultSelector() as selector:
            selector.register(process.stdout, selectors.EVENT_READ)
            assert selector.select(6), label + ': insecure configuration hung instead of failing'
            assert not process.stdout.readline(), label + ': protected server became ready'
        assert process.wait(timeout=5) != 0, label
        records.append({'scenario': label, 'ready': False, 'exit_nonzero': True})

    def stop(process):
        if process.poll() is None:
            process.terminate()
            try:
                process.wait(timeout=8)
            except subprocess.TimeoutExpired:
                process.kill()
                process.wait(timeout=5)
        if process.stdout:
            process.stdout.close()

    def http(base, label, method, route, body=None, token=None, extra=None):
        data = body if isinstance(body, bytes) else json.dumps(body).encode() if body is not None else None
        headers = {'Content-Type': 'application/json'}
        if token is not None:
            headers['Authorization'] = 'Bearer ' + token
        if extra:
            headers.update(extra)
        request = urllib.request.Request(base + route, data=data, method=method, headers=headers)
        try:
            response = urllib.request.urlopen(request, timeout=15)
        except urllib.error.HTTPError as error:
            response = error
        with response:
            status = response.status
            payload = json.loads(response.read())
        # Error messages can contain rejected input; never persist them or headers.
        receipt = {'http': label, 'status': status}
        if status < 400:
            receipt['row'] = payload
        else:
            assert set(payload) == {'error'} and set(payload['error']) == {'code', 'message'}, label + ': error disclosed extra data'
            receipt['error_code'] = payload['error']['code']
        records.append(receipt)
        return status, payload if status < 400 else receipt['error_code']

    def expect(base, label, method, route, body, token, status, code=None, extra=None):
        actual, payload = http(base, label, method, route, body, token, extra)
        assert actual == status and (code is None or payload == code), label
        return payload

    def duplicate_header(base, label, route, body, second_token):
        host, port = base.removeprefix('http://').split(':')
        connection = HTTPConnection(host, int(port), timeout=10)
        try:
            connection.putrequest('POST', route)
            connection.putheader('Authorization', 'Bearer ' + owner1)
            connection.putheader('Authorization', 'Bearer ' + second_token)
            connection.putheader('Content-Type', 'application/json')
            connection.putheader('Content-Length', str(len(body)))
            connection.endheaders(body)
            response = connection.getresponse()
            status = response.status
            payload = json.loads(response.read())
        finally:
            connection.close()
        records.append({'http': label, 'status': status, 'error_code': payload['error']['code']})
        assert status == 401 and payload['error']['code'] == 'unauthorized', label

    def truncated(base, route):
        host, port = base.removeprefix('http://').split(':')
        content = b'{"key":"truncated","args":{"q":1}}'
        with socket.create_connection((host, int(port)), timeout=10) as stream:
            stream.settimeout(5)
            stream.sendall(('POST ' + route + ' HTTP/1.1\r\nHost: localhost\r\n'
                            + 'Authorization: Bearer ' + owner1 + '\r\nContent-Type: application/json\r\n'
                            + 'Content-Length: ' + str(len(content) + 6) + '\r\nConnection: close\r\n\r\n').encode()
                           + content)
            stream.shutdown(socket.SHUT_WR)
            try:
                response = stream.recv(4096)
            except (socket.timeout, ConnectionResetError):
                response = b''
        status = int(response.split(b' ', 2)[1]) if response.startswith(b'HTTP/') else None
        records.append({'http': 'truncated-body', 'status': status})
        assert status is None or status >= 400, 'truncated request unexpectedly succeeded'

    def row(owner, id, stock, reserved=0, total=None, status='Open'):
        return {'id': id, 'owner_id': owner, 'stock': stock, 'reserved': reserved,
                'total': stock + reserved if total is None else total, 'status': status}

    def fields(value):
        return {key: value for key, value in value.items() if key != 'id'}

    def stored():
        with sqlite3.connect(db) as connection:
            rows = connection.execute('SELECT id,owner_id,stock,reserved,total,status FROM Inventory ORDER BY id').fetchall()
            entries = connection.execute('SELECT "key",table_name,row_id,transition_name,params,output '
                                         'FROM ral_internal_operations ORDER BY "key"').fetchall()
            assert connection.execute('PRAGMA integrity_check').fetchone() == ('ok',)
        ledger = [(key, table, target, transition, bytes(params).hex(), json.loads(output))
                  for key, table, target, transition, params, output in entries]
        return rows, ledger

    def checkpoint(label, expected_rows, expected_ledger):
        rows, ledger = stored()
        assert rows == sorted(expected_rows), label + ': rows'
        assert ledger == sorted(expected_ledger), label + ': ledger'
        assert all(stock + reserved == total and stock >= 0 and reserved >= 0
                   for _, _, stock, reserved, total, _ in rows), label + ': conservation'
        records.append({'scenario': label, 'rows': rows, 'ledger': ledger})

    def entry(key, id, quantity, output):
        return (key, 'Inventory', id, 'reserve', quantity.to_bytes(8, 'big', signed=True).hex(), output)

    try:
        command('build-native-service', [compiler, 'build', ROOT / 'examples/service-inventory.ral', '-o', binary])
        command('initialize-sqlite', [binary, 'init', db])
        auth = credential_file('valid.json', [{'token': owner1, 'subject': 1},
                                               {'token': owner2, 'subject': 2}])
        denied_start('missing-auth-file', None)
        denied_start('nonexistent-auth-file', secret_path / 'not-created.json')
        insecure = credential_file('world-readable.json', [{'token': owner1, 'subject': 1}], mode=0o644)
        denied_start('insecure-auth-file', insecure)
        malformed = secret_path / 'malformed.json'
        descriptor = os.open(malformed, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o600)
        with os.fdopen(descriptor, 'w') as stream:
            stream.write('{"credentials":[')
        denied_start('malformed-auth-file', malformed)
        for name, entries in [
            ('empty', []), ('duplicate-token', [{'token': owner1, 'subject': 1}, {'token': owner1, 'subject': 2}]),
            ('short-token', [{'token': 'short', 'subject': 1}]),
            ('negative-subject', [{'token': owner1, 'subject': -1}]),
            ('unknown-field', [{'token': owner1, 'subject': 1, 'extra': 0}]),
        ]:
            denied_start('invalid-auth-' + name, credential_file(name + '.json', entries))
        base, other = launch(auth), launch(auth)
        initial = {11: row(1, 11, 3), 22: row(2, 22, 3),
                   33: row(1, 33, 1), 44: row(1, 44, 2)}
        expect(base, 'missing-auth-create', 'POST', '/Inventory/11', fields(initial[11]), None, 401, 'unauthorized')
        expect(base, 'bad-auth-create', 'POST', '/Inventory/11', fields(initial[11]), 'invalid-credential', 401, 'unauthorized')
        expect(base, 'malformed-authorization', 'POST', '/Inventory/11', fields(initial[11]), None,
               401, 'unauthorized', {'Authorization': 'Basic unsupported'})
        expect(base, 'spoofed-owner-without-auth', 'POST', '/Inventory/11', fields(initial[11]), None,
               401, 'unauthorized', {'X-Owner-Id': '1', 'X-Principal': '1', 'X-Forwarded-User': '1'})
        duplicate_header(base, 'duplicate-raw-authorization', '/Inventory/11',
                         json.dumps(fields(initial[11])).encode(), owner2)
        duplicate_header(base, 'duplicate-identical-authorization', '/Inventory/11',
                         json.dumps(fields(initial[11])).encode(), owner1)
        checkpoint('no-unauthenticated-effects', [], [])
        for id, token in [(11, owner1), (22, owner2), (33, owner1), (44, owner1)]:
            assert expect(base, 'create-' + str(id), 'POST', '/Inventory/' + str(id),
                          fields(initial[id]), token, 201) == initial[id]
            assert expect(other, 'read-' + str(id), 'GET', '/Inventory/' + str(id), None, token, 200) == initial[id]
        checkpoint('two-owners-created', [(id, r['owner_id'], r['stock'], 0, r['total'], 0)
                                           for id, r in initial.items()], [])

        reserve11 = {'key': 'historical', 'args': {'q': 1}}
        for label, method, route, body in [
            ('cross-owner-read', 'GET', '/Inventory/11', None),
            ('cross-owner-create-existing', 'POST', '/Inventory/11', fields(row(2, 11, 3))),
            ('cross-owner-create-new', 'POST', '/Inventory/55', fields(row(1, 55, 1))),
            ('cross-owner-reserve', 'POST', '/Inventory/11/reserve', reserve11),
            ('cross-owner-close', 'POST', '/Inventory/11/close', {}),
        ]:
            expect(other, label, method, route, body, owner2, 403, 'forbidden',
                   {'X-Owner-Id': '1', 'X-Principal': '1', 'X-Forwarded-User': '1'})
        expect(base, 'owner-spoofed-create', 'POST', '/Inventory/55', fields(row(2, 55, 1)),
               owner1, 403, 'forbidden', {'X-Owner-Id': '2'})
        expect(base, 'missing-auth-read', 'GET', '/Inventory/11', None, None, 401, 'unauthorized')
        expect(base, 'missing-auth-write', 'POST', '/Inventory/11/reserve', reserve11, None, 401, 'unauthorized')
        expect(base, 'invalid-id', 'GET', '/Inventory/-1', None, owner1, 400, 'invalid_input')
        expect(base, 'owner-id-out-of-range', 'POST', '/Inventory/55', fields(row(0, 55, 1)),
               owner1, 400, 'invalid_input')
        expect(base, 'stock-out-of-range', 'POST', '/Inventory/55', fields(row(1, 55, -1)),
               owner1, 400, 'invalid_input')
        expect(base, 'unknown-route', 'POST', '/Inventory/11/no_such_transition', {}, owner1, 404, 'not_found')
        expect(base, 'out-of-range-quantity', 'POST', '/Inventory/11/reserve',
               {'key': 'out-of-range', 'args': {'q': 1000001}}, owner1, 400, 'invalid_input')
        checkpoint('denials-did-not-write-or-consume-key',
                   [(id, r['owner_id'], r['stock'], 0, r['total'], 0) for id, r in initial.items()], [])

        historical = row(1, 11, 2, 1, 3)
        assert expect(base, 'first-keyed-reservation', 'POST', '/Inventory/11/reserve', reserve11,
                      owner1, 200) == historical
        ledger = [entry('historical', 11, 1, historical)]
        expect(other, 'cross-owner-historical-replay', 'POST', '/Inventory/11/reserve', reserve11,
               owner2, 403, 'forbidden')
        expect(other, 'cross-owner-historical-different-args', 'POST', '/Inventory/11/reserve',
               {'key': 'historical', 'args': {'q': 2}}, owner2, 403, 'forbidden')
        expect(base, 'same-key-different-args', 'POST', '/Inventory/11/reserve',
               {'key': 'historical', 'args': {'q': 2}}, owner1, 409, 'key_conflict')
        expect(base, 'same-key-different-authorized-target', 'POST', '/Inventory/33/reserve',
               reserve11, owner1, 409, 'key_conflict')
        expect(base, 'same-key-other-owner-target', 'POST', '/Inventory/22/reserve',
               reserve11, owner1, 403, 'forbidden')
        expect(other, 'same-key-other-authorized-owner-target', 'POST', '/Inventory/22/reserve',
               reserve11, owner2, 409, 'key_conflict')
        expect(other, 'zero-quantity-guard', 'POST', '/Inventory/22/reserve',
               {'key': 'zero-rejected', 'args': {'q': 0}}, owner2, 409, 'guard_rejected')
        expect(base, 'close-owner1', 'POST', '/Inventory/11/close', {}, owner1, 200)
        historical_closed = row(1, 11, 2, 1, 3, 'Closed')
        assert expect(other, 'historical-result-after-close', 'POST', '/Inventory/11/reserve',
                      reserve11, owner1, 200) == historical
        expect(base, 'cross-owner-replay-after-close', 'POST', '/Inventory/11/reserve',
               reserve11, owner2, 403, 'forbidden')
        expect(base, 'new-reservation-after-close', 'POST', '/Inventory/11/reserve',
               {'key': 'closed-rejected', 'args': {'q': 1}}, owner1, 409, 'guard_rejected')
        checkpoint('historical-replay-never-bypasses-owner',
                   [(11, 1, 2, 1, 3, 1), (22, 2, 3, 0, 3, 0),
                    (33, 1, 1, 0, 1, 0), (44, 1, 2, 0, 2, 0)], ledger)

        invalid_bodies = [
            ('malformed', b'{"key":'),
            ('duplicate-envelope', b'{"key":"bad","key":"other","args":{"q":1}}'),
            ('duplicate-escaped-args', b'{"key":"bad","args":{"q":1,"\\u0071":1}}'),
            ('duplicate-envelope-args', b'{"key":"bad","args":{"q":1},"args":{"q":1}}'),
            ('unknown-field', b'{"key":"bad","args":{"q":1},"extra":0}'),
            ('trailing-json', b'{"key":"bad","args":{"q":1}} {}'),
            ('wrong-type', b'{"key":"bad","args":{"q":true}}'),
        ]
        for label, data in invalid_bodies:
            expect(base, 'invalid-keyed-' + label, 'POST', '/Inventory/33/reserve', data,
                   owner1, 400, 'invalid_input')
        expect(base, 'oversized-keyed-json', 'POST', '/Inventory/33/reserve', b' ' * 65537,
               owner1, 413, 'body_too_large')
        expect(base, 'duplicate-create-json', 'POST', '/Inventory/55',
               b'{"owner_id":1,"owner_id":1,"stock":1,"reserved":0,"total":1,"status":"Open"}',
               owner1, 400, 'invalid_input')
        expect(base, 'oversized-create-json', 'POST', '/Inventory/55', b' ' * 65537,
               owner1, 413, 'body_too_large')
        truncated(base, '/Inventory/33/reserve')
        checkpoint('invalid-input-does-not-mutate-or-claim-keys',
                   [(11, 1, 2, 1, 3, 1), (22, 2, 3, 0, 3, 0),
                    (33, 1, 1, 0, 1, 0), (44, 1, 2, 0, 2, 0)], ledger)

        def same_key(index):
            return http(base if index % 2 else other, 'same-key-concurrent-' + str(index), 'POST',
                        '/Inventory/33/reserve', {'key': 'concurrent', 'args': {'q': 1}}, owner1)

        with ThreadPoolExecutor(max_workers=12) as pool:
            same_results = list(pool.map(same_key, range(12)))
        result33 = row(1, 33, 0, 1, 1)
        assert same_results == [(200, result33)] * 12, 'same-key race had more than one effect'
        ledger.append(entry('concurrent', 33, 1, result33))
        checkpoint('same-key-single-effect', [(11, 1, 2, 1, 3, 1), (22, 2, 3, 0, 3, 0),
                                              (33, 1, 0, 1, 1, 0), (44, 1, 2, 0, 2, 0)], ledger)

        def compete(index):
            id, token, key = (44, owner1, 'owner1-' + str(index)) if index < 8 else (
                22, owner2, 'owner2-' + str(index - 8))
            return id, key, http(base if index % 2 else other, 'distinct-key-' + str(index),
                                 'POST', '/Inventory/' + str(id) + '/reserve',
                                 {'key': key, 'args': {'q': 1}}, token)

        with ThreadPoolExecutor(max_workers=14) as pool:
            outcomes = list(pool.map(compete, range(16)))
        for id, stock, total in [(44, 2, 2), (22, 3, 3)]:
            successes = [(key, result) for target, key, (status, result) in outcomes
                         if target == id and status == 200]
            rejected = [(key, result) for target, key, (status, result) in outcomes
                        if target == id and status != 200]
            assert len(successes) == stock and all(code == 'guard_rejected' for _, code in rejected), id
            assert sorted(result['stock'] for _, result in successes) == list(range(stock)), id
            for key, result in successes:
                assert result['owner_id'] == (1 if id == 44 else 2) and result['total'] == total, key
                ledger.append(entry(key, id, 1, result))
        checkpoint('distinct-keys-no-oversell-independent-owners',
                   [(11, 1, 2, 1, 3, 1), (22, 2, 0, 3, 3, 0),
                    (33, 1, 0, 1, 1, 0), (44, 1, 0, 2, 2, 0)], ledger)
        for id, token, expected in [(11, owner1, historical_closed), (22, owner2, row(2, 22, 0, 3, 3)),
                                    (33, owner1, result33), (44, owner1, row(1, 44, 0, 2, 2))]:
            assert expect(other, 'exact-final-read-' + str(id), 'GET', '/Inventory/' + str(id),
                          None, token, 200) == expected

        cli = [binary, 'call', db, '/Inventory/11/reserve', json.dumps(reserve11)]
        command('cli-missing-config', cli, success=False)
        command('cli-missing-token', cli, env=environment(auth), success=False)
        command('cli-bad-token', cli, env=environment(auth, 'invalid-credential'), success=False)
        command('cli-cross-owner-replay', cli, env=environment(auth, owner2), success=False)
        command('cli-authorized-historical-replay', cli, env=environment(auth, owner1), expected=historical)
        checkpoint('protected-cli-preserves-state',
                   [(11, 1, 2, 1, 3, 1), (22, 2, 0, 3, 3, 0),
                    (33, 1, 0, 1, 1, 0), (44, 1, 0, 2, 2, 0)], ledger)

        crash_initial = row(1, 77, 1)
        assert expect(base, 'create-crash-target', 'POST', '/Inventory/77', fields(crash_initial),
                      owner1, 201) == crash_initial
        crash_result = row(1, 77, 0, 1, 1)
        crash_request = {'key': 'commit-before-response', 'args': {'q': 1}}
        read_fd, write_fd = os.pipe()
        child = None
        filler = 0
        try:
            os.set_blocking(write_fd, False)
            while True:
                try:
                    filler += os.write(write_fd, b'x' * 65536)
                except BlockingIOError:
                    break
            os.set_blocking(write_fd, True)
            child = subprocess.Popen([str(binary), 'call', str(db), '/Inventory/77/reserve',
                                      json.dumps(crash_request)], env=environment(auth, owner1),
                                     stdout=write_fd, stderr=subprocess.DEVNULL)
            os.close(write_fd)
            write_fd = -1
            deadline = time.monotonic() + 15
            while True:
                rows, entries = stored()
                if (77, 1, 0, 1, 1, 0) in rows:
                    assert entry('commit-before-response', 77, 1, crash_result) in entries, 'crash ledger missing'
                    break
                assert child.poll() is None and time.monotonic() < deadline, 'call failed before durable commit'
                time.sleep(0.01)
            assert child.poll() is None, 'CLI published response before simulated crash'
            child.kill()
            assert child.wait(timeout=5) == -signal.SIGKILL, 'CLI did not die after commit'
            received = bytearray()
            while True:
                chunk = os.read(read_fd, 65536)
                if not chunk:
                    break
                received.extend(chunk)
            assert len(received) == filler, 'response escaped before SIGKILL'
            records.append({'scenario': 'protected-cli-sigkill-after-commit-before-response',
                            'exit': child.returncode, 'response_bytes': 0,
                            'row': crash_result, 'passed': True})
        finally:
            if child is not None:
                if child.poll() is None:
                    child.kill()
                child.wait(timeout=5)
            os.close(read_fd)
            if write_fd >= 0:
                os.close(write_fd)
        ledger.append(entry('commit-before-response', 77, 1, crash_result))
        checkpoint('crash-committed-once-no-response',
                   [(11, 1, 2, 1, 3, 1), (22, 2, 0, 3, 3, 0),
                    (33, 1, 0, 1, 1, 0), (44, 1, 0, 2, 2, 0), (77, 1, 0, 1, 1, 0)], ledger)
        expect(base, 'cross-owner-crash-ledger-replay', 'POST', '/Inventory/77/reserve',
               crash_request, owner2, 403, 'forbidden')

        for process in servers:
            stop(process)
        rotated = credential_file('rotated.json', [{'token': replacement, 'subject': 1},
                                                   {'token': owner2, 'subject': 2}])
        restarted = launch(rotated)
        expect(restarted, 'revoked-old-token', 'GET', '/Inventory/11', None, owner1, 401, 'unauthorized')
        command('cli-revoked-token', cli, env=environment(rotated, owner1), success=False)
        command('cli-replacement-token-replay', cli, env=environment(rotated, replacement), expected=historical)
        assert expect(restarted, 'post-crash-historical-replay', 'POST', '/Inventory/77/reserve',
                      crash_request, replacement, 200) == crash_result
        expect(restarted, 'post-crash-cross-owner-replay', 'POST', '/Inventory/77/reserve',
               crash_request, owner2, 403, 'forbidden')
        assert expect(restarted, 'replacement-owner-persistent-read', 'GET', '/Inventory/11',
                      None, replacement, 200) == historical_closed
        assert expect(restarted, 'remaining-owner-persistent-read', 'GET', '/Inventory/22', None,
                      owner2, 200) == row(2, 22, 0, 3, 3)
        assert expect(restarted, 'replacement-keyed-persistent-replay', 'POST', '/Inventory/33/reserve',
                      {'key': 'concurrent', 'args': {'q': 1}}, replacement, 200) == result33
        expect(restarted, 'remaining-owner-cannot-replay', 'POST', '/Inventory/11/reserve',
               reserve11, owner2, 403, 'forbidden')
        checkpoint('restart-and-revocation-preserve-rows-and-ledger',
                   [(11, 1, 2, 1, 3, 1), (22, 2, 0, 3, 3, 0),
                    (33, 1, 0, 1, 1, 0), (44, 1, 0, 2, 2, 0), (77, 1, 0, 1, 1, 0)], ledger)
        passed = True
    finally:
        for process in servers:
            stop(process)
        private.cleanup()
        (out / 'result.json').write_text(json.dumps({
            'passed': passed, 'scope': 'Generated native binary, loopback HTTP and SQLite; finite concurrency, restart and input scenarios; not compiler refinement or public-network TLS.',
            'records': records,
        }, indent=2) + '\n')
    print(json.dumps({'passed': True, 'receipts': str(out), 'scenarios': len(records)}))


if __name__ == '__main__':
    main()
