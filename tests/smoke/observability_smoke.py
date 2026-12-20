"""Native RAL HTTP/SQLite observability and mandatory-audit regression.

python3 tests/smoke/observability_smoke.py --compiler target/debug/ralc --out /tmp/ral-observability-new
This is an execution scenario, not a compiler-refinement or administrator-tamper proof.
"""
import argparse
import json
import os
from pathlib import Path
import re
import selectors
import signal
import sqlite3
import subprocess
import time
import urllib.error
import urllib.request

ROOT = Path(__file__).resolve().parents[2]
TRACE = '00-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01'


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--compiler', type=Path, default=ROOT / 'target/debug/ralc')
    parser.add_argument('--out', type=Path, required=True)
    args = parser.parse_args()
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    compiler = args.compiler.resolve(strict=True)
    binary, db = out / 'observed', out / 'observed.sqlite'
    token = 't' * 64
    auth = out / 'auth.json'
    auth.write_text(json.dumps({'credentials': [{'token': token, 'subject': 1}]}))
    auth.chmod(0o600)
    env = dict(os.environ, RAL_AUTH_FILE=str(auth), RAL_TELEMETRY_FILE=str(out / 'collector-unavailable' / 'events.jsonl'))
    running = []
    receipts = []
    def command(*argv):
        result = subprocess.run([str(x) for x in argv], env=env, capture_output=True, text=True, timeout=300)
        receipts.append({'command': [str(x) for x in argv], 'exit': result.returncode, 'stdout': result.stdout, 'stderr': result.stderr})
        assert result.returncode == 0, (argv, result.stderr)
    def launch():
        log = (out / f'server-{len(running)}.stderr').open('w+')
        process = subprocess.Popen([str(binary), 'serve', str(db), '127.0.0.1:0'], env=env,
                                   stdout=subprocess.PIPE, stderr=log, text=True)
        running.append((process, log))
        with selectors.DefaultSelector() as selector:
            selector.register(process.stdout, selectors.EVENT_READ)
            assert selector.select(15), 'server did not announce port'
            address = process.stdout.readline().strip()
        assert re.fullmatch(r'127\.0\.0\.1:[0-9]+', address) and process.poll() is None, address
        return 'http://' + address
    def http(base, method, path, data=None, authorization=token, trace=TRACE):
        headers = {'Content-Type': 'application/json', 'traceparent': trace}
        if authorization is not None:
            headers['Authorization'] = 'Bearer ' + authorization
        body = json.dumps(data).encode() if data is not None else None
        request = urllib.request.Request(base + path, data=body, headers=headers, method=method)
        try:
            response = urllib.request.urlopen(request, timeout=10)
        except urllib.error.HTTPError as error:
            response = error
        with response:
            payload = json.loads(response.read())
            receipt = {'method': method, 'path': path, 'status': response.status, 'payload': payload,
                       'traceparent': response.headers.get('traceparent')}
        receipts.append(receipt)
        return receipt
    def audit():
        with sqlite3.connect(db) as connection:
            return connection.execute('SELECT operation, subject, old_state, new_state FROM ral_internal_audit ORDER BY seq').fetchall()
    try:
        command(compiler, 'check', ROOT / 'examples/audited-inventory.ral')
        command(compiler, 'build', ROOT / 'examples/audited-inventory.ral', '-o', binary)
        command(binary, 'init', db)
        base = launch()
        assert http(base, 'GET', '/_ready')['payload'] == {'ready': True, 'schema': True,
                                                            'database': True, 'object_stores': 0, 'clients': 0}
        assert http(base, 'GET', '/Inventory/1', authorization=None)['status'] == 401
        initial = {'stock': 5, 'reserved': 5, 'owner_id': 1}
        assert http(base, 'POST', '/Inventory/1', initial)['status'] == 201
        keyed = {'key': 'reserve-once', 'args': {'q': 2}}
        first = http(base, 'POST', '/Inventory/1/reserve', keyed)
        assert first['status'] == 200 and first['payload']['stock'] == 3
        assert http(base, 'POST', '/Inventory/1/reserve', keyed)['payload'] == first['payload']
        assert http(base, 'POST', '/Inventory/1/reserve', keyed, authorization='a' * 64)['status'] == 401
        assert http(base, 'POST', '/Inventory/1/reserve', {'key': 'reserve-once', 'args': {'q': 1}})['status'] == 409
        malicious = http(base, 'POST', '/Inventory/1/reserve', {'key': 'different', 'args': {'q': 1}, token: token})
        assert malicious['status'] == 400 and token not in json.dumps(malicious)
        assert http(base, 'GET', '/_metrics')['status'] == 403  # Aggregate metrics are not tenant-scoped.
        assert len(audit()) == 2 and audit()[1][0:2] == ('reserve', 1)
        assert json.loads(audit()[1][2])['stock'] == 5 and json.loads(audit()[1][3])['stock'] == 3
        # Crash/restart after committed response: replay cannot append a second audit or effect.
        running[-1][0].send_signal(signal.SIGKILL)
        running[-1][0].wait(timeout=10)
        # Exercise an existing audited database from the old native schema.
        # Historical tenant/epoch cannot be reconstructed from the old ledger;
        # migration must preserve rows but leave provenance unknown (NULL).
        with sqlite3.connect(db) as connection:
            connection.execute('ALTER TABLE ral_internal_audit RENAME TO ral_internal_audit_old')
            connection.execute(
                'CREATE TABLE "ral_internal_audit" ("seq" INTEGER PRIMARY KEY CHECK ("seq" >= 0), '
                '"table_name" TEXT NOT NULL, "row_id" INTEGER NOT NULL CHECK ("row_id" >= 0), '
                '"operation" TEXT NOT NULL, "subject" INTEGER, "old_state" TEXT, '
                '"new_state" TEXT NOT NULL, "operation_key" TEXT)')
            connection.execute(
                'INSERT INTO ral_internal_audit (seq,table_name,row_id,operation,subject,old_state,new_state,operation_key) '
                'SELECT seq,table_name,row_id,operation,subject,old_state,new_state,operation_key '
                'FROM ral_internal_audit_old')
            connection.execute('DROP TABLE ral_internal_audit_old')
        command(binary, 'migrate-audit', db)
        with sqlite3.connect(db) as connection:
            old_authorities = connection.execute(
                'SELECT tenant,epoch FROM ral_internal_audit ORDER BY seq').fetchall()
        assert old_authorities == [(None, None), (None, None)]
        duplicate_migration = subprocess.run([str(binary), 'migrate-audit', str(db)], env=env,
                                             capture_output=True, text=True, timeout=10)
        assert duplicate_migration.returncode != 0 and 'schema_mismatch' in duplicate_migration.stderr
        receipts.append({'command': 'repeat migrate-audit', 'exit': duplicate_migration.returncode})
        env['RAL_TELEMETRY_FILE'] = str(out / 'events.jsonl')
        (out / 'events.jsonl').touch()
        base = launch()
        assert http(base, 'GET', '/_ready')['status'] == 200
        replay = http(base, 'POST', '/Inventory/1/reserve', keyed)
        assert replay['payload'] == first['payload'] and len(audit()) == 2
        later = http(base, 'POST', '/Inventory/1/reserve', {'key': 'second', 'args': {'q': 1}})
        assert later['status'] == 200 and len(audit()) == 3
        with sqlite3.connect(db) as connection:
            authorities = connection.execute(
                'SELECT tenant,epoch FROM ral_internal_audit ORDER BY seq').fetchall()
        assert authorities == [(None, None), (None, None), (0, 0)]
        assert http(base, 'GET', '/Inventory/1')['payload']['stock'] == 2
        deadline = time.monotonic() + 5
        while True:
            try:
                events = [json.loads(line) for line in (out / 'events.jsonl').read_text().splitlines()]
            except json.JSONDecodeError:
                events = []
            spans = [event for event in events if event['type'] == 'span' and event['table'] == 'Inventory']
            if len(spans) >= 2 and any(event['type'] == 'event' for event in events):
                break
            assert time.monotonic() < deadline, 'optional collector did not flush accepted events'
            time.sleep(.02)
        assert all(token not in json.dumps(event) for event in events)
        assert all('fields' not in event and 'tenant' not in event and 'subject' not in event
                   for event in events if event['type'] == 'event')
        assert {span['trace_id'] for span in spans} == {TRACE.split('-')[1]}
        assert len({span['span_id'] for span in spans}) == len(spans)
        assert all(entry[1] == 1 and token not in json.dumps(entry) for entry in audit())
        (out / 'result.json').write_text(json.dumps({'passed': True, 'scope': 'native HTTP/SQLite observable effects, collector failure, restart, replay; no implementation-refinement proof', 'receipts': receipts}, indent=2))
    finally:
        for process, log in running:
            if process.poll() is None:
                process.kill()
            process.wait(timeout=10)
            log.close()
        auth.unlink(missing_ok=True)


if __name__ == '__main__':
    main()
