"""Native generated-app regression: target authority cannot consume another source outbox.

python3 tests/smoke/outbox_origin_smoke.py --compiler target/debug/ralc --out /tmp/ral-outbox-origin-new
The same subject has role 1 on the target and role 2 on both source rows;
only role 2 may deliver the event. Rejected delivery must leave both tables
unchanged. This exercises real generated SQLite/CLI code, not source matching.
"""
import argparse
import json
import os
from pathlib import Path
import sqlite3
import subprocess
import time

ROOT = Path(__file__).resolve().parents[2]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--compiler', type=Path, required=True)
    parser.add_argument('--out', type=Path, required=True)
    options = parser.parse_args()
    out = options.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    binary, db = out / 'outbox-origin', out / 'origin.sqlite'
    consumer, producer = 'a' * 64, 'b' * 64
    config = out / 'auth.json'
    config.write_text(json.dumps({'credentials': [
        {'token': consumer, 'subject': 7, 'tenant': 0, 'role': 1, 'expires': int(time.time()) + 3600},
        {'token': producer, 'subject': 7, 'tenant': 0, 'role': 2, 'expires': int(time.time()) + 3600},
    ]}))
    config.chmod(0o600)
    env = dict(os.environ, RAL_AUTH_FILE=str(config))
    records = []

    def run(*args, bearer=None, denied=None):
        actual = subprocess.run([str(item) for item in args],
                                env=dict(env, RAL_AUTH_TOKEN=bearer or producer),
                                capture_output=True, text=True, timeout=120)
        response = json.loads(actual.stdout) if actual.returncode == 0 and len(args) > 1 and args[1] == 'call' else None
        records.append({'operation': str(args[1]) if len(args) > 1 else str(args[0]),
                        'exit': actual.returncode, 'response': response})
        if denied:
            assert actual.returncode != 0 and denied in actual.stderr, actual.stderr
            assert not actual.stdout and producer not in actual.stderr and consumer not in actual.stderr
            return None
        assert actual.returncode == 0, (args, actual.stderr)
        return response

    def call(path, body, *, bearer=None, denied=None):
        return run(binary, 'call', db, path, json.dumps(body, separators=(',', ':')),
                   bearer=bearer, denied=denied)

    def state():
        with sqlite3.connect(db) as connection:
            return (connection.execute('SELECT stock FROM Orders WHERE id=1').fetchone(),
                    connection.execute('SELECT published FROM Dispatch WHERE id=2').fetchone(),
                    connection.execute('SELECT delivered FROM ral_internal_outbox WHERE event_id=?', ('protected-event',)).fetchone(),
                    connection.execute('SELECT count(*) FROM ral_internal_queue').fetchone(),
                    connection.execute('SELECT count(*) FROM ral_internal_inbox').fetchone())

    try:
        run(options.compiler.resolve(strict=True), 'build', ROOT / 'examples/outbox-origin.ral', '-o', binary)
        run(binary, 'init', db)
        call('/Orders/1', {'stock': 10})
        call('/Dispatch/2', {'published': 0})
        envelope = json.dumps({'id': 9, 'key': 'protected', 'target_id': 1, 'payload': 2,
                               'version': 1, 'due_at_ms': int(time.time() * 1000) - 1000}, separators=(',', ':'))
        call('/transactions/publish', {'key': 'protected-publish', 'rows': {'order': 1, 'dispatch': 2},
                                       'args': {'q': 2}, 'outbox': {'id': 'protected-event', 'payload': envelope}})
        assert state() == ((10,), (2,), (0,), (0,), (0,))
        call('/Dispatch/2', {'published': 0}, bearer=consumer, denied='forbidden')
        before = state()
        call('/_work/Incoming/from_outbox', {'event_id': 'protected-event'}, bearer=consumer, denied='forbidden')
        assert state() == before, 'unauthorized producer-source read must not mark source delivered or enqueue'
        with sqlite3.connect(db) as connection:
            row = connection.execute('SELECT producer_subject,producer_tenant,source_rows FROM ral_internal_outbox WHERE event_id=?',
                                     ('protected-event',)).fetchone()
            assert row[:2] == (7, 0) and sorted(json.loads(row[2])) == [['Dispatch', 2], ['Orders', 1]], row
        assert call('/_work/Incoming/from_outbox', {'event_id': 'protected-event'})['duplicate'] is False
        assert state() == ((10,), (2,), (1,), (1,), (0,))
        assert call('/_work/Incoming/from_outbox', {'event_id': 'protected-event'})['duplicate'] is True
        claim = call('/_work/Incoming/claim', {'lease_ms': 30000})
        assert claim['id'] == 9
        assert call('/_work/Incoming/ack', {'id': 9, 'token': claim['token'],
                                            'history': claim['history']})['state'] == 'acked'
        assert state() == ((8,), (2,), (1,), (1,), (1,))
        (out / 'result.json').write_text(json.dumps({'passed': True, 'scope': 'finite native producer/source and target authorization; no SQLite refinement proof',
                                                     'records': records}, indent=2))
    finally:
        config.unlink(missing_ok=True)


if __name__ == '__main__':
    main()
