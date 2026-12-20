"""Native protected previous-schema/FK migration across bounded crash-resumable steps.

Usage: python3 tests/smoke/protected_migration_smoke.py --compiler target/debug/ralc --out verification/NEW_PROTECTED_MIGRATION
No credentials, request bodies or bearer strings are written to the receipt.
"""
import argparse
import json
import os
from pathlib import Path
import secrets
import sqlite3
import subprocess

ROOT = Path(__file__).resolve().parents[2]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--compiler', type=Path, default=ROOT / 'target/debug/ralc')
    parser.add_argument('--out', type=Path, required=True)
    options = parser.parse_args()
    output = options.out.resolve()
    output.mkdir(parents=True, exist_ok=False)
    compiler = options.compiler.resolve(strict=True)
    legacy, modern = output / 'legacy', output / 'modern'
    db, backup, restored = (output / name for name in ('data.sqlite', 'backup.sqlite', 'restored.sqlite'))
    token = secrets.token_urlsafe(48)
    auth = output / 'auth.json'
    auth.write_text(json.dumps({'credentials': [{'token': token, 'subject': 7, 'tenant': 10, 'role': 1}]}))
    auth.chmod(0o600)
    env = dict(os.environ, RAL_AUTH_FILE=str(auth), RAL_AUTH_TOKEN=token)
    env.pop('RAL_HISTORY_GENERATION', None)
    events = []

    def run(label, binary, *arguments, expected=0, contains=None, environment=env):
        result = subprocess.run([str(binary), *map(str, arguments)], env=environment,
                                capture_output=True, text=True, timeout=300)
        assert result.returncode == expected, (label, result.returncode, result.stderr)
        if contains is not None:
            assert contains in result.stderr, (label, result.stderr)
        events.append({'label': label, 'exit': result.returncode})
        return result.stdout

    def call(label, binary, route, payload, expected=0, contains=None, environment=env):
        value = run(label, binary, 'call', db if environment is env else restored, route,
                    json.dumps(payload), expected=expected, contains=contains, environment=environment)
        return json.loads(value) if expected == 0 else None

    try:
        run('build-legacy', compiler, 'build', ROOT / 'examples/protected-migration-legacy.ral', '-o', legacy)
        run('build-modern', compiler, 'build', ROOT / 'examples/protected-migration.ral', '-o', modern)
        run('init-legacy', legacy, 'init', db)
        for start in (1, 101):
            stop = min(start + 100, 141)
            rows = [{'table': 'Accounts', 'id': i, 'kind': 'create', 'values': {
                'owner_id': 7, 'tenant_id': 10, 'balance': 1000,
                'expires_absolute': i + 100, 'hold_flag': i == 2}} for i in range(start, stop)]
            call('seed-accounts', legacy, '/batch', {'operations': rows})
        call('seed-referenced-reservation', legacy, '/batch', {'operations': [{
            'table': 'Reservations', 'id': 7, 'kind': 'create', 'values': {
                'owner_id': 7, 'tenant_id': 10, 'account_id': 2, 'units': 4}}]})
        call('foreign-key-rejected', legacy, '/batch', {'operations': [{
            'table': 'Reservations', 'id': 8, 'kind': 'create', 'values': {
                'owner_id': 7, 'tenant_id': 10, 'account_id': 2000, 'units': 1}}]},
            expected=1, contains='constraint_conflict')
        assert run('start-staging', modern, 'migrate-step', db).strip() == 'pending'
        assert run('stage-first-batch', modern, 'migrate-step', db).strip() == 'pending'
        # Old deployed native binary continues using old schema while backfill metadata exists.
        old_query = {'table': 'Accounts', 'filter': {'id': 1}, 'project': ['id', 'balance'],
                     'order': ['id'], 'limit': 1}
        assert call('parallel-old-reader', legacy, '/query', old_query)['rows'][0]['balance'] == 1000
        request = {'key': "old-writer' OR 1=1 --", 'args': {'q': 1}}
        assert call('parallel-old-writer-after-stage', legacy, '/Accounts/1/take', request)['balance'] == 999
        assert run('stage-remaining', modern, 'migrate-step', db).strip() == 'pending'
        assert run('reconcile-concurrent-old-write', modern, 'migrate-step', db).strip() == 'pending'
        with sqlite3.connect(db) as connection:
            staged, = connection.execute('SELECT new FROM ral_internal_backfill WHERE table_name=? AND id=1', ('Accounts',)).fetchone()
        # [owner, tenant, balance, expiry, hold] encoded as five big-endian signed integers.
        assert int.from_bytes(staged[16:24], 'big', signed=True) == 999
        run('resume-after-operator-restart', modern, 'migrate', db)
        call('old-binary-rejected-at-cutover', legacy, '/query', old_query, expected=1, contains='schema_mismatch')
        # The exact historical result keeps its old JSON schema; only fresh
        # effects use the new field names. No guard or state update on replay.
        assert call('new-protected-replay', modern, '/Accounts/1/take', request)['balance'] == 999
        with sqlite3.connect(db) as connection:
            assert connection.execute('PRAGMA foreign_key_check').fetchall() == []
            assert connection.execute('PRAGMA user_version').fetchone() == (2,)
            assert connection.execute('SELECT count(*) FROM Accounts').fetchone() == (140,)
            assert connection.execute('SELECT available FROM Accounts WHERE id=1').fetchone() == (999,)
        # Restore a snapshot in the current ABI with committed keyed history;
        # restoring a legacy schema must first complete its declared migration.
        with sqlite3.connect(db) as source, sqlite3.connect(backup) as target:
            source.backup(target)
        removed = 0
        while True:
            count = int(run('retain-batch', modern, 'retain', db, 'Accounts', 500).strip())
            removed += count
            if count == 0:
                break
        assert removed == 139
        with sqlite3.connect(db) as connection:
            assert connection.execute('SELECT id FROM Accounts').fetchall() == [(2,)]
            assert connection.execute('PRAGMA foreign_key_check').fetchall() == []
        generation = 'restored-' + secrets.token_hex(16)
        run('restore-prior-backup', modern, 'restore', backup, restored, generation)
        stale = dict(env, RAL_HISTORY_GENERATION='stale-history-20261124')
        call('restored-old-history-rejected', modern, '/Accounts/1/take', request, expected=1,
             contains='history_required', environment=dict(env))
        call('stale-history-rejected', modern, '/Accounts/1/take', request, expected=1,
             contains='history_mismatch', environment=stale)
        fresh = dict(env, RAL_HISTORY_GENERATION=generation)
        assert call('new-generation-write', modern, '/Accounts/1/take',
                    {'key': 'fresh-history-operation', 'args': {'q': 1}}, environment=fresh)['available'] == 998
        (output / 'result.json').write_text(json.dumps({'scenarios': len(events), 'events': events}, indent=2) + '\n')
    finally:
        auth.unlink(missing_ok=True)


if __name__ == '__main__':
    main()
