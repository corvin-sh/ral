"""Native old/new RAL binaries: upgrade, legal hold, backup history, replay denial.

Usage: python3 tests/smoke/migration_smoke.py --compiler target/release/ralc --out verification/NEW_MIGRATION_RUN
Receipts exclude bearer credentials and environment contents.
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
    args = parser.parse_args()
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    compiler = args.compiler.resolve(strict=True)
    old, new = out / 'legacy', out / 'new'
    db, backup, restored = out / 'records.sqlite', out / 'previous.sqlite', out / 'restored.sqlite'
    auth = out / 'auth.json'
    token = secrets.token_urlsafe(48)
    auth.write_text(json.dumps({'credentials': [{'token': token, 'subject': 7}]}))
    auth.chmod(0o600)
    environment = os.environ.copy()
    environment.update(RAL_AUTH_FILE=str(auth), RAL_AUTH_TOKEN=token)
    environment.pop('RAL_HISTORY_GENERATION', None)
    events = []

    def run(label, binary, *argv, env=environment, status=0, error=None):
        result = subprocess.run([str(binary), *map(str, argv)], env=env,
                                capture_output=True, text=True, timeout=300)
        # Error diagnostics and successful rows contain no tokens. Never record argv/env.
        assert result.returncode == status, (label, result.returncode, result.stderr)
        if error is not None:
            assert error in result.stderr, (label, result.stderr)
        events.append({'label': label, 'exit': result.returncode})
        return result.stdout, result.stderr

    try:
        run('build-legacy', compiler, 'build', ROOT / 'examples/evolution-legacy.ral', '-o', old)
        run('build-new', compiler, 'build', ROOT / 'examples/evolution.ral', '-o', new)
        run('initialize-old', old, 'init', db)
        row = {'owner_id': 7, 'units': 9, 'expires_absolute': 3, 'hold_flag': False, 'status': 'Active'}
        run('create-old', old, 'call', db, '/Records/1', json.dumps(row))
        row['hold_flag'] = True
        run('create-held-old', old, 'call', db, '/Records/2', json.dumps(row))
        # SQLite online backup, not a naked file copy from an active writer.
        with sqlite3.connect(db) as source, sqlite3.connect(backup) as dest:
            source.backup(dest)
        request = json.dumps({'key': 'committed-after-backup', 'args': {'q': 2}})
        applied = json.loads(run('commit-after-backup', old, 'call', db, '/Records/1/take', request)[0])
        assert applied['units'] == 7
        run('explicit-upgrade', new, 'migrate', db)
        run('old-binary-rejects-new-schema', old, 'call', db, '/Records/1/take', request, status=1, error='schema_mismatch')
        replay = json.loads(run('retained-old-keyed-result', new, 'call', db, '/Records/1/take', request)[0])
        assert replay == applied
        deleted = run('expire-with-legal-hold', new, 'retain', db, 'Records', 5)[0]
        assert deleted.strip() == '1'
        assert run('held-survives', new, 'retain', db, 'Records', 5)[0].strip() == '0'
        run('purged-key-cannot-replay', new, 'call', db, '/Records/1/take', request, status=1, error='not_found')
        new_generation = 'restored-' + secrets.token_hex(16)
        run('restore-old-backup', new, 'restore', backup, restored, new_generation)
        run('old-request-without-generation-rejected', new, 'call', restored, '/Records/1/take', request, status=1, error='history_required')
        stale = environment.copy()
        stale['RAL_HISTORY_GENERATION'] = 'stale-history-20261123'
        run('stale-generation-rejected', new, 'call', restored, '/Records/1/take', request, env=stale, status=1, error='history_mismatch')
        fresh = environment.copy()
        fresh['RAL_HISTORY_GENERATION'] = new_generation
        run('restored-history-read-via-keyed-operation', new, 'call', restored, '/Records/2/take',
            json.dumps({'key': 'fresh-new-history', 'args': {'q': 1}}), env=fresh)
        with sqlite3.connect(restored) as connection:
            generation, = connection.execute('SELECT generation FROM ral_internal_history WHERE slot = 1').fetchone()
            units, = connection.execute('SELECT units FROM Records WHERE id = 1').fetchone()
        assert generation == new_generation and units == 9
        run('restoring-over-existing-history-rejected', new, 'restore', backup, restored, 'another-new-history-20261124', status=1, error='already exists')
        (out / 'result.json').write_text(json.dumps({'passed': True, 'events': events}, indent=2))
        print(json.dumps({'passed': True, 'scenarios': len(events), 'receipts': str(out)}))
    finally:
        auth.unlink(missing_ok=True)


if __name__ == '__main__':
    main()
