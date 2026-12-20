"""Native exact-legacy outbox upgrade, refusing unattested historical events.

Usage: python3 tests/smoke/outbox_migration_smoke.py --compiler target/debug/ralc --out verification/NEW_OUTBOX_ABI
The SQL replacement is test fixture construction of the previous exact DDL, not an application path.
"""
import argparse
import json
from pathlib import Path
import sqlite3
import subprocess

ROOT = Path(__file__).resolve().parents[2]
LEGACY_SQL = ('CREATE TABLE "ral_internal_outbox" ("event_id" TEXT PRIMARY KEY CHECK '
              '(typeof("event_id") = \'text\' AND length(CAST("event_id" AS BLOB)) BETWEEN 1 AND 128), '
              '"payload" TEXT NOT NULL CHECK (typeof("payload") = \'text\'), '
              '"delivered" INTEGER NOT NULL CHECK ("delivered" IN (0, 1))) WITHOUT ROWID')


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--compiler', type=Path, default=ROOT / 'target/debug/ralc')
    parser.add_argument('--out', type=Path, required=True)
    args = parser.parse_args()
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    binary = out / 'durable'
    subprocess.run([str(args.compiler.resolve(strict=True)), 'build', str(ROOT / 'examples/durable-orders.ral'),
                    '-o', str(binary)], check=True, capture_output=True, text=True, timeout=300)
    records = []
    for label, historical in [('empty', False), ('unattested', True)]:
        db = out / (label + '.sqlite')
        subprocess.run([str(binary), 'init', str(db)], check=True, capture_output=True, text=True, timeout=30)
        with sqlite3.connect(db) as connection:
            connection.execute('DROP TABLE ral_internal_outbox')
            connection.execute(LEGACY_SQL)
            if historical:
                connection.execute('INSERT INTO ral_internal_outbox VALUES (?, ?, 0)', ('old-event', '{}'))
        result = subprocess.run([str(binary), 'migrate-outbox', str(db)], capture_output=True, text=True, timeout=30)
        if historical:
            assert result.returncode != 0 and 'schema_mismatch' in result.stderr, result.stderr
        else:
            assert result.returncode == 0, result.stderr
            again = subprocess.run([str(binary), 'migrate-outbox', str(db)], capture_output=True, text=True, timeout=30)
            assert again.returncode == 0, again.stderr
        with sqlite3.connect(db) as connection:
            sql, = connection.execute("SELECT sql FROM sqlite_schema WHERE name='ral_internal_outbox'").fetchone()
            count, = connection.execute('SELECT count(*) FROM ral_internal_outbox').fetchone()
            assert ('producer_subject' in sql) == (not historical)
            assert count == int(historical)
        records.append({'scenario': label, 'exit': result.returncode, 'preserved_rows': count})
    (out / 'result.json').write_text(json.dumps({'records': records}, indent=2) + '\n')


if __name__ == '__main__':
    main()
