"""Exercise simultaneous UNIQUE exchanges against a generated SQLite app.

Usage: python3 tests/smoke/unique_swap_smoke.py --compiler target/debug/ralc --out verification/unique-swap-RUN
Native execution is regression evidence, not a compiler/runtime refinement proof.
"""
import argparse
import json
from pathlib import Path
import sqlite3
import subprocess

ROOT = Path(__file__).resolve().parents[2]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--compiler', type=Path, default=ROOT / 'target/debug/ralc')
    parser.add_argument('--out', type=Path, required=True)
    options = parser.parse_args()
    out = options.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    app, db_path = out / 'unique-swap', out / 'swap.sqlite'
    records = []

    def run(*argv, fails=None, json_output=True):
        argv = list(map(str, argv))
        completed = subprocess.run(argv, capture_output=True, text=True, timeout=300)
        records.append({'argv': argv, 'exit': completed.returncode,
                        'stdout': completed.stdout, 'stderr': completed.stderr})
        (out / 'result.json').write_text(json.dumps({'passed': False, 'records': records}, indent=2) + '\n')
        if fails is None:
            assert completed.returncode == 0, (argv, completed.stderr)
            return json.loads(completed.stdout) if json_output and completed.stdout else completed.stdout or None
        assert completed.returncode != 0 and fails in completed.stderr and not completed.stdout, (
            argv, completed.returncode, completed.stdout, completed.stderr)
        return None

    def call(path, payload, fails=None):
        return run(app, 'call', db_path, path, json.dumps(payload), fails=fails)

    def state():
        with sqlite3.connect(db_path) as db:
            return (db.execute('SELECT id,value FROM Items ORDER BY id').fetchall(),
                    db.execute('SELECT id,item_id,value FROM Links ORDER BY id').fetchall())

    def effects():
        with sqlite3.connect(db_path) as db:
            return tuple(db.execute(f'SELECT count(*) FROM {table}').fetchone()[0]
                         for table in ('ral_internal_audit', 'ral_internal_multi_operations',
                                       'ral_internal_inbox', 'ral_internal_outbox'))

    run(options.compiler.resolve(strict=True), 'build', ROOT / 'examples/unique-swap.ral', '-o', app, json_output=False)
    run(app, 'init', db_path)
    # Exact two-row counterexample in an independent generated-app database.
    plain_db = out / 'plain.sqlite'
    run(app, 'init', plain_db)
    run(app, 'call', plain_db, '/batch', json.dumps({'operations': [
        {'table': 'Items', 'id': 1, 'kind': 'create', 'values': {'value': 1}},
        {'table': 'Items', 'id': 2, 'kind': 'create', 'values': {'value': 2}},
    ]}))
    plain_request = {'key': 'plain-1', 'rows': {'left': 1, 'right': 2}, 'args': {}}
    plain = run(app, 'call', plain_db, '/transactions/plain_swap', json.dumps(plain_request))
    assert plain == {'left': {'id': 1, 'value': 2}, 'right': {'id': 2, 'value': 1}}
    assert run(app, 'call', plain_db, '/transactions/plain_swap', json.dumps(plain_request)) == plain
    with sqlite3.connect(plain_db) as db:
        assert db.execute('SELECT id,value FROM Items ORDER BY id').fetchall() == [(1, 2), (2, 1)]
        assert db.execute('SELECT count(*) FROM ral_internal_audit').fetchone() == (4,)
        assert db.execute('SELECT count(*) FROM ral_internal_multi_operations').fetchone() == (1,)
    call('/batch', {'operations': [
        *({'table': 'Items', 'id': row, 'kind': 'create', 'values': {'value': value}}
          for row, value in ((1, 1), (2, 2), (3, 3))),
        *({'table': 'Links', 'id': row, 'kind': 'create',
           'values': {'item_id': item, 'value': value}}
          for row, item, value in ((11, 1, 1), (12, 2, 2))),
    ]})
    before = state()
    assert before == ([(1, 1), (2, 2), (3, 3)], [(11, 1, 1), (12, 2, 2)])
    assert effects() == (5, 0, 0, 0)
    # Generic batch intentionally remains sequential, not a named simultaneous transition.
    call('/batch', {'operations': [
        {'table': 'Items', 'id': 1, 'kind': 'patch', 'values': {'value': 2}},
        {'table': 'Items', 'id': 2, 'kind': 'patch', 'values': {'value': 1}},
    ]}, fails='constraint_conflict')
    assert state() == before and effects() == (5, 0, 0, 0)
    pair = {'key': 'retryable', 'rows': {'left': 1, 'right': 2}, 'args': {}}
    call('/transactions/advance', pair, fails='constraint_conflict')  # final conflict with nonparticipant 3
    call('/transactions/orphan', pair, fails='constraint_conflict')   # composite FK to old (id, value)
    assert state() == before and effects() == (5, 0, 0, 0)

    exchange = {'key': 'swap-1', 'rows': {'left': 1, 'right': 2, 'first': 11, 'second': 12},
                'args': {}, 'inbox': 'in-1', 'outbox': {'id': 'out-1', 'payload': 'message'}}
    first = call('/transactions/exchange', exchange)
    assert first == {'left': {'id': 1, 'value': 2}, 'right': {'id': 2, 'value': 1},
                     'first': {'id': 11, 'item_id': 1, 'value': 2},
                     'second': {'id': 12, 'item_id': 2, 'value': 1}}
    after = ([(1, 2), (2, 1), (3, 3)], [(11, 1, 2), (12, 2, 1)])
    assert state() == after and effects() == (9, 1, 1, 1)
    assert call('/transactions/exchange', exchange) == first
    assert call('/transactions/exchange/status/swap-1', exchange['rows']) == {
        'status': 'committed', 'result': first}
    changed = dict(exchange, rows=dict(exchange['rows'], left=2, right=1))
    call('/transactions/exchange', changed, fails='event_conflict')
    changed.pop('inbox')
    changed.pop('outbox')
    call('/transactions/exchange', changed, fails='key_conflict')
    assert state() == after and effects() == (9, 1, 1, 1)
    with sqlite3.connect(db_path) as db:
        assert db.execute('PRAGMA foreign_key_check').fetchall() == []
        assert db.execute('PRAGMA integrity_check').fetchone() == ('ok',)
        assert db.execute('SELECT event_id,payload,delivered FROM ral_internal_outbox').fetchall() == [
            ('out-1', 'message', 0)]
    (out / 'result.json').write_text(json.dumps({'passed': True, 'records': records, 'final_state': after}, indent=2) + '\n')
    print(json.dumps({'passed': True, 'receipt': str(out / 'result.json')}))


if __name__ == '__main__':
    main()
