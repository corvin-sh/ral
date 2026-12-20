"""Run generated relational SQLite application, recording only nonsecret outcomes.

Usage: python3 tests/smoke/relational_smoke.py --compiler target/debug/ralc --out verification/relational-RUN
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
    compiler = options.compiler.resolve(strict=True)
    app, db = out / 'relational', out / 'service.sqlite'
    subprocess.run([str(compiler), 'build', str(ROOT / 'examples/relational-reservations.ral'), '-o', str(app)], check=True, capture_output=True, text=True, timeout=300)
    subprocess.run([str(app), 'init', str(db)], check=True, capture_output=True, text=True, timeout=20)
    events = []

    def call(route, payload, *, failure=None):
        result = subprocess.run([str(app), 'call', str(db), route, json.dumps(payload)], capture_output=True, text=True, timeout=30)
        if failure:
            assert result.returncode != 0 and failure in result.stderr and not result.stdout, (route, result.returncode, result.stderr)
            events.append({'route': route, 'failure': failure})
            return None
        assert result.returncode == 0, (route, result.returncode, result.stderr)
        response = json.loads(result.stdout)
        events.append({'route': route, 'result': response})
        return response

    def batch(*operations, failure=None):
        return call('/batch', {'operations': list(operations)}, failure=failure)

    def product(row_id, code, stock):
        return {'table': 'Products', 'id': row_id, 'kind': 'create',
                'values': {'code': code, 'stock': stock, 'revision': 0}}

    def reservation(row_id, product_id, units):
        return {'table': 'Reservations', 'id': row_id, 'kind': 'create',
                'values': {'product_id': product_id, 'units': units}}

    batch(product(1, 'Blue', 8), product(2, 'Green', 9), reservation(11, 1, 2), reservation(12, 2, 3))
    batch(product(3, 'Blue', 2), failure='constraint_conflict')
    batch(reservation(13, 1, 1), failure='constraint_conflict')
    batch(reservation(13, 90, 1), failure='constraint_conflict')
    batch(product(3, 'Red', 2), reservation(13, 90, 1), failure='constraint_conflict')
    assert batch({'table': 'Products', 'id': 3, 'kind': 'exists'})['results'] == [{'exists': False}]

    search = {'table': 'Reservations', 'join': 'Products', 'filter': {},
              'project': ['a.id', 'a.units', 'b.code'], 'order': ['a.id'],
              'limit': 1, 'aggregate': {'op': 'count'}}
    first = call('/query', search)
    assert first['rows'] == [{'a.id': 11, 'a.units': 2, 'b.code': 'Blue'}] and first['aggregate'] == 2
    declared = call('/queries/reservation_page', {'args': {}})
    assert declared['rows'] == [{'a.id': 11, 'a.units': 2, 'b.code': 'Blue'}] and declared['aggregate'] == 2
    assert call('/queries/product_by_code', {'args': {'code': 'Blue'}})['value']['id'] == 1
    assert call('/queries/existing_product', {'args': {'code': 'Blue'}})['value']['id'] == 1
    call('/queries/product_by_code', {'args': {'code': "Blue' OR 1=1 --"}}, failure='invalid value')
    call('/queries/product_by_code', {'args': {'code': 'Blue'}, 'table': 'Reservations'}, failure='unknown declared query field')
    assert first['cursor']
    changed = dict(search, cursor=first['cursor'], filter={'a.id': 12})
    call('/query', changed, failure='cursor is bound to another query')
    batch({'table': 'Reservations', 'id': 12, 'kind': 'delete'},
          {'table': 'Products', 'id': 2, 'kind': 'delete'},
          product(3, 'Red', 4), reservation(13, 3, 1))
    second = call('/query', dict(search, cursor=first['cursor']))
    assert second['rows'] == [{'a.id': 12, 'a.units': 3, 'b.code': 'Green'}] and second['cursor'] is None
    second_declared = call('/queries/reservation_page', {'args': {}, 'cursor': declared['cursor']})
    assert second_declared['rows'] == [{'a.id': 12, 'a.units': 3, 'b.code': 'Green'}]
    assert call('/queries/product_by_code', {'args': {'code': 'Green'}})['value'] is None
    call('/queries/existing_product', {'args': {'code': 'Green'}}, failure='exactly one result required')
    current = call('/query', search)
    assert call('/query', dict(search, cursor=current['cursor']))['rows'][0]['a.id'] == 13
    # The child is inserted before its parent. FK checks are deferred only
    # within this SQLite attempt and verified before the shared commit.
    batch(reservation(21, 5, 1), product(5, 'Green', 4))
    assert call('/queries/product_by_code', {'args': {'code': 'Green'}})['value']['id'] == 5

    batch({'table': 'Products', 'id': 1, 'kind': 'increment', 'values': {'stock': 1}},
          {'table': 'Products', 'id': 1, 'kind': 'cas', 'values': {'stock': 2}, 'expect': {'stock': 8}},
          failure='compare-and-swap condition failed')
    assert call('/query', {'table': 'Products', 'filter': {'id': 1}, 'project': ['id', 'stock'], 'order': ['id'], 'limit': 1})['rows'][0]['stock'] == 8
    batch({'table': 'Products', 'id': 1, 'kind': 'versioned', 'expect': {'revision': 0}, 'values': {'stock': 7}})
    batch({'table': 'Products', 'id': 1, 'kind': 'versioned', 'expect': {'revision': 0}, 'values': {'stock': 6}}, failure='compare-and-swap condition failed')
    injection = {'table': 'Products', 'filter': {'stock" OR 1=1 --': 7}, 'project': ['id'], 'order': ['id'], 'limit': 1}
    call('/query', injection, failure='unknown field')
    assert call('/query', {'table': 'Products', 'filter': {'stock': 7}, 'project': ['id'], 'order': ['id'], 'limit': 1})['total'] == 1

    # A quoted SQL-looking operation key is ordinary parameter data in the same
    # database; replay must return the identical committed historical row.
    probe = {'key': "x' OR 1=1 --", 'args': {'q': 1}}
    applied = call('/Products/1/reserve', probe)
    assert applied['stock'] == 6
    assert call('/Products/1/reserve', probe) == applied
    assert call('/query', {'table': 'Products', 'filter': {'id': 1},
                           'project': ['id', 'stock'], 'order': ['id'], 'limit': 1})['rows'][0]['stock'] == 6

    # Search a live candidate, then reserve across BOTH tables with one
    # current-row condition and one SQLite commit. The old unique reservation
    # is released in the same batch before the new FK-backed reservation.
    candidate = call('/query', {'table': 'Products', 'filter': {'stock': 6},
                                'project': ['id', 'stock'], 'order': ['id'], 'limit': 1})
    assert candidate['rows'] == [{'id': 1, 'stock': 6}]
    batch({'table': 'Reservations', 'id': 11, 'kind': 'delete'},
          {'table': 'Products', 'id': 1, 'kind': 'conditional', 'expect': {'stock': 6}, 'values': {'stock': 5}},
          reservation(14, 1, 1))
    booked = call('/query', {'table': 'Reservations', 'join': 'Products', 'filter': {'a.id': 14},
                             'project': ['a.id', 'a.units', 'b.code', 'b.stock'], 'order': ['a.id'], 'limit': 1})
    assert booked['rows'] == [{'a.id': 14, 'a.units': 1, 'b.code': 'Blue', 'b.stock': 5}]

    with sqlite3.connect(db) as connection:
        assert connection.execute('PRAGMA integrity_check').fetchone() == ('ok',)
        assert connection.execute('PRAGMA foreign_key_check').fetchall() == []
        assert connection.execute('PRAGMA user_version').fetchone() == (3,)
        connection.execute('PRAGMA user_version = 4')
    mismatch = subprocess.run([str(app), 'init', str(db)], capture_output=True, text=True, timeout=20)
    assert mismatch.returncode != 0 and 'schema_mismatch' in mismatch.stderr
    (out / 'result.json').write_text(json.dumps({'scenarios': len(events), 'events': events}, indent=2) + '\n')
    print(json.dumps({'scenarios': len(events), 'receipt': str(out / 'result.json')}))


if __name__ == '__main__':
    main()
