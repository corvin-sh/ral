"""Generated RAL HTTP/CLI/SQLite typed relational composition regression.

Usage: python3 tests/smoke/typed_relational_smoke.py --compiler target/debug/ralc --out NEW_DIRECTORY
"""
import argparse
import base64
from http.client import HTTPConnection
import json
import os
from pathlib import Path
import secrets
import selectors
import sqlite3
import subprocess
from contextlib import ExitStack

ROOT = Path(__file__).resolve().parents[2]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--compiler', type=Path, default=ROOT / 'target/debug/ralc')
    parser.add_argument('--out', type=Path, required=True)
    args = parser.parse_args()
    with ExitStack() as cleanup:
        root = args.out.resolve()
        root.mkdir(parents=True, exist_ok=False)
        binary, database, auth_file = root / 'service', root / 'service.sqlite', root / 'auth.json'
        cleanup.callback(auth_file.unlink, missing_ok=True)
        receipts = []

        def record(event):
            receipts.append(event)
            (root / 'result.json').write_text(json.dumps(
                {'passed': False, 'receipts': receipts}, ensure_ascii=False, indent=2) + '\n')

        def run(label, command, *, timeout=300, env=None):
            result = subprocess.run(list(map(str, command)), capture_output=True,
                                    text=True, timeout=timeout, env=env)
            record({'step': label, 'command': list(map(str, command)),
                    'exit': result.returncode, 'stdout': result.stdout, 'stderr': result.stderr})
            return result
        source = (ROOT / 'examples/typed-relational.ral').read_text()
        invalid_source = root / 'unsupported-order.ral'
        invalid_source.write_text(source.replace('order (a.id);', 'order (b.detail);', 1))
        rejected = run('reject-unsupported-order',
                       [args.compiler.resolve(), 'check', invalid_source], timeout=60)
        assert rejected.returncode != 0, rejected.stderr
        run('build', [args.compiler.resolve(), 'build', ROOT / 'examples/typed-relational.ral',
                      '-o', binary]).check_returncode()
        run('init', [binary, 'init', database], timeout=20).check_returncode()
        owner, outsider = secrets.token_urlsafe(48), secrets.token_urlsafe(48)
        auth_file.write_text(json.dumps({'credentials': [
            {'token': owner, 'subject': 1, 'tenant': 10, 'role': 0},
            {'token': outsider, 'subject': 2, 'tenant': 10, 'role': 0},
        ]}))
        auth_file.chmod(0o600)
        env = os.environ.copy()
        env['RAL_AUTH_FILE'] = str(auth_file)
        env.pop('RAL_AUTH_TOKEN', None)
        server_log = cleanup.enter_context((root / 'server.stderr').open('w'))
        server = subprocess.Popen([str(binary), 'serve', str(database), '127.0.0.1:0'], env=env,
                                  stdout=subprocess.PIPE, stderr=server_log, text=True)
        try:
            with selectors.DefaultSelector() as selector:
                selector.register(server.stdout, selectors.EVENT_READ)
                assert selector.select(15), 'typed relational server startup deadline'
                host, port = server.stdout.readline().strip().rsplit(':', 1)
            assert host == '127.0.0.1'
            record({'step': 'serve', 'command': [str(binary), 'serve', str(database), '127.0.0.1:0'],
                    'address': f'{host}:{port}'})

            def http(route, payload, token=owner, expected=200):
                connection = HTTPConnection(host, int(port), timeout=10)
                headers = {'Content-Type': 'application/json'}
                if token is not None:
                    headers['Authorization'] = 'Bearer ' + token
                try:
                    connection.request('POST', route, json.dumps(payload, ensure_ascii=False).encode(), headers)
                    response = connection.getresponse()
                    status, body = response.status, response.read()
                finally:
                    connection.close()
                record({'step': 'http', 'route': route, 'input': payload,
                        'status': status, 'body': body.decode('utf-8')})
                assert status == expected, (route, status, expected, body)
                return json.loads(body)

            def batch(*operations, expected=200, token=owner):
                return http('/batch', {'operations': operations}, token, expected)

            def call(route, payload, expected=200):
                command_env = dict(env, RAL_AUTH_TOKEN=owner)
                process = run('cli', [binary, 'call', database, route, json.dumps(payload)],
                              env=command_env, timeout=20)
                if expected != 200:
                    assert process.returncode != 0 and not process.stdout and expected in process.stderr, (route, process.returncode)
                    return None
                assert process.returncode == 0, (route, process.stderr)
                return json.loads(process.stdout)

            def detail(label, used=2):
                return {'label': label, 'bytes': base64.b64encode(b'\x00\xff').decode(), 'used': used, 'limit': 8}

            first = detail('café 🐈')
            second = detail('more')
            pending = {'case': 'Pending'}
            ready = {'case': 'Ready', 'value': second}
            document = lambda row_id, label, data, state: {'table': 'Documents', 'id': row_id,
                'kind': 'create', 'values': {'label': label, 'detail': data, 'state': state,
                    'price': '10.50' if row_id != 2 else '20.00',
                    'amount': str(18446744073709551616 + (row_id == 2))}}
            link = lambda row_id, label, payload: {'table': 'Links', 'id': row_id,
                'kind': 'create', 'values': {'label': label, 'payload': payload, 'count': 2}}
            blob = base64.b64encode(b'\x01\x02').decode()
            assert batch(document(1, 'first', first, pending), document(2, 'second', second, ready),
                         link(11, 'first', blob), link(12, 'second', blob))['results'][0]['detail'] == first
            connection = HTTPConnection(host, int(port), timeout=10)
            try:
                connection.request('GET', '/v1/Documents/1', headers={'Authorization': 'Bearer ' + owner})
                response = connection.getresponse()
                body = response.read()
                record({'step': 'http-read', 'route': '/v1/Documents/1',
                        'status': response.status, 'body': body.decode('utf-8')})
                assert response.status == 200 and json.loads(body)['detail'] == first
            finally:
                connection.close()
            assert call('/queries/document_by_label', {'args': {'label': 'first'}})['value']['detail'] == first
            assert call('/queries/document_by_detail', {'args': {'detail': first}})['value']['label'] == 'first'
            assert call('/queries/document_by_amount', {'args': {'amount': '18446744073709551616'}})['value']['price'] == '10.50'
            call('/queries/document_by_amount', {'args': {'amount': '01'}}, expected='invalid_input')
            call('/queries/document_by_detail', {'args': {'detail': {**first, 'used': 9}}}, expected='invalid_input')
            query = {'table': 'Links', 'join': 'Documents', 'filter': {},
                     'project': ['a.id', 'a.payload', 'b.detail', 'b.state'], 'order': ['a.id'], 'limit': 1,
                     'aggregate': {'op': 'count'}}
            first_page = http('/query', query)
            assert first_page['aggregate'] == 2 and first_page['rows'][0]['b.detail'] == first
            declared = http('/queries/link_page', {'args': {}})
            assert declared['rows'] == first_page['rows'] and declared['cursor']
            http('/query', {**query, 'cursor': first_page['cursor'], 'filter': {'a.id': 12}}, expected=400)
            batch({'table': 'Documents', 'id': 2, 'kind': 'patch', 'values': {'detail': first}},
                  {'table': 'Links', 'id': 12, 'kind': 'delete'},
                  {'table': 'Documents', 'id': 2, 'kind': 'delete'})
            assert http('/query', {**query, 'cursor': first_page['cursor']})['rows'][0]['b.detail'] == second
            assert http('/queries/link_page', {'args': {}, 'cursor': declared['cursor']})['rows'][0]['b.state'] == ready
            assert http('/query', query)['total'] == 1
            batch(document(3, 'third', first, pending), link(13, 'missing', blob), expected=409)
            assert batch({'table': 'Documents', 'id': 3, 'kind': 'exists'})['results'][0]['exists'] is False
            batch(document(3, 'first', first, pending), expected=409)
            batch({'table': 'Documents', 'id': 1, 'kind': 'cas', 'expect': {'detail': second},
                   'values': {'state': ready}}, expected=409)
            batch({'table': 'Documents', 'id': 1, 'kind': 'cas', 'expect': {'detail': first},
                   'values': {'state': ready}})
            assert http('/query', {**query, 'filter': {'a.payload': blob, 'b.state': ready}})['total'] == 1
            http('/query', {**query, 'filter': {'a.payload': 'AQI'}}, expected=400)
            batch({'table': 'Links', 'id': 11, 'kind': 'increment', 'values': {'payload': 1}}, expected=400)
            http('/query', {**query, 'order': ['b.detail']}, expected=400)
            http('/query', {**query, 'aggregate': {'op': 'sum', 'field': 'b.detail'}}, expected=400)
            batch({'table': 'Vault', 'id': 1, 'kind': 'create', 'values': {'owner_id': 1, 'detail': first}}, token=None, expected=401)
            batch({'table': 'Vault', 'id': 1, 'kind': 'create', 'values': {'owner_id': 1, 'detail': first}},
                  {'table': 'Vault', 'id': 2, 'kind': 'create', 'values': {'owner_id': 1, 'detail': second}})
            http('/queries/vault_page', {'args': {}}, token=None, expected=401)
            batch({'table': 'Vault', 'id': 1, 'kind': 'get'}, token=outsider, expected=403)
            page = http('/queries/vault_page', {'args': {}})
            assert page['rows'][0]['detail'] == first and page['cursor']
            http('/queries/vault_page', {'args': {}, 'cursor': page['cursor']}, token=outsider, expected=400)
            batch({'table': 'Vault', 'id': 2, 'kind': 'delete'})
            http('/queries/vault_page', {'args': {}, 'cursor': page['cursor']}, expected=409)
            with sqlite3.connect(database) as db:
                row = db.execute('SELECT detail, state, price, amount FROM Documents WHERE id = 1').fetchone()
                assert isinstance(row[0], bytes) and isinstance(row[1], bytes)
                assert json.loads(row[0]) == first and json.loads(row[1]) == ready
                assert row[2] == 1050 and row[3] == b'18446744073709551616'
                assert db.execute('PRAGMA foreign_key_check').fetchall() == []
                assert db.execute('SELECT count(*) FROM Documents WHERE id = 3').fetchone() == (0,)
                audit = db.execute("SELECT operation, old_state, new_state FROM ral_internal_audit WHERE table_name = 'Documents' ORDER BY seq").fetchall()
                assert [entry[0] for entry in audit] == ['create', 'create', 'patch', 'delete', 'cas']
                assert json.loads(audit[2][1])['detail'] == second
                assert json.loads(audit[2][2])['detail'] == first
                record({'step': 'persistent-state', 'detail': json.loads(row[0]),
                        'state': json.loads(row[1]), 'price': row[2],
                        'amount': row[3].decode('utf-8'), 'audit': audit})
            (root / 'result.json').write_text(json.dumps(
                {'passed': True, 'receipts': receipts,
                 'scope': 'finite native typed query/batch composition; no compiler/SQLite refinement proof'},
                ensure_ascii=False, indent=2) + '\n')
            print('generated typed relational HTTP/CLI/SQLite scenario passed')
        finally:
            server.terminate()
            server.wait(timeout=10)
            server.stdout.close()


if __name__ == '__main__':
    main()
