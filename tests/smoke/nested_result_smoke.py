"""Generated native nested Result command: typed HTTP, keyed SQLite replay, restart."""
import argparse
import http.client
import json
from pathlib import Path
import selectors
import sqlite3
import subprocess

ROOT = Path(__file__).resolve().parents[2]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--compiler', type=Path, default=ROOT / 'target/debug/ralc')
    parser.add_argument('--out', required=True, type=Path)
    args = parser.parse_args()
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    binary, db = out / 'nested-result', out / 'nested-result.sqlite'
    subprocess.run([str(args.compiler.resolve()), 'build', str(ROOT / 'examples/nested-result.ral'),
                    '-o', str(binary)], check=True, timeout=300)
    subprocess.run([str(binary), 'init', str(db)], check=True, timeout=20)

    def serve():
        server = subprocess.Popen([str(binary), 'serve', str(db), '127.0.0.1:0'], stdout=subprocess.PIPE,
                                  stderr=(out / 'server.stderr').open('a'), text=True)
        with selectors.DefaultSelector() as selector:
            selector.register(server.stdout, selectors.EVENT_READ)
            assert selector.select(15), 'nested-result server startup deadline'
            host, port = server.stdout.readline().strip().split(':')
        assert host == '127.0.0.1'
        return server, host, int(port)

    server, host, port = serve()

    def request(method, path, payload=None):
        conn = http.client.HTTPConnection(host, port, timeout=10)
        try:
            body = b'' if payload is None else json.dumps(payload, ensure_ascii=False).encode()
            conn.request(method, path, body, {'Content-Type': 'application/json'})
            response = conn.getresponse()
            return response.status, response.read()
        finally:
            conn.close()

    initial = {'case': 'Submitted', 'value': {'order': 1,
               'outcome': {'case': 'Err', 'value': 'Rejected'},
               'optional': {'case': 'Some', 'value': {'case': 'Ok', 'value': 7}}}}
    updated = {'case': 'Submitted', 'value': {'order': 1,
               'outcome': {'case': 'Ok', 'value': 8}, 'optional': {'case': 'None'}}}
    try:
        status, body = request('POST', '/v1/Orders/1', {'order': 1, 'command': initial})
        assert status == 201 and json.loads(body) == {'id': 1, 'order': 1, 'command': initial}, (status, body)
        action = {'key': 'nested-1', 'args': {'incoming': updated}}
        for _ in range(2):
            status, body = request('POST', '/v1/Orders/1/submit', action)
            assert status == 200, (status, body)
        status, body = request('GET', '/v1/Orders/1')
        assert status == 200 and json.loads(body)['command'] == updated, (status, body)
        different = {'key': 'nested-1', 'args': {'incoming': initial}}
        assert request('POST', '/v1/Orders/1/submit', different)[0] == 409
        malformed = [
            {'case': 'Submitted', 'value': {'order': 1, 'outcome': {'case': 'Err', 'value': 3}, 'optional': {'case': 'None'}}},
            {'case': 'Submitted', 'value': {'order': 1, 'outcome': {'case': 'Oops', 'value': 2}, 'optional': {'case': 'None'}}},
            {'case': 'Submitted', 'value': {'order': 1, 'outcome': {'case': 'Ok', 'value': 2}, 'optional': {'case': 'None', 'value': {'case': 'Ok', 'value': 1}}}},
            {'case': 'Submitted', 'value': {'order': 1, 'outcome': {'case': 'Ok', 'value': 2}}},
            {'case': 'Submitted', 'value': {'order': 1, 'outcome': {'case': 'Ok', 'value': 2}, 'optional': {'case': 'None'}, 'extra': 1}},
            {'case': 'Submitted', 'value': {'order': False, 'outcome': {'case': 'Ok', 'value': 2}, 'optional': {'case': 'None'}}},
            {'case': 'Submitted', 'value': {'order': 1, 'outcome': {'case': 'Ok', 'value': 1001}, 'optional': {'case': 'None'}}},
            {'case': 'Submitted', 'value': {'order': 1, 'outcome': {'case': 'Ok', 'value': 2}, 'optional': None}},
            {'case': 'Pending', 'value': {'order': 1}},
        ]
        for index, command in enumerate(malformed):
            assert request('POST', f'/v1/Orders/{index + 2}', {'order': 1, 'command': command})[0] == 400, command
            assert request('POST', '/v1/Orders/1/submit', {'key': f'bad-{index}', 'args': {'incoming': command}})[0] == 400, command
        with sqlite3.connect(db) as connection:
            raw, = connection.execute('SELECT command FROM Orders WHERE id=1').fetchone()
            assert isinstance(raw, bytes) and json.loads(raw) == updated, raw
            assert connection.execute('SELECT COUNT(*) FROM ral_internal_operations WHERE key=?', ('nested-1',)).fetchone() == (1,)
    finally:
        server.terminate()
        server.wait(timeout=10)

    server, host, port = serve()
    try:
        status, body = request('GET', '/v1/Orders/1')
        assert status == 200 and json.loads(body) == {'id': 1, 'order': 1, 'command': updated}, (status, body)
        assert request('POST', '/v1/Orders/1/submit', action)[0] == 200
        assert request('POST', '/v1/Orders/1/submit', different)[0] == 409
        assert request('POST', '/v1/Orders/2', {'order': 1, 'command': {'case': 'Pending'}})[0] == 201
        assert json.loads(request('GET', '/v1/Orders/2')[1])['command'] == {'case': 'Pending'}
    finally:
        server.terminate()
        server.wait(timeout=10)


if __name__ == '__main__':
    main()
