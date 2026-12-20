"""Real generated-service typed-record and versioned-route regression; run after compiler/runtime integration."""
import argparse
import base64
import http.client
import json
from pathlib import Path
import selectors
import socket
import sqlite3
import subprocess

ROOT = Path(__file__).resolve().parents[2]


def cbor(value):
    if isinstance(value, dict):
        return bytes([0xa0 + len(value)]) + b''.join(cbor(k) + cbor(v) for k, v in value.items())
    if isinstance(value, str):
        raw = value.encode()
        return (bytes([0x60 + len(raw)]) if len(raw) < 24 else b'\x78' + bytes([len(raw)])) + raw
    if isinstance(value, bytes):
        return (bytes([0x40 + len(value)]) if len(value) < 24 else b'\x58' + bytes([len(value)])) + value
    if isinstance(value, int) and 0 <= value < 24:
        return bytes([value])
    raise ValueError(value)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--compiler', type=Path, default=ROOT / 'target/debug/ralc')
    parser.add_argument('--out', required=True, type=Path)
    args = parser.parse_args()
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    binary, db = out / 'typed-wire', out / 'typed-wire.sqlite'
    subprocess.run([str(args.compiler.resolve()), 'build', str(ROOT / 'examples/typed-wire.ral'), '-o', str(binary)], check=True, timeout=300)
    subprocess.run([str(binary), 'init', str(db)], check=True, timeout=20)
    server = subprocess.Popen([str(binary), 'serve', str(db), '127.0.0.1:0'], stdout=subprocess.PIPE,
                              stderr=(out / 'server.stderr').open('w'), text=True)
    try:
        with selectors.DefaultSelector() as selector:
            selector.register(server.stdout, selectors.EVENT_READ)
            assert selector.select(15), 'typed server startup deadline'
            host, port = server.stdout.readline().strip().split(':')
        assert host == '127.0.0.1'

        def request(method, path, body=b'', kind='application/json'):
            conn = http.client.HTTPConnection(host, int(port), timeout=10)
            try:
                conn.request(method, path, body, {'Content-Type': kind})
                res = conn.getresponse()
                return res.status, res.read()
            finally:
                conn.close()

        detail = {'label': '🙂 café', 'bytes': base64.b64encode(b'\x00\xff').decode(), 'used': 3, 'limit': 8}
        nested = {'detail': detail, 'optional': {'case': 'Some', 'value': detail},
                  'outcome': {'case': 'Ok', 'value': detail}, 'message': {'case': 'Accepted', 'value': detail}}
        status, body = request('POST', '/v1/Documents/1', json.dumps(nested, ensure_ascii=False).encode())
        assert status == 201 and json.loads(body) == {'id': 1, **nested}, (status, body)
        candidate = {**detail, 'label': 'replaced'}
        command = {'key': 'first', 'args': {'candidate': candidate, 'received': {'case': 'Err', 'value': 'Rejected'},
                    'update': {'case': 'None'}, 'status': {'case': 'Pending'}}}
        assert request('POST', '/v1/Documents/1/replace', json.dumps(command).encode())[0] == 200
        assert request('POST', '/v1/Documents/1/replace', json.dumps(command, sort_keys=True).encode())[0] == 200
        assert request('GET', '/v1/Documents/1')[0] == 200
        stored = json.loads(request('GET', '/v1/Documents/1')[1])
        assert stored['detail'] == candidate and stored['optional'] == {'case': 'None'}
        conflict = json.loads(json.dumps(command))
        conflict['args']['candidate']['label'] = 'different'
        assert request('POST', '/v1/Documents/1/replace', json.dumps(conflict).encode())[0] == 409
        assert request('POST', '/v2/Documents/1/replace', cbor({'key': 'first', 'args': {
            'candidate': {**candidate, 'bytes': b'\x00\xff'}, 'received': {'case': 'Err', 'value': 'Rejected'},
            'update': {'case': 'None'}, 'status': {'case': 'Pending'}}}), 'application/cbor')[0] == 409
        form = b'key=first&candidate=' + json.dumps(candidate).encode() + b'&received=%7B%22case%22%3A%22Err%22%2C%22value%22%3A%22Rejected%22%7D&update=%7B%22case%22%3A%22None%22%7D&status=%7B%22case%22%3A%22Pending%22%7D'
        assert request('POST', '/v3/Documents/1/replace', form, 'application/x-www-form-urlencoded')[0] == 409
        for payload in [b'{"key":"bad","args":{"candidate":{},"candidate":{}}}',
                        json.dumps({**command, 'key': 'bad'}).encode() + b'trailing',
                        json.dumps(command).encode().replace(b'replaced', b'\xff'),
                        b' ' * 2049]:
            assert request('POST', '/v1/Documents/1/replace', payload)[0] in (400, 413)
        invalid = json.loads(json.dumps(nested))
        invalid['detail']['used'] = 9
        assert request('POST', '/v1/Documents/2', json.dumps(invalid).encode())[0] == 400
        with sqlite3.connect(db) as connection:
            raw = connection.execute('SELECT detail, optional, outcome, message FROM Documents WHERE id=1').fetchone()
            assert all(isinstance(value, bytes) for value in raw)
            assert json.loads(raw[0]) == candidate
            assert connection.execute('SELECT COUNT(*) FROM ral_internal_operations WHERE key=?', ('first',)).fetchone() == (1,)
        with socket.create_connection((host, int(port)), timeout=3) as sock:
            sock.sendall(b'POST /v1/Documents/1/replace HTTP/1.1\r\nHost: localhost\r\nContent-Length: 2\r\nContent-Length: 2\r\n\r\n{}')
            sock.shutdown(socket.SHUT_WR)
            assert not sock.recv(1024).startswith((b'HTTP/1.1 200', b'HTTP/1.1 201'))
    finally:
        server.terminate()
        server.wait(timeout=10)


if __name__ == '__main__':
    main()
