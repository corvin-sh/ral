"""Native versioned-protocol regressions. Run only after compiler/runtime integration."""
import argparse
import base64
import http.client
import json
from pathlib import Path
import os
import selectors
import socket
import sqlite3
import subprocess

ROOT = Path(__file__).resolve().parents[2]


def cbor_text(value):
    data = value.encode('utf-8')
    assert len(data) < 24
    return bytes([0x60 + len(data)]) + data


def cbor_command(key, delta):
    assert 0 <= delta < 24
    return b'\xa2' + cbor_text('args') + b'\xa1' + cbor_text('delta') + bytes([delta]) + cbor_text('key') + cbor_text(key)


def main():
    p = argparse.ArgumentParser()
    p.add_argument('--compiler', type=Path, default=ROOT / 'target/debug/ralc')
    p.add_argument('--out', required=True, type=Path)
    args = p.parse_args()
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    binary, db = out / 'protocol', out / 'protocol.sqlite'
    subprocess.run([str(args.compiler.resolve()), 'build', str(ROOT / 'examples/versioned-protocol.ral'), '-o', str(binary)], check=True, timeout=300)
    subprocess.run([str(binary), 'init', str(db)], check=True, timeout=20)
    server = subprocess.Popen([str(binary), 'serve', str(db), '127.0.0.1:0'], stdout=subprocess.PIPE, stderr=(out / 'server.stderr').open('w'), text=True)
    records = []
    try:
        with selectors.DefaultSelector() as selector:
            selector.register(server.stdout, selectors.EVENT_READ)
            assert selector.select(15), 'server startup deadline'
            addr = server.stdout.readline().strip()
        host, port = addr.split(':')
        assert host == '127.0.0.1'
        port = int(port)

        def request(method, path, payload=b'', content_type='application/json', headers=()):
            conn = http.client.HTTPConnection(host, port, timeout=10)
            try:
                conn.putrequest(method, path)
                if content_type:
                    conn.putheader('Content-Type', content_type)
                conn.putheader('Content-Length', str(len(payload)))
                for name, value in headers:
                    conn.putheader(name, value)
                conn.endheaders(payload)
                res = conn.getresponse()
                data = res.read()
                records.append((method, path, res.status, len(data)))
                return res.status, data, res.headers
            finally:
                conn.close()

        def json_post(path, value, headers=()):
            status, data, _ = request('POST', path, json.dumps(value, ensure_ascii=False).encode(), headers=headers)
            return status, json.loads(data)

        assert json_post('/v1/Counter/1', {'enabled': True, 'value': 0}) == (201, {'enabled': True, 'id': 1, 'value': 0})
        assert json_post('/v1/Counter/1/add', {'key': 'ident', 'args': {'delta': 3}}) == (200, {'enabled': True, 'id': 1, 'value': 3})
        # Canonical identity is decoded scalar values, not JSON spelling, order or whitespace.
        assert request('POST', '/v1/Counter/1/add', b'{ "args":{"delt\\u0061":3},"key":"ident" }')[0] == 200
        assert json_post('/v1/Counter/1/add', {'key': 'ident', 'args': {'delta': 4}})[0] == 409
        status, streamed, headers = request('GET', '/v1/Counter/1')
        assert status == 200 and headers['Content-Type'] == 'application/json'
        assert json.loads(streamed) == {'enabled': True, 'id': 1, 'value': 3}
        assert streamed == b'{"enabled":true,"id":1,"value":3}'

        status, _, _ = request('POST', '/v2/Counter/1/add', b'key=form&delta=2', 'application/x-www-form-urlencoded')
        assert status == 200
        assert request('POST', '/v2/Counter/1/add', b'key=form&delta=2&delta=3', 'application/x-www-form-urlencoded')[0] == 400
        assert request('POST', '/v2/Counter/1/add', b'key=form&delta=%FF', 'application/x-www-form-urlencoded')[0] == 400
        assert request('POST', '/v2/Counter/1/add', b'key=form&delta=%GG', 'application/x-www-form-urlencoded')[0] == 400
        assert request('POST', '/v2/Counter/1/add', b'key=form&delta=2', 'text/plain')[0] == 415
        assert request('POST', '/v2/Counter/1/add', b'key=form&delta=2',
                       'application/x-www-form-urlencoded; charset=iso-8859-1')[0] == 415

        boundary = 'ral-boundary'
        def part(name, value):
            return f'--{boundary}\r\nContent-Disposition: form-data; name="{name}"\r\n\r\n{value}\r\n'.encode()
        multipart = part('key', 'multipart') + part('delta', '4') + f'--{boundary}--\r\n'.encode()
        status, data, _ = request('POST', '/v3/Counter/1/add', multipart, 'multipart/form-data; boundary=' + boundary)
        assert status == 200 and json.loads(data)['value'] == 9
        for malformed in [part('key', 'bad') + part('delta', '1') + part('delta', '2') + f'--{boundary}--\r\n'.encode(),
                          b'--ral-boundary\r\nBroken: header\r\n\r\nvalue\r\n--ral-boundary--\r\n']:
            assert request('POST', '/v3/Counter/1/add', malformed, 'multipart/form-data; boundary=' + boundary)[0] == 400
        file_part = part('key', 'file') + b'--ral-boundary\r\nContent-Disposition: form-data; name="delta"; filename="payload"\r\n\r\n2\r\n--ral-boundary--\r\n'
        assert request('POST', '/v3/Counter/1/add', file_part, 'multipart/form-data; boundary=' + boundary)[0] == 400
        cbor = cbor_command('binary', 2)
        status, data, headers = request('POST', '/v4/Counter/1/add', cbor, 'application/cbor', [('Accept', 'application/cbor')])
        assert status == 200 and headers['Content-Type'] == 'application/cbor' and data
        assert request('POST', '/v4/Counter/1/add', cbor + b'\x00', 'application/cbor')[0] == 400
        repeated_key = b'\xa3' + cbor_text('args') + b'\xa1' + cbor_text('delta') + b'\x01' + cbor_text('key') + cbor_text('dup') + cbor_text('key') + cbor_text('dup')
        assert request('POST', '/v4/Counter/1/add', repeated_key, 'application/cbor')[0] == 400
        status, encoded, headers = request('POST', '/v7/Counter/1/add', base64.b64encode(cbor_command('b64', 1)), 'application/base64+cbor', [('Accept', 'application/base64+cbor')])
        assert status == 200 and headers['Content-Type'] == 'application/base64+cbor' and base64.b64decode(encoded)[0] == 0xa3
        assert request('POST', '/v7/Counter/1/add', b'!!!!', 'application/base64+cbor')[0] == 400
        assert json_post('/v1/Counter/1/add', {'key': 'binary', 'args': {'delta': 2}})[0] == 409
        assert json_post('/v5/Counter/1/add?delta=2', {'key': 'query', 'args': {}})[0] == 200
        assert json_post('/v6/Counter/1/add', {'key': 'header', 'args': {}}, [('X-Ral-delta', '2')])[0] == 200
        assert json_post('/v5/Counter/1/add?delta=2&delta=3', {'key': 'new', 'args': {}})[0] == 400
        assert json_post('/v6/Counter/1/add', {'key': 'new', 'args': {}}, [('X-Ral-delta', '1'), ('X-Ral-delta', '2')])[0] == 400
        assert json_post('/v1/Counter/1/add', {'key': 'unicode', 'args': {'delta': 1}, 'k\\u0065y': 'other'})[0] == 400
        for payload in [b'{"key":"x","args":{"delta":1},"key":"y"}', b'{"key":"x","args":{"delta":1,"delt\\u0061":2}}', b'{"key":"\xff","args":{"delta":1}}', b'{"key":"x","args":{"delta":1}} trailing']:
            assert request('POST', '/v1/Counter/1/add', payload)[0] == 400
        assert request('POST', '/v1/Counter/1/add', b' ' * 513)[0] == 413
        assert request('POST', '/v1/Counter/1/add', b' ' * 65537)[0] == 413
        assert request('POST', '/v1/Counter/1/add', b'{"key":"bad","args":{"delta":1}}', headers=[('Accept', 'text/plain')])[0] == 406
        assert request('GET', '/v1/Counter/1', b'extra')[0] == 400
        assert request('PUT', '/v1/Counter/1')[0] == 405
        assert request('GET', '/v1/Counter/1/../1')[0] == 400
        assert request('GET', '/v01/Counter/1')[0] == 400
        assert request('GET', '/v1/Counter/1?unknown=1')[0] == 400

        # Raw HTTP framing is checked at the actual server, separately from JSON decoder.
        for raw in [
            b'POST /v1/Counter/1/add HTTP/1.1\r\nHost: localhost\r\nContent-Length: 5\r\nContent-Length: 5\r\n\r\nabcde',
            b'POST /v1/Counter/1/add HTTP/1.1\r\nHost: localhost\r\nContent-Length: 4\r\nTransfer-Encoding: chunked\r\n\r\n0\r\n\r\n',
            b'POST /v1/Counter/1/add HTTP/1.1\r\nHost: localhost\r\nContent-Length: 30\r\n\r\nabc',
        ]:
            with socket.create_connection((host, port), timeout=3) as sock:
                sock.settimeout(4)
                sock.sendall(raw)
                sock.shutdown(socket.SHUT_WR)
                try:
                    response = sock.recv(1024)
                except (ConnectionResetError, TimeoutError):
                    response = b''
                assert not response.startswith(b'HTTP/1.1 200') and not response.startswith(b'HTTP/1.1 201'), response
        assert json_post('/v1/Counter/1/add', {'key': 'café', 'args': {'delta': 0}})[0] == 200
        assert request('POST', '/v1/Counter/1/add', b'{"key":"caf\\u00e9","args":{"delta":0}}')[0] == 200
        assert json_post('/v1/Counter/1/add', {'key': 'cafe\u0301', 'args': {'delta': 1}})[0] == 200
        assert request('POST', '/v1/Counter/1/add', b'{"key":"\\ud800","args":{"delta":1}}')[0] == 400
        assert request('POST', '/v1/Counter/1/add', json.dumps({'key': 'é' * 65, 'args': {'delta': 1}}).encode())[0] == 400
        assert request('POST', '/v1/Counter/1/add', b'{"key":"bad","args":{"delta":1}}', headers=[('Accept', 'application/json;q=0')])[0] == 406
        with sqlite3.connect(db) as conn:
            assert conn.execute('SELECT value FROM Counter WHERE id=1').fetchone() == (17,)
            stored = conn.execute('SELECT transition_name FROM ral_internal_operations WHERE key=?', ('ident',)).fetchone()[0]
            assert stored.startswith('v1:add_v1:add:')
            assert conn.execute('SELECT count(*) FROM ral_internal_operations').fetchone()[0] == 9
        # Authentication is minted before typed route decoding; replay still
        # checks CURRENT ownership inside the keyed transaction.
        owned_binary, owned_db = out / 'owned-protocol', out / 'owned.sqlite'
        subprocess.run([str(args.compiler.resolve()), 'build', str(ROOT / 'examples/protocol-owned.ral'), '-o', str(owned_binary)], check=True, timeout=300)
        subprocess.run([str(owned_binary), 'init', str(owned_db)], check=True, timeout=20)
        auth_file = out / 'credentials.json'
        owner_token, other_token = 'a' * 40, 'b' * 40
        auth_file.write_text(json.dumps({'credentials': [{'token': owner_token, 'subject': 1},
                                                         {'token': other_token, 'subject': 2}]}))
        auth_file.chmod(0o600)
        environment = os.environ.copy()
        environment['RAL_AUTH_FILE'] = str(auth_file)
        owned_server = subprocess.Popen([str(owned_binary), 'serve', str(owned_db), '127.0.0.1:0'],
                                        env=environment, stdout=subprocess.PIPE,
                                        stderr=(out / 'owned-server.stderr').open('w'), text=True)
        try:
            with selectors.DefaultSelector() as selector:
                selector.register(owned_server.stdout, selectors.EVENT_READ)
                assert selector.select(15), 'protected server startup deadline'
                owned_addr = owned_server.stdout.readline().strip()
            host, owned_port = owned_addr.split(':')
            assert host == '127.0.0.1'
            port = int(owned_port)
            principal = [('Authorization', 'Bearer ' + owner_token)]
            intruder = [('Authorization', 'Bearer ' + other_token)]
            assert json_post('/v1/Owned/1', {'owner_id': 1, 'value': 0}, principal)[0] == 201
            command = {'key': 'owned-history', 'args': {'n': 2}}
            assert json_post('/v1/Owned/1/bump', command, principal)[0] == 200
            assert json_post('/v1/Owned/1/bump', command, intruder)[0] == 403
            assert json_post('/v1/Owned/1/bump', command)[0] == 401
            assert json_post('/v1/Owned/1/bump', command, principal)[1]['value'] == 2
            with sqlite3.connect(owned_db) as conn:
                assert conn.execute('SELECT value FROM Owned WHERE id=1').fetchone() == (2,)
                assert conn.execute('SELECT count(*) FROM ral_internal_operations').fetchone()[0] == 1
        finally:
            owned_server.terminate()
            owned_server.wait(timeout=10)
            owned_server.stdout.close()
        (out / 'result.json').write_text(json.dumps({'status': 'passed', 'requests': records, 'scope': 'native loopback HTTP and SQLite; no model-to-implementation refinement'}, indent=2))
    finally:
        server.terminate()
        server.wait(timeout=10)
        server.stdout.close()


if __name__ == '__main__':
    main()
