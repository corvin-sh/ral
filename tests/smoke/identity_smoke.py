"""Native protected service: tenants, replay, challenge, session and capability revocation.

Usage: python3 tests/smoke/identity_smoke.py --compiler target/debug/ralc
This test never prints a bearer, key, challenge, credential file or response body.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
from http.client import HTTPConnection
import json
import os
from pathlib import Path
import secrets
import selectors
import subprocess
import tempfile
from threading import Barrier
import time

ROOT = Path(__file__).resolve().parents[2]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--compiler', type=Path, default=ROOT / 'target/debug/ralc')
    options = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix='ral-identity-') as temp:
        root = Path(temp)
        binary, database, auth_file = root / 'service', root / 'service.sqlite', root / 'auth.json'
        built = subprocess.run([str(options.compiler.resolve()), 'build',
                                str(ROOT / 'examples/multi-tenant.ral'), '-o', str(binary)],
                               capture_output=True, timeout=300)
        assert built.returncode == 0, 'multi-tenant native compiler build failed'
        initialized = subprocess.run([str(binary), 'init', str(database)], capture_output=True, timeout=20)
        assert initialized.returncode == 0, 'multi-tenant schema init failed'
        a, b, c, reader, expired = (secrets.token_urlsafe(48) for _ in range(5))
        auth_file.write_text(json.dumps({'credentials': [
            {'token': a, 'subject': 1, 'tenant': 10, 'role': 1},
            {'token': b, 'subject': 1, 'tenant': 20, 'role': 1},
            {'token': c, 'subject': 2, 'tenant': 10, 'role': 1},
            {'token': reader, 'subject': 1, 'tenant': 10, 'role': 2},
            {'token': expired, 'subject': 1, 'tenant': 10, 'role': 1,
             'expires': int(time.time()) - 1},
        ]}))
        auth_file.chmod(0o600)
        env = os.environ.copy()
        env.pop('RAL_AUTH_TOKEN', None)
        env.pop('RAL_AUTH_FILE', None)
        denied = subprocess.run([str(binary), 'serve', str(database), '127.0.0.1:0'],
                                env=env, capture_output=True, timeout=10)
        assert denied.returncode != 0 and not denied.stdout, 'protected startup accepted missing auth config'
        env['RAL_AUTH_FILE'] = str(auth_file)
        server = subprocess.Popen([str(binary), 'serve', str(database), '127.0.0.1:0'],
                                  env=env, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True)
        try:
            with selectors.DefaultSelector() as selector:
                selector.register(server.stdout, selectors.EVENT_READ)
                assert selector.select(15), 'protected server did not listen'
                address = server.stdout.readline().strip()
            assert address.startswith('127.0.0.1:'), 'server unexpectedly bound publicly'
            host, port = address.rsplit(':', 1)
            assert port.isdecimal()

            def call(method, route, token=None, data=None, expected=200):
                conn = HTTPConnection(host, int(port), timeout=10)
                payload = json.dumps(data).encode() if data is not None else b''
                headers = {'Content-Type': 'application/json'}
                if token is not None:
                    headers['Authorization'] = 'Bearer ' + token
                conn.request(method, route, payload, headers)
                response = conn.getresponse()
                body = response.read()
                status = response.status
                conn.close()
                allowed = expected if isinstance(expected, tuple) else (expected,)
                assert status in allowed, f'{method} {route}: expected {allowed}, got {status}'
                return json.loads(body)

            row1 = {'owner_id': 1, 'tenant_id': 10, 'stock': 5}
            row2 = {'owner_id': 1, 'tenant_id': 20, 'stock': 5}
            row3 = {'owner_id': 2, 'tenant_id': 10, 'stock': 5}
            call('POST', '/Inventory/1', a, row1, 201)
            call('POST', '/Inventory/2', b, row2, 201)
            call('POST', '/Inventory/3', c, row3, 201)
            for who in [b, c, expired]:
                call('GET', '/Inventory/1', who, expected=401 if who == expired else 403)
            call('GET', '/Inventory/2', a, expected=403)
            call('GET', '/Inventory/3', a, expected=403)
            call('GET', '/Inventory/1', reader)
            call('POST', '/Inventory/1/reserve', reader,
                 {'key': 'reader-cannot-write', 'args': {'q': 1}}, 403)
            request = {'key': 'exactly-once-one', 'args': {'q': 1}}
            call('POST', '/Inventory/1/reserve', b, request, 403)
            first = call('POST', '/Inventory/1/reserve', a, request)
            assert first['stock'] == 4
            assert call('POST', '/Inventory/1/reserve', a, request) == first, 'authorized replay changed history'
            call('POST', '/Inventory/1/reserve', b, request, 403)
            call('GET', '/Inventory/1', reader, expected=403)  # attribute changed transactionally

            challenge = call('POST', '/ral/challenge', a, {}, 201)['challenge']
            session = call('POST', '/ral/session', a, {'challenge': challenge}, 201)['session']
            call('POST', '/ral/session', a, {'challenge': challenge}, 403)
            call('GET', '/Inventory/1', session)
            capability = call('POST', '/ral/capability', session,
                              {'resource': 'Inventory', 'row_id': 1, 'action': 'read', 'seconds': 120}, 201)['capability']
            child = call('POST', '/ral/capability', capability,
                         {'resource': 'Inventory', 'row_id': 1, 'action': 'read', 'seconds': 60}, 201)['capability']
            call('GET', '/Inventory/1', child)
            call('GET', '/Inventory/2', child, expected=403)
            call('POST', '/Inventory/1/reserve', child,
                 {'key': 'read-cap-not-write', 'args': {'q': 1}}, 403)
            call('POST', '/ral/capability', child,
                 {'resource': 'Inventory', 'row_id': 1, 'action': 'write', 'seconds': 60}, 403)
            call('POST', '/ral/capability/revoke', session, {'capability': capability})
            call('GET', '/Inventory/1', child, expected=401)
            # Hold a real HTTP request incomplete at the transport boundary.
            # Revocation commits before the last body bytes make it executable.
            pending_challenge = call('POST', '/ral/challenge', a, {}, 201)['challenge']
            pending_session = call('POST', '/ral/session', a, {'challenge': pending_challenge}, 201)['session']
            pending_body = json.dumps({'key':'revoked-while-pending','args':{'q':1}}).encode()
            pending = HTTPConnection(host, int(port), timeout=10)
            try:
                pending.putrequest('POST','/Inventory/1/reserve')
                pending.putheader('Authorization','Bearer ' + pending_session)
                pending.putheader('Content-Type','application/json')
                pending.putheader('Content-Length',str(len(pending_body)))
                pending.endheaders()
                pending.send(pending_body[:1])
                call('POST','/ral/session/end',pending_session,{})
                pending.send(pending_body[1:])
                pending_response = pending.getresponse()
                assert pending_response.status == 401, 'pending revoked request executed'
                assert pending_session.encode() not in pending_response.read(), 'bearer disclosed in rejection'
            finally:
                pending.close()
            assert call('GET', '/Inventory/1', a)['stock'] == 4
            barrier = Barrier(2)
            def race_reserve():
                barrier.wait()
                return call('POST', '/Inventory/1/reserve', session,
                            {'key': 'revocation-race', 'args': {'q': 1}}, (200, 401))
            def race_revoke():
                barrier.wait()
                return call('POST', '/ral/session/revoke-all', a, {})
            with ThreadPoolExecutor(max_workers=2) as pool:
                reserve = pool.submit(race_reserve)
                revoked = pool.submit(race_revoke)
                outcome = reserve.result(timeout=15)
                revoked.result(timeout=15)
            current = call('GET', '/Inventory/1', a)
            assert current['stock'] == (4 if 'error' in outcome else 3)
            call('POST', '/Inventory/1/reserve', session, request, 401)
            call('GET', '/Inventory/2', b)
            fresh_challenge = call('POST', '/ral/challenge', a, {}, 201)['challenge']
            new_session = call('POST', '/ral/session', a, {'challenge': fresh_challenge}, 201)['session']
            call('GET', '/Inventory/1', new_session)
            rotated_challenge = call('POST', '/ral/challenge', a, {}, 201)['challenge']
            replacement = call('POST', '/ral/credential/rotate', a,
                               {'challenge': rotated_challenge}, 201)['credential']
            call('POST', '/ral/credential/rotate', a, {'challenge': rotated_challenge}, 401)
            call('GET', '/Inventory/1', a, expected=401)
            call('GET', '/Inventory/1', new_session, expected=401)
            call('GET', '/Inventory/1', replacement)
            assert len({challenge, session, capability, child, replacement}) == 5
            # No issued token may leak through any *ordinary* failure body.
            failure = call('GET', '/Inventory/2', replacement, expected=403)
            output = json.dumps(failure)
            assert all(secret not in output for secret in [a,b,c,reader,expired,challenge,session,capability,child,replacement])
            print('native multi-tenant identity scenario passed')
        finally:
            if server.poll() is None:
                server.terminate()
            server.wait(timeout=10)
            server.stdout.close()


if __name__ == '__main__':
    main()
