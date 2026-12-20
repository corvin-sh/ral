"""Run a generated RAL client against one controlled loopback transport boundary.

Usage: python3 tests/smoke/http_client_smoke.py --compiler target/debug/ralc --out verification/http-client-NEW
No public bind or process starts until this script is explicitly invoked by integration.
"""
import argparse
from http.client import HTTPConnection
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import json
import os
from pathlib import Path
import secrets
import selectors
import socket
import subprocess
import tempfile
import threading
import time

ROOT = Path(__file__).resolve().parents[2]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--compiler', type=Path, default=ROOT / 'target/debug/ralc')
    parser.add_argument('--out', type=Path, required=True)
    args = parser.parse_args()
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    token = secrets.token_urlsafe(48)
    operator = secrets.token_urlsafe(48)
    effects = []
    scripted = ['ok', 'flush', 'bad_schema', 'redirect', 'partial', 'disconnect', 'slow']
    lock = threading.Lock()
    flush_applied = threading.Event()
    flush_release = threading.Event()
    health_down = threading.Event()
    health_slow = threading.Event()

    class Dependency(BaseHTTPRequestHandler):
        protocol_version = 'HTTP/1.1'

        def log_message(self, *_args):
            pass

        def do_HEAD(self):
            assert self.path == '/health'
            if health_slow.is_set():
                time.sleep(.4)
            try:
                self.send_response(503 if health_down.is_set() else 200)
                self.send_header('Content-Length', '0')
                self.end_headers()
            except (BrokenPipeError, ConnectionResetError):
                pass

        def do_POST(self):
            with lock:
                action = scripted.pop(0)
            assert self.path == '/effect'
            length = int(self.headers.get('Content-Length', '0'))
            payload = self.rfile.read(length)
            assert json.loads(payload) == {'count': 1}
            if action in ('disconnect', 'flush'):
                effects.append(action)
            if action == 'flush':
                flush_applied.set()
                assert flush_release.wait(3), 'caller did not release the committed remote effect'
            if action == 'slow':
                time.sleep(.5)
            if action == 'disconnect':
                self.connection.shutdown(socket.SHUT_RDWR)
                self.connection.close()
                return
            if action == 'redirect':
                self.send_response(302)
                self.send_header('Location', 'http://127.0.0.2/private')
                content = b''
            elif action == 'bad_schema':
                self.send_response(200)
                content = b'{"result":{"count":999,"status":{"case":"Good"}}}'
            elif action == 'partial':
                self.send_response(200)
                self.send_header('Content-Type', 'application/json')
                self.send_header('Content-Length', '30')
                self.end_headers()
                self.wfile.write(b'{"count":')
                self.connection.shutdown(socket.SHUT_RDWR)
                self.connection.close()
                return
            else:
                self.send_response(200)
                content = b'{"result":{"count":3,"status":{"case":"Good"}}}'
            self.send_header('Content-Type', 'application/json')
            self.send_header('Content-Length', str(len(content)))
            self.end_headers()
            try:
                self.wfile.write(content)
            except (BrokenPipeError, ConnectionResetError):
                pass

    dependency = ThreadingHTTPServer(('127.0.0.1', 0), Dependency)
    service = None
    with tempfile.TemporaryDirectory(prefix='ral-http-credential-') as private:
        auth_file = Path(private) / 'auth.json'
        descriptor = os.open(auth_file, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o600)
        with os.fdopen(descriptor, 'w') as stream:
            json.dump({'credentials': [{'token': token, 'subject': 1, 'tenant': 2, 'role': 3},
                                       {'token': operator, 'subject': 0, 'tenant': 0, 'role': 0}]}, stream)
        backend = threading.Thread(target=dependency.serve_forever, daemon=True)
        backend.start()
        try:
            source = out / 'client.ral'
            original = (ROOT / 'examples/outbound-count.ral').read_text()
            source.write_text(original.replace('port: 18443;', f'port: {dependency.server_port};')
                              .replace('type Count = Int[0, 10];',
                                       'type Count = Int[0, 10];\nvariant Status { Good, Bad(Count) }\nrecord Receipt { count: Count; status: Status; }')
                              .replace('response { count: Count; }', 'response { result: Receipt; }'))
            binary = out / 'client'
            subprocess.run([str(args.compiler.resolve(strict=True)), 'build', str(source), '-o', str(binary)],
                           check=True, timeout=300)
            database = out / 'client.sqlite'
            subprocess.run([str(binary), 'init', str(database)], check=True, timeout=10)
            environment = os.environ.copy()
            environment['RAL_AUTH_FILE'] = str(auth_file)
            environment['RAL_HTTP_APPROVED_IPS'] = '127.0.0.1'
            environment['RAL_REQUEST_TIMEOUT_MS'] = '150'
            service = subprocess.Popen([str(binary), 'serve', str(database), '127.0.0.1:0'],
                                       env=environment, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True)
            with selectors.DefaultSelector() as selector:
                selector.register(service.stdout, selectors.EVENT_READ)
                assert selector.select(10), 'service startup failed'
                address = service.stdout.readline().strip()
            host, port = address.rsplit(':', 1)
            assert host == '127.0.0.1' and port.isdigit()
            port = int(port)
            receipts = []

            def readiness(credential):
                conn = HTTPConnection(host, port, timeout=5)
                try:
                    conn.request('GET', '/_ready', headers={'Authorization': 'Bearer ' + credential})
                    response = conn.getresponse()
                    payload = json.loads(response.read())
                    receipts.append({'scenario': 'readiness', 'status': response.status,
                                     'value': payload if response.status < 400 else payload['error']['code']})
                    return response.status
                finally:
                    conn.close()

            def call(label):
                conn = HTTPConnection(host, port, timeout=5)
                try:
                    conn.request('POST', '/@client/CountService', '{"count":1}',
                                 {'Authorization': 'Bearer ' + token, 'Content-Type': 'application/json'})
                    try:
                        result = conn.getresponse()
                        payload = json.loads(result.read())
                    except (ConnectionError, OSError):
                        if label != 'slow':
                            raise
                        receipts.append({'scenario': label, 'status': 'deadline_closed_connection'})
                        return None, None
                    assert result.getheader('X-Request-Id')
                    receipts.append({'scenario': label, 'status': result.status,
                                     'value': payload if result.status < 400 else payload['error']['code']})
                    return result.status, payload
                finally:
                    conn.close()

            assert readiness(token) == 403, 'tenant-scoped caller cannot inspect global readiness'
            assert readiness(operator) == 200
            health_down.set()
            assert readiness(operator) == 503, 'declared dependency failure must fail readiness'
            health_down.clear()
            assert readiness(operator) == 200
            health_slow.set()
            started = time.monotonic()
            try:
                slow_ready = readiness(operator)
                assert slow_ready == 503
            except (ConnectionError, OSError):
                receipts.append({'scenario': 'slow_readiness', 'status': 'deadline_closed_connection'})
            assert time.monotonic() - started < .6, 'slow probe exceeded the absolute inbound deadline'
            health_slow.clear()
            assert readiness(operator) == 200
            malformed = HTTPConnection(host, port, timeout=5)
            try:
                malformed.request('POST', '/@client/CountService', json.dumps({token: token}),
                                  {'Authorization': 'Bearer ' + token, 'Content-Type': 'application/json'})
                rejected = malformed.getresponse()
                rejected_body = rejected.read()
                assert rejected.status == 400 and token.encode() not in rejected_body
                receipts.append({'scenario': 'malformed_secret_field', 'status': rejected.status})
            finally:
                malformed.close()
            assert call('ok') == (200, {'result': {'count': 3, 'status': {'case': 'Good'}}})
            # Close the inbound connection only after the remote effect is observed,
            # while its response is held back. Cancellation cannot undo or replay it.
            raw = socket.create_connection((host, port), timeout=2)
            raw.sendall((f'POST /@client/CountService HTTP/1.1\r\nHost: {host}\r\n'
                         f'Authorization: Bearer {token}\r\nContent-Type: application/json\r\n'
                         'Content-Length: 11\r\n\r\n{"count":1}').encode())
            assert flush_applied.wait(3), 'remote effect did not reach the response barrier'
            raw.shutdown(socket.SHUT_RDWR)
            raw.close()
            flush_release.set()
            for action, code in [('bad_schema', 'invalid_response'), ('redirect', 'redirect_denied'),
                                 ('partial', 'outcome_unknown'), ('disconnect', 'outcome_unknown'),
                                 ('slow', 'deadline_exceeded')]:
                status, payload = call(action)
                if action == 'slow' and status is None:
                    continue
                assert status >= 400 and payload['error']['code'] == code, action
            assert effects == ['flush', 'disconnect'], 'remote side effects were lost or replayed'
            assert not scripted, 'not all transport scenarios reached the remote endpoint'
            (out / 'result.json').write_text(json.dumps({'passed': True, 'cases': receipts, 'effects': effects}, indent=2))
            print(json.dumps({'passed': True, 'receipts': str(out / 'result.json')}))
        finally:
            flush_release.set()
            if service is not None:
                service.terminate()
                try:
                    service.wait(timeout=5)
                except subprocess.TimeoutExpired:
                    service.kill()
                    service.wait(timeout=5)
                service.stdout.close()
            dependency.shutdown()
            dependency.server_close()
            backend.join(timeout=5)


if __name__ == '__main__':
    main()
