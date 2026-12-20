"""After integration, test bounded Hyper ingress on real loopback sockets.

Usage: python3 tests/smoke/http_ingress_smoke.py --compiler target/debug/ralc --out verification/http-ingress-NEW
No service or build runs until explicitly invoked by the integration owner.
"""
import argparse
from http.client import HTTPConnection
import json
import os
from pathlib import Path
import selectors
import socket
import sqlite3
import subprocess
import time

ROOT = Path(__file__).resolve().parents[2]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--compiler', type=Path, default=ROOT / 'target/debug/ralc')
    parser.add_argument('--out', type=Path, required=True)
    args = parser.parse_args()
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    binary = out / 'inventory'
    source = ROOT / 'examples/inventory.ral'
    subprocess.run([str(args.compiler.resolve(strict=True)), 'build', str(source), '-o', str(binary)], check=True, timeout=300)
    db = out / 'inventory.sqlite'
    subprocess.run([str(binary), 'init', str(db)], check=True, timeout=10)
    env = os.environ.copy()
    env['RAL_HTTP_WORKERS'] = '2'
    env['RAL_REQUEST_TIMEOUT_MS'] = '800'
    service = subprocess.Popen([str(binary), 'serve', str(db), '127.0.0.1:0'], env=env,
                               stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True)
    sockets = []
    try:
        with selectors.DefaultSelector() as selector:
            selector.register(service.stdout, selectors.EVENT_READ)
            assert selector.select(10), 'server startup failed'
            address = service.stdout.readline().strip()
        host, port = address.rsplit(':', 1)
        assert host == '127.0.0.1' and port.isdigit()
        address = (host, int(port))

        def partial(prefix):
            conn = socket.create_connection(address, timeout=3)
            conn.settimeout(3)
            conn.sendall(prefix)
            sockets.append(conn)
            return conn

        # Keep both configured workers waiting for *headers*; each must be
        # released by the absolute deadline without ever dispatching mutation.
        stalled = [partial(b'POST /Inventory/2 HTTP/1.1\r\nHost: localhost\r\n') for _ in range(2)]
        time.sleep(.1)
        # Fill exactly the accepted application queue. The OS backlog is not
        # claimed to be bounded by this experiment.
        queued = [partial(b'POST /Inventory/3 HTTP/1.1\r\nHost: localhost\r\n') for _ in range(16)]
        time.sleep(.1)
        overflow = partial(b'POST /Inventory/4 HTTP/1.1\r\nHost: localhost\r\n')
        overflow.settimeout(.25)
        try:
            rejected = overflow.recv(1024)
        except ConnectionResetError:
            rejected = b''
        assert rejected == b'', 'overflow was not closed before the header deadline'
        for sock in stalled:
            try:
                result = sock.recv(1024)
            except ConnectionResetError:
                result = b''
            assert not result.startswith((b'HTTP/1.1 200', b'HTTP/1.1 201')), 'partial headers dispatched'
        for sock in queued:
            sock.close()
        sockets = [sock for sock in sockets if sock not in queued]
        # Leave a partial body open and require refusal without applying it.
        body = partial(b'POST /Inventory/2 HTTP/1.1\r\nHost: localhost\r\nContent-Length: 100\r\n\r\n{"stock":')
        try:
            incomplete = body.recv(1024)
        except ConnectionResetError:
            incomplete = b''
        assert not incomplete.startswith((b'HTTP/1.1 200', b'HTTP/1.1 201')), 'partial body applied'
        with sqlite3.connect(db) as connection:
            assert connection.execute('SELECT count(*) FROM Inventory').fetchone()[0] == 0
        # The same native service must recover when expired admissions clear.
        deadline = time.monotonic() + 3
        while True:
            connection = HTTPConnection(*address, timeout=2)
            try:
                connection.request('POST', '/Inventory/1', json.dumps({
                    'stock': 3, 'reserved': 0, 'total': 3, 'status': 'Open', 'enabled': True,
                }), {'Content-Type': 'application/json'})
                response = connection.getresponse()
                payload = response.read()
                if response.status == 201:
                    assert json.loads(payload)['stock'] == 3
                    break
            except (ConnectionError, OSError):
                pass
            finally:
                connection.close()
            assert time.monotonic() < deadline, 'server failed to recover from saturated queue'
            time.sleep(.05)
        with sqlite3.connect(db) as connection:
            assert connection.execute('SELECT id,stock FROM Inventory').fetchall() == [(1, 3)]
        (out / 'result.json').write_text(json.dumps({'passed': True, 'stalled_headers': 2,
            'queued_connections': 16, 'overflow_not_dispatched': True, 'partial_body_not_committed': True}))
        print(json.dumps({'passed': True, 'receipts': str(out / 'result.json')}))
    finally:
        for sock in sockets:
            sock.close()
        service.terminate()
        try:
            service.wait(timeout=5)
        except subprocess.TimeoutExpired:
            service.kill()
            service.wait(timeout=5)
        service.stdout.close()


if __name__ == '__main__':
    main()
