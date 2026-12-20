"""Native order composition: multi-row effects, authority, durable work, HTTP client,
storage, migration history and audit.

Run only after the source/runtime integration owner merges the prerequisites:
python3 tests/smoke/order_composition_smoke.py --compiler target/debug/ralc --out /tmp/ral-full-order-new
This fixture exercises actual generated HTTP/SQLite/queue/object/client adapters, not source-text wiring.
"""
import argparse
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import json
import os
from pathlib import Path
import re
import selectors
import signal
import sqlite3
import subprocess
import threading
import time
import urllib.error
import urllib.request

ROOT = Path(__file__).resolve().parents[2]
TRACE = '00-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01'


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--compiler', type=Path, required=True)
    parser.add_argument('--out', type=Path, required=True)
    args = parser.parse_args()
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    receipts, deliveries, committed, lookups, servers = [], [], [], [], []
    readiness_down = threading.Event()
    readiness_probes = []
    token = 'a' * 64
    other = 'b' * 64
    other_tenant = 'c' * 64
    auth = out / 'auth.json'
    auth.write_text(json.dumps({'credentials': [{'token': token, 'subject': 7},
                                                 {'token': other, 'subject': 8},
                                                 {'token': other_tenant, 'subject': 7, 'tenant': 1}]}))
    auth.chmod(0o600)
    secret = out / 'secrets.json'
    secret.write_text(json.dumps({'secrets': [
        {'name': 'storage_link_key', 'value': '01234567890123456789012345678901'},
    ]}))
    secret.chmod(0o600)
    collector = out / 'events.jsonl'
    collector.touch()
    db, binary = out / 'order.sqlite', out / 'order'
    env = dict(os.environ, RAL_AUTH_FILE=str(auth), RAL_HTTP_APPROVED_IPS='127.0.0.1',
               RAL_TELEMETRY_FILE=str(collector), RAL_SECRET_FILE=str(secret))

    class Billing(BaseHTTPRequestHandler):
        def do_HEAD(self):
            assert self.path == '/health'
            readiness_probes.append(time.monotonic())
            self.send_response(503 if readiness_down.is_set() else 200)
            self.send_header('Content-Length', '0')
            self.end_headers()

        def do_POST(self):
            assert self.path == '/effect'
            payload = json.loads(self.rfile.read(int(self.headers['Content-Length'])))
            deliveries.append({'count': payload['count'], 'traceparent': self.headers.get('traceparent')})
            # A 503 alone never certifies non-application. The test dependency
            # records no effect on this branch; the typed Lookup below must
            # confirm that fact before the caller issues another POST.
            failure = len(deliveries) == 1
            if not failure:
                committed.append(payload['count'])
            encoded = json.dumps({'count': payload['count']}).encode()
            self.send_response(503 if failure else 200)
            self.send_header('Content-Type', 'application/json')
            self.send_header('Content-Length', str(len(encoded)))
            self.end_headers()
            self.wfile.write(encoded)
        def do_GET(self):
            assert self.path == '/lookup'
            lookups.append(self.headers.get('traceparent'))
            if len(lookups) == 1:
                self.close_connection = True
                try:
                    self.connection.shutdown(2)  # first idempotent GET has unknown transport result
                except OSError:
                    pass
                return
            encoded = json.dumps({'count': sum(committed)}).encode()
            self.send_response(200)
            self.send_header('Content-Type', 'application/json')
            self.send_header('Content-Length', str(len(encoded)))
            self.end_headers()
            self.wfile.write(encoded)
        def log_message(self, *_):
            pass

    dependency = ThreadingHTTPServer(('127.0.0.1', 0), Billing)
    thread = threading.Thread(target=dependency.serve_forever, daemon=True)
    thread.start()
    source = (ROOT / 'examples/observed-order.ral').read_text().replace(
        'port: 18443;', f'port: {dependency.server_port};')
    assert 'port: 18443;' not in source
    prepared = out / 'observed-order.ral'
    prepared.write_text(source)

    def command(*argv):
        output = subprocess.run([str(item) for item in argv], env=env, capture_output=True, text=True, timeout=300)
        receipts.append({'command': [str(item) for item in argv], 'exit': output.returncode,
                         'stdout': output.stdout, 'stderr': output.stderr})
        assert output.returncode == 0, (argv, output.stderr)

    def launch():
        log = (out / f'server-{len(servers)}.stderr').open('w')
        process = subprocess.Popen([str(binary), 'serve', str(db), '127.0.0.1:0'],
                                   env=env, stdout=subprocess.PIPE, stderr=log, text=True)
        servers.append((process, log))
        with selectors.DefaultSelector() as selector:
            selector.register(process.stdout, selectors.EVENT_READ)
            assert selector.select(15), 'native HTTP server did not announce listening address'
            address = process.stdout.readline().strip()
        assert re.fullmatch(r'127\.0\.0\.1:[0-9]+', address), address
        return 'http://' + address

    def http(base, method, route, data=None, *, as_token=token, trace=TRACE):
        headers = {'Authorization': 'Bearer ' + as_token, 'traceparent': trace, 'Content-Type': 'application/json'}
        request = urllib.request.Request(base + route, data=json.dumps(data).encode() if data is not None else None,
                                         headers=headers, method=method)
        try:
            response = urllib.request.urlopen(request, timeout=12)
        except urllib.error.HTTPError as error:
            response = error
        with response:
            receipt = {'path': route, 'status': response.status, 'body': json.loads(response.read()),
                       'traceparent': response.headers.get('traceparent')}
        receipts.append(receipt)
        return receipt

    def post(base, path, data, expected=200, *, as_token=token):
        result = http(base, 'POST', path, data, as_token=as_token)
        assert result['status'] == expected, result
        return result['body']

    def worker_once(name, *, as_token=token):
        execution = subprocess.run([str(binary), 'work', str(db), name, '--once'],
                                   env=dict(env, RAL_AUTH_TOKEN=as_token),
                                   capture_output=True, text=True, timeout=20)
        assert execution.returncode == 0, (name, execution.stderr)
        result = json.loads(execution.stdout)
        receipts.append({'worker': name, 'result': result})
        return result

    def audit():
        with sqlite3.connect(db) as connection:
            return connection.execute('SELECT table_name,operation,subject,old_state,new_state FROM ral_internal_audit ORDER BY seq').fetchall()

    try:
        command(args.compiler.resolve(strict=True), 'build', prepared, '-o', binary)
        command(binary, 'init', db)
        base = launch()
        assert http(base, 'GET', '/_ready')['status'] == 200
        before = len(readiness_probes)
        assert http(base, 'GET', '/_ready', as_token='x' * 64)['status'] == 401
        assert len(readiness_probes) == before, 'unauthorized caller triggered dependency probe'
        readiness_down.set()
        failed_ready = http(base, 'GET', '/_ready')
        assert failed_ready['status'] == 503 and failed_ready['body']['error']['code'] == 'not_ready'
        readiness_down.clear()
        assert http(base, 'GET', '/_ready')['status'] == 200
        object_root = Path(str(db) + '.ral-objects')
        parked = out / 'parked-object-root'
        object_root.rename(parked)
        object_root.symlink_to(parked, target_is_directory=True)
        assert http(base, 'GET', '/_ready')['status'] == 503, 'symlinked object root must not pass readiness'
        object_root.unlink()
        parked.rename(object_root)
        assert http(base, 'GET', '/_ready')['status'] == 200
        row = post(base, '/Orders/1', {'stock': 100, 'reserved': 0, 'completed': 0, 'owner_id': 7}, 201)
        assert row['stock'] == 100
        assert http(base, 'GET', '/Orders/1', as_token=other)['status'] == 403
        leaking = http(base, 'POST', '/Orders/1/reserve', {token: token})
        assert leaking['status'] == 400 and token not in json.dumps(leaking)
        now_ms = int(time.time() * 1000)
        enqueue = {'id': 1, 'key': 'order-1', 'target_id': 1, 'payload': 3, 'version': 1, 'due_at_ms': now_ms}
        assert post(base, '/_work/Incoming/enqueue', enqueue)['duplicate'] is False
        assert post(base, '/_work/Incoming/enqueue', enqueue)['duplicate'] is True
        assert http(base, 'POST', '/_work/Incoming/status', {'id': 1}, as_token=other)['status'] == 403
        lease = post(base, '/_work/Incoming/claim', {'lease_ms': 30000})
        assert lease['payload'] == 3
        # Crash after claim; durable lease and unprocessed payload survive restart.
        servers[-1][0].send_signal(signal.SIGKILL)
        servers[-1][0].wait(timeout=10)
        base = launch()
        assert post(base, '/_work/Incoming/status', {'id': 1})['state'] == 'leased'
        assert post(base, '/_work/Incoming/nack', {'id': 1, 'token': lease['token'], 'history': lease['history'], 'delay_ms': 0})['state'] == 'ready'
        lease = post(base, '/_work/Incoming/claim', {'lease_ms': 30000})
        ack = post(base, '/_work/Incoming/ack', {'id': 1, 'token': lease['token'], 'history': lease['history']})
        assert ack['state'] == 'acked' and ack['output']['stock'] == 97
        assert len(audit()) == 2, audit()  # create + queue-effect reserve, not enqueue/claim.
        assert http(base, 'POST', '/_work/Incoming/ack', {'id': 1, 'token': lease['token'], 'history': lease['history']})['status'] != 200
        assert len(audit()) == 2
        # External effect occurs only after local commit. A 503 by itself does
        # not license retry of a non-idempotent POST: query dependency state first.
        failed = http(base, 'POST', '/@client/Billing', {'count': 3})
        assert failed['status'] == 502 and failed['body']['error']['code'] == 'remote_status', failed
        lookup = http(base, 'GET', '/@client/Lookup')
        assert lookup['status'] == 200 and lookup['body']['count'] == 0
        assert len(lookups) == 2 and lookups[0] == lookups[1]
        assert lookups[0].split('-')[1] == TRACE.split('-')[1]
        confirmed = post(base, '/@client/Billing', {'count': 3})
        assert confirmed['count'] == 3 and len(deliveries) == 2 and committed == [3]
        assert http(base, 'GET', '/@client/Lookup')['body']['count'] == 3
        # Manual post-confirmation retry has a new child span but the same trace.
        assert all(delivery['traceparent'] and delivery['traceparent'].split('-')[1] == TRACE.split('-')[1] for delivery in deliveries)
        assert len({d['traceparent'].split('-')[2] for d in deliveries}) == 2
        assert post(base, '/_storage/Assets/begin', {'id': 'order-1'})['version'] == 1
        assert post(base, '/_storage/Assets/part', {'id': 'order-1', 'offset': 0, 'hex': '6f72646572'})['received'] == 5
        assert post(base, '/_storage/Assets/finish', {'id': 'order-1'}, 202)['state'] == 'publishing'
        assert http(base, 'GET', '/_ready')['status'] == 503, 'pending publication is not ready'
        # Crash after durable intent: restart must preserve and recover the exact object.
        servers[-1][0].send_signal(signal.SIGKILL)
        servers[-1][0].wait(timeout=10)
        base = launch()
        assert post(base, '/_storage/Assets/read', {'id': 'order-1'})['hex'] == '6f72646572'
        assert http(base, 'GET', '/_ready')['status'] == 200, 'object recovery restored readiness'
        assert http(base, 'POST', '/_storage/Assets/read', {'id': 'order-1'}, as_token=other)['status'] == 404
        post(base, '/_work/Fulfillment/schedule', {'id': 10, 'target_id': 1, 'checkpoint': 3, 'due_at_ms': now_ms})
        job = post(base, '/_work/Fulfillment/claim', {'lease_ms': 30000})
        assert job['id'] == 10
        assert post(base, '/_work/Fulfillment/cancel', {'id': 10})['state'] == 'cancel_requested'
        assert http(base, 'POST', '/_work/Fulfillment/finish', {'id': 10, 'token': job['token'], 'history': job['history']})['status'] == 409
        assert post(base, '/_work/Fulfillment/stop', {'id': 10, 'token': job['token'], 'history': job['history']})['state'] == 'cancelled'
        assert len(audit()) == 2
        post(base, '/_work/Fulfillment/schedule', {'id': 11, 'target_id': 1, 'checkpoint': 3, 'due_at_ms': now_ms})
        job = post(base, '/_work/Fulfillment/claim', {'lease_ms': 30000})
        assert job['id'] == 11
        assert post(base, '/_work/Fulfillment/finish', {'id': 11, 'token': job['token'], 'history': job['history']})['state'] == 'done'
        assert post(base, '/_work/Fulfillment/status', {'id': 11})['state'] == 'done'
        assert http(base, 'GET', '/Orders/1')['body']['completed'] == 3
        assert [row[1] for row in audit()] == ['create', 'reserve', 'complete']
        with sqlite3.connect(db) as connection:
            identities = connection.execute(
                'SELECT DISTINCT subject,tenant,epoch FROM ral_internal_audit').fetchall()
        assert identities == [(7, 0, 0)], 'audit must bind subject and tenant/authority epoch'
        # Independently authenticated producers cannot steal a claim, block
        # one another's key, or disclose each other's persisted work receipt.
        post(base, '/Orders/2', {'stock': 100, 'reserved': 0, 'completed': 0, 'owner_id': 8}, 201, as_token=other)
        now_ms = int(time.time() * 1000)
        post(base, '/_work/Incoming/enqueue', dict(enqueue, id=21, key='shared-key', payload=1, due_at_ms=now_ms))
        post(base, '/_work/Incoming/enqueue', dict(enqueue, id=20, key='shared-key', payload=1, due_at_ms=now_ms))
        post(base, '/_work/Incoming/enqueue',
             dict(enqueue, id=40, key='shared-key', target_id=2, payload=1, due_at_ms=now_ms), as_token=other)
        first = post(base, '/_work/Incoming/claim', {'lease_ms': 500})
        assert first['id'] == 21
        renewed = post(base, '/_work/Incoming/renew', {'id': 21, 'token': first['token'],
                        'history': first['history'], 'delay_ms': 1})
        assert renewed['lease_until_ms'] >= first['lease_until_ms']
        assert post(base, '/_work/Incoming/claim', {'lease_ms': 100}) is None
        assert http(base, 'POST', '/_work/Incoming/status', {'id': 21}, as_token=other)['status'] == 403
        assert post(base, '/_work/Incoming/claim', {'lease_ms': 100}, as_token=other_tenant) is None
        assert http(base, 'POST', '/_work/Incoming/status', {'id': 21},
                    as_token=other_tenant)['status'] == 403
        other_claim = post(base, '/_work/Incoming/claim', {'lease_ms': 30000}, as_token=other)
        assert other_claim['id'] == 40
        post(base, '/_work/Incoming/ack', {'id': 40, 'token': other_claim['token'],
                                           'history': other_claim['history']}, as_token=other)
        time.sleep(0.65)
        recovered = post(base, '/_work/Incoming/claim', {'lease_ms': 30000})
        assert recovered['id'] == 21 and recovered['token'] > first['token']
        late = http(base, 'POST', '/_work/Incoming/ack',
                    {'id': 21, 'token': first['token'], 'history': first['history']})
        assert late['status'] == 409 and late['body']['error']['code'] == 'stale_claim'
        post(base, '/_work/Incoming/ack', {'id': 21, 'token': recovered['token'], 'history': recovered['history']})
        second = post(base, '/_work/Incoming/claim', {'lease_ms': 30000})
        assert second['id'] == 20  # insertion order, although 20 < 21
        post(base, '/_work/Incoming/ack', {'id': 20, 'token': second['token'], 'history': second['history']})
        servers[-1][0].send_signal(signal.SIGKILL)  # after effect+inbox+audit+receipt commit
        servers[-1][0].wait(timeout=10)
        base = launch()
        with sqlite3.connect(db) as connection:
            assert connection.execute("SELECT stock,reserved,completed FROM Orders WHERE id=1").fetchone() == (95, 2, 3)
            assert connection.execute("SELECT count(*) FROM ral_internal_inbox WHERE event_id IN ('q/Incoming/21','q/Incoming/20','q/Incoming/40')").fetchone() == (3,)
            assert len(audit()) == 7  # initial three + other create and three queue effects
        assert post(base, '/_work/Incoming/status', {'id': 20})['state'] == 'acked'
        assert http(base, 'POST', '/_work/Incoming/ack',
                    {'id': 20, 'token': second['token'], 'history': second['history']})['status'] == 409
        # Due time is an absolute wall timestamp; 120ms worker lease is an
        # elapsed duration persisted as wall expiry. Progress requires the
        # wall clock to move forward and a fresh authorized worker to run.
        due_later = int(time.time() * 1000) + 400
        post(base, '/_work/Fulfillment/schedule', {'id': 30, 'target_id': 1,
                                                   'checkpoint': 1, 'due_at_ms': due_later})
        assert post(base, '/_work/Fulfillment/claim', {'lease_ms': 500}) is None
        time.sleep(0.45)
        checkpoint_owner = post(base, '/_work/Fulfillment/claim', {'lease_ms': 500})
        assert checkpoint_owner['id'] == 30
        post(base, '/_work/Fulfillment/checkpoint',
             {'id': 30, 'token': checkpoint_owner['token'],
              'history': checkpoint_owner['history'], 'checkpoint': 2})
        servers[-1][0].send_signal(signal.SIGKILL)  # checkpoint committed, finish not called
        servers[-1][0].wait(timeout=10)
        base = launch()
        time.sleep(0.65)
        checkpoint_successor = post(base, '/_work/Fulfillment/claim', {'lease_ms': 30000})
        assert checkpoint_successor['id'] == 30 and checkpoint_successor['checkpoint'] == 2
        late = http(base, 'POST', '/_work/Fulfillment/finish',
                    {'id': 30, 'token': checkpoint_owner['token'],
                     'history': checkpoint_owner['history']})
        assert late['status'] == 409 and late['body']['error']['code'] == 'stale_claim'
        assert len(audit()) == 7
        post(base, '/_work/Fulfillment/finish', {'id': 30, 'token': checkpoint_successor['token'],
                                                 'history': checkpoint_successor['history']})
        post(base, '/_work/Fulfillment/request_compensation', {'id': 30})
        assert http(base, 'POST', '/_work/Fulfillment/request_compensation', {'id': 30})['status'] == 409
        compensation = post(base, '/_work/Fulfillment/claim', {'lease_ms': 30000})
        assert compensation['id'] == 30 and compensation['state'] == 'compensating_lease'
        post(base, '/_work/Fulfillment/compensate', {'id': 30, 'token': compensation['token'],
                                                     'history': compensation['history']})
        assert http(base, 'POST', '/_work/Fulfillment/compensate',
                    {'id': 30, 'token': compensation['token'],
                     'history': compensation['history']})['status'] == 409
        post(base, '/_work/Fulfillment/schedule', {'id': 31, 'target_id': 1,
                                                   'checkpoint': 1, 'due_at_ms': now_ms})
        cancelled = post(base, '/_work/Fulfillment/claim', {'lease_ms': 30000})
        assert cancelled['id'] == 31
        post(base, '/_work/Fulfillment/cancel', {'id': 31})
        assert http(base, 'POST', '/_work/Fulfillment/finish',
                    {'id': 31, 'token': cancelled['token'], 'history': cancelled['history']})['status'] == 409
        post(base, '/_work/Fulfillment/stop', {'id': 31, 'token': cancelled['token'],
                                               'history': cancelled['history']})
        assert post(base, '/_work/Fulfillment/status', {'id': 31})['state'] == 'cancelled'
        with sqlite3.connect(db) as connection:
            assert connection.execute("SELECT stock,reserved,completed FROM Orders WHERE id=1").fetchone() == (97, 0, 3)
            assert connection.execute("SELECT count(*) FROM ral_internal_inbox WHERE event_id IN ('j/Fulfillment/30/0','c/Fulfillment/30/0','j/Fulfillment/31/0')").fetchone() == (2,)
            assert len(audit()) == 9
        # The generated application also runs its own bounded declared-effect
        # worker. This is not a Python mock delivery or a separate SQL effect
        # implementation: it claims then invokes the same finalization path.
        post(base, '/_work/Incoming/enqueue',
             dict(enqueue, id=50, key='generated-worker', payload=1,
                  due_at_ms=int(time.time() * 1000)))
        assert worker_once('Incoming', as_token=other)['state'] == 'idle'
        assert worker_once('Incoming')['state'] == 'acked'
        assert worker_once('Incoming')['state'] == 'idle'
        post(base, '/_work/Fulfillment/schedule',
             {'id': 51, 'target_id': 1, 'checkpoint': 1, 'due_at_ms': now_ms})
        assert worker_once('Fulfillment')['state'] == 'done'
        post(base, '/_work/Fulfillment/request_compensation', {'id': 51})
        assert worker_once('Fulfillment')['state'] == 'compensated'
        assert worker_once('Fulfillment')['state'] == 'idle'
        with sqlite3.connect(db) as connection:
            assert connection.execute("SELECT stock,reserved,completed FROM Orders WHERE id=1").fetchone() == (97, 0, 3)
            assert connection.execute("SELECT count(*) FROM ral_internal_inbox WHERE event_id IN ('q/Incoming/50','j/Fulfillment/51/0','c/Fulfillment/51/0')").fetchone() == (3,)
            assert len(audit()) == 12
        assert http(base, 'GET', '/_metrics')['status'] == 403  # no cross-tenant aggregate disclosure.
        assert all(all(secret not in json.dumps(item) for secret in (token, other, other_tenant)) for item in receipts)
        collector_deadline = time.monotonic() + 5
        while True:
            try:
                events = [json.loads(line) for line in collector.read_text().splitlines()]
            except json.JSONDecodeError:
                events = []
            if any(event['type'] == 'span' and event['trace_id'] == TRACE.split('-')[1] for event in events):
                break
            assert time.monotonic() < collector_deadline, 'optional collector did not flush accepted spans'
            time.sleep(.02)
        assert all('fields' not in event and 'tenant' not in event and 'subject' not in event
                   for event in events if event['type'] == 'event'), 'row/tenant material reached optional collector'
        assert all(all(secret not in json.dumps(event) for secret in (token, other, other_tenant)) for event in events)
        assert all(all(secret not in path.read_text() for secret in (token, other, other_tenant))
                   for path in out.glob('server-*.stderr'))
        (out / 'result.json').write_text(json.dumps({'passed': True, 'scope': 'finite native order composition; no refinement/administrative immutability proof', 'receipts': receipts}, indent=2))
    finally:
        for process, log in servers:
            if process.poll() is None:
                process.kill()
            process.wait(timeout=10)
            log.close()
        dependency.shutdown()
        dependency.server_close()
        thread.join(timeout=10)
        auth.unlink(missing_ok=True)
        secret.unlink(missing_ok=True)


if __name__ == '__main__':
    main()
