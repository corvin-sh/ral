"""Exercise ralc and native HTTP/SQLite applications; preserve all run receipts.
Usage: python3 tests/smoke/language_smoke.py [--compiler target/debug/ralc] [--out verification/RUN]
"""
import argparse
import concurrent.futures
import json
from pathlib import Path
import re
import selectors
import socket
import sqlite3
import subprocess
import time
import urllib.error
import urllib.request

ROOT = Path(__file__).resolve().parents[2]

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--compiler', default=str(ROOT / 'target/debug/ralc'))
    parser.add_argument('--out', default=str(ROOT / 'verification' / str(time.time_ns())))
    options = parser.parse_args()
    compiler = Path(options.compiler).resolve()
    out = Path(options.out).resolve()
    out.mkdir(parents=True, exist_ok=False)
    records = []
    servers = []
    logs = []

    def command(label, args, success=True):
        result = subprocess.run([str(a) for a in args], capture_output=True, text=True, timeout=300)
        (out / (label + '.stdout')).write_text(result.stdout)
        (out / (label + '.stderr')).write_text(result.stderr)
        assert (result.returncode == 0) == success, (label, result.returncode, result.stdout, result.stderr)
        records.append({'command': label, 'argv': [str(a) for a in args], 'exit': result.returncode})
        return result

    def start(binary, db):
        log = (out / f'server-{len(logs)}.stderr').open('w')
        logs.append(log)
        process = subprocess.Popen([str(binary), 'serve', str(db), '127.0.0.1:0'], stdout=subprocess.PIPE, stderr=log, text=True)
        servers.append(process)
        selector = selectors.DefaultSelector()
        selector.register(process.stdout, selectors.EVENT_READ)
        try:
            assert selector.select(15), 'server did not announce listening address'
            line = process.stdout.readline()
        finally:
            selector.close()
        found = re.search(r'127\.0\.0\.1:[0-9]+', line)
        assert found, ('server startup failed', line)
        return 'http://' + found.group(), process

    def http(base, method, path, body=None):
        if body is not None and not isinstance(body, bytes):
            body = json.dumps(body).encode()
        request = urllib.request.Request(base + path, data=body, method=method, headers={'Content-Type': 'application/json'})
        try:
            response = urllib.request.urlopen(request, timeout=15)
        except urllib.error.HTTPError as error:
            response = error
        with response:
            return response.status, json.loads(response.read())

    try:
        binary = out / 'inventory'
        command('build-inventory', [compiler, 'build', ROOT / 'examples/inventory.ral', '-o', binary])
        command('native-file', ['file', binary])
        db = out / 'inventory.sqlite'
        command('init-inventory', [binary, 'init', db])
        base, first_server = start(binary, db)
        other, _ = start(binary, db)
        row = {'stock': 1, 'reserved': 0, 'total': 1, 'status': 'Open', 'enabled': True}
        assert http(base, 'POST', '/Inventory/1', row)[0] == 201
        assert http(base, 'POST', '/Inventory/1', row)[0] == 409
        assert http(base, 'GET', '/Inventory/1') == (200, {'id': 1, **row})
        assert http(base, 'GET', '/Inventory/999')[0] == 404
        assert http(base, 'POST', '/Inventory/1/no_such_transition', {})[0] == 404
        bad_rows = [
            {}, {**row, 'extra': 0}, {**row, 'stock': -1}, {**row, 'stock': 1.0},
            {**row, 'stock': True}, {**row, 'stock': 2**63}, {**row, 'stock': None},
            {**row, 'enabled': 1}, {**row, 'status': 'open'},
            b'{"stock":1,"st\\u006fck":1,"reserved":0,"total":1,"status":"Open","enabled":true}',
        ]
        for bad in bad_rows:
            assert http(base, 'POST', '/Inventory/2', bad)[0] == 400, bad
        assert http(base, 'GET', '/Inventory/2')[0] == 404
        assert http(base, 'POST', '/Inventory/2', {**row, 'total': 0})[0] == 500
        assert http(base, 'POST', '/Inventory/2', b' ' * 65537)[0] == 413
        assert http(base, 'POST', '/Inventory/1/reserve', {'q': 0})[0] == 409
        assert http(base, 'GET', '/Inventory/1') == (200, {'id': 1, **row})
        def compete(i):
            return http(base if i % 2 else other, 'POST', '/Inventory/1/reserve', {'q': 1})
        with concurrent.futures.ThreadPoolExecutor(max_workers=16) as pool:
            results = list(pool.map(compete, range(24)))
        statuses = [r[0] for r in results]
        assert statuses.count(200) == 1 and statuses.count(409) == 23, statuses
        expected = {'id': 1, **row, 'stock': 0, 'reserved': 1}
        assert http(base, 'GET', '/Inventory/1') == (200, expected)
        with sqlite3.connect(db) as connection:
            assert connection.execute('SELECT stock,reserved,total FROM Inventory WHERE id=1').fetchone() == (0, 1, 1)
        assert http(base, 'POST', '/Inventory/1/reserve', {'q': 1})[0] == 409
        assert http(base, 'POST', '/Inventory/1/close', {})[0] == 200
        assert http(base, 'POST', '/Inventory/1/reserve', {'q': 1})[0] == 409
        expected['status'] = 'Closed'
        assert http(base, 'GET', '/Inventory/1') == (200, expected)
        with sqlite3.connect(db) as connection:
            connection.execute('CREATE TRIGGER rogue AFTER UPDATE ON Inventory BEGIN UPDATE Inventory SET total=0 WHERE id=NEW.id; END')
        assert http(base, 'POST', '/Inventory/1/close', {})[0] == 500
        with sqlite3.connect(db) as connection:
            assert connection.execute('SELECT total FROM Inventory WHERE id=1').fetchone() == (1,)
            connection.execute('DROP TRIGGER rogue')
            connection.execute('UPDATE Inventory SET total=0 WHERE id=1')
        assert http(base, 'POST', '/Inventory/1/close', {})[0] == 500
        with sqlite3.connect(db) as connection:
            assert connection.execute('SELECT total FROM Inventory WHERE id=1').fetchone() == (0,)
            connection.execute('UPDATE Inventory SET total=1 WHERE id=1')
            connection.execute('CREATE TABLE unmanaged(x INTEGER)')
        assert http(base, 'GET', '/Inventory/1')[0] == 500
        with sqlite3.connect(db) as connection:
            connection.execute('DROP TABLE unmanaged')
        # A truncated body must not become a successful prefix parse.
        assert http(base, 'POST', '/Inventory/3', row)[0] == 201
        host, port = base.removeprefix('http://').split(':')
        with socket.create_connection((host, int(port)), timeout=10) as stream:
            stream.sendall(b'POST /Inventory/3/reserve HTTP/1.1\r\nHost: localhost\r\nContent-Length: 8\r\nContent-Type: application/json\r\nConnection: close\r\n\r\n{"q":1}')
            stream.shutdown(socket.SHUT_WR)
            try:
                stream.recv(4096)
            except ConnectionResetError:
                pass
        assert http(base, 'GET', '/Inventory/3') == (200, {'id': 3, **row})
        first_server.terminate()
        first_server.wait(timeout=10)
        restarted, _ = start(binary, db)
        assert http(restarted, 'GET', '/Inventory/1') == (200, expected)
        records.append({'scenario': 'native-inventory', 'competing_requests': 24, 'committed': 1, 'guard_rejections': 23,
                        'checks': ['exact JSON types/keys', 'create conflict', 'missing row', 'guard rollback', 'oversize/truncated body',
                                   'two-process concurrency', 'durable SQLite state', 'enum match and Bool function', 'schema trigger rejection',
                                   'invalid stored row rejection', 'unmanaged schema rejection', 'restart persistence']})

        negatives = {
            'oversell': (ROOT / 'examples/rejected/contracts/oversell.ral').read_text(),
            'overflow': 'type N = Int[0, 9223372036854775807]; fn bad(x:N)->N { (x + 1) - 1 }',
            'nominal': 'type A=Int[0,10]; type B=Int[0,10]; fn bad(x:A,y:B)->A { x+y }',
            'recursion': 'type A=Int[0,10]; fn bad(x:A)->A { bad(x) }',
            'effect': 'type A=Int[0,10]; fn bad(x:A)->A { sql(x) }',
            'nonexhaustive': 'enum E { A,B } fn bad(x:E)->Bool { match x { E.A=>true } }',
            'duplicate-arm': 'enum E { A,B } fn bad(x:E)->Bool { match x { E.A=>true,E.A=>false,E.B=>false } }',
            'unsafe-invariant': 'type N=Int[0,9223372036854775807]; table T { x:N; invariant unsafe: row.x+1>row.x; }',
            'impossible-domain': 'type N=Int[0,10]; table T { x:N; invariant impossible: row.x<0; }',
            'impossible-guard': 'type N=Int[0,10]; table T { x:N; transition bad(q:N) { require impossible:q<0; set x=q; } }',
            'unsafe-earlier-guard': 'type N=Int[0,9223372036854775807]; table T { x:N; transition bad(q:N) { require unsafe:row.x+1>row.x; require late:row.x<9223372036854775807; set x=q; } }',
            'sql-case-collision': 'type N=Int[0,10]; table T { x:N; X:N; }',
            'minimum-negation': 'type N=Int[-9223372036854775808,9223372036854775807]; fn bad(x:N)->N { -x }',
            'nonlinear': 'type N=Int[0,10]; fn bad(x:N,y:N)->N { x*y }',
        }
        for name, source in negatives.items():
            path = out / (name + '.ral')
            path.write_text(source)
            command('reject-' + name, [compiler, 'check', path], success=False)

        scalar_source = '''type Signed=Int[-9223372036854775808,9223372036854775807];
fn minimum()->Signed { -9223372036854775808 }
fn can_increment(x:Signed)->Bool { x<9223372036854775807 && x+1>x }
table Scalar { value:Signed; enabled:Bool;
 transition reset() { set value=minimum(); set enabled=!row.enabled; }
 transition increment() { require safe:can_increment(row.value); set value=row.value+1; }
}
type Small=Int[0,10];
fn safe(x:Small)->Small { if x>10 { 9223372036854775807+1 } else { x } }
fn safe_neg(x:Small)->Small { if x<0 { -(-9223372036854775808) } else { safe(x) } }
table Bounded { value:Small; transition preserve() { set value=safe_neg(row.value); } }
'''
        source = out / 'scalar.ral'
        source.write_text(scalar_source)
        scalar = out / 'scalar'
        command('build-scalar', [compiler, 'build', source, '-o', scalar])
        scalar_db = out / 'scalar.sqlite'
        command('init-scalar', [scalar, 'init', scalar_db])
        scalar_base, _ = start(scalar, scalar_db)
        assert http(scalar_base, 'POST', '/Scalar/1', {'value': 2**63-1, 'enabled': True})[0] == 201
        assert http(scalar_base, 'POST', '/Scalar/1/increment', {})[0] == 409
        assert http(scalar_base, 'POST', '/Scalar/1/reset', {}) == (200, {'id': 1, 'value': -(2**63), 'enabled': False})
        assert http(scalar_base, 'POST', '/Scalar/1/increment', {}) == (200, {'id': 1, 'value': -(2**63)+1, 'enabled': False})
        for value in range(11):
            assert http(scalar_base, 'POST', f'/Bounded/{value}', {'value': value})[0] == 201
            assert http(scalar_base, 'POST', f'/Bounded/{value}/preserve', {}) == (200, {'id': value, 'value': value})
        records.append({'scenario': 'native-scalar', 'checks': ['full signed i64 boundaries', 'branch-sensitive short circuit', 'pure call refinement', 'Bool negation', 'refinement-unreachable constant overflow']})
        report = {'status': 'passed', 'records': records, 'negative_programs': len(negatives)}
        (out / 'result.json').write_text(json.dumps(report, indent=2) + '\n')
        print(json.dumps({'status': 'passed', 'receipts': str(out), 'negative_programs': len(negatives), 'competing_commits': 1}))
    finally:
        for process in servers:
            if process.poll() is None:
                process.terminate()
                process.wait(timeout=10)
            if process.stdout:
                process.stdout.close()
        for log in logs:
            log.close()

if __name__ == '__main__':
    main()
