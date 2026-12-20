"""Exercise real generated Option/Result applications and preserve rejection evidence.

Usage: python3 tests/smoke/outcomes_smoke.py --compiler target/debug/ralc --out verification/outcomes-RUN
The output directory must not exist; no claims about refinement of the compiler follow
from this finite native HTTP/SQLite smoke or its static-negative fixtures.
"""

import argparse
import hashlib
import json
from pathlib import Path
import re
import selectors
import sqlite3
import subprocess
import time
import traceback
import urllib.error
import urllib.request

ROOT = Path(__file__).resolve().parents[2]

PROBE = """type Units = Int[0, 10];
enum Failure { Denied, Missing }
type MaybeUnits = Option[Units];
type CheckedUnits = Result[Units, Failure];
type MaybeBool = Option[Bool];
type CheckedBool = Result[Bool, Failure];

fn forward(v: MaybeUnits) -> MaybeUnits { v }
fn forward_result(v: CheckedUnits) -> CheckedUnits { v }
fn result_value(x: Units, on: Bool) -> CheckedUnits {
  if on { CheckedUnits.Ok(x) } else { CheckedUnits.Err(Failure.Denied) }
}
fn result_to_option(v: CheckedUnits) -> MaybeUnits {
  match forward_result(v) {
    CheckedUnits.Ok(x) => MaybeUnits.Some(x),
    CheckedUnits.Err(reason) => MaybeUnits.None
  }
}
fn safe(x: Units, on: Bool) -> Units {
  match forward(result_to_option(result_value(x, on))) {
    MaybeUnits.None => 0,
    MaybeUnits.Some(value) => if value < 10 { value + 1 } else { value }
  }
}
fn shadow(x: Units, on: Bool) -> Units {
  match if on { MaybeUnits.Some(0) } else { MaybeUnits.None } {
    MaybeUnits.None => x,
    MaybeUnits.Some(x) => x
  }
}
fn nested(x: Units, on: Bool) -> Units {
  match result_value(x, on) {
    CheckedUnits.Ok(x) => match MaybeUnits.Some(x) {
      MaybeUnits.None => 0,
      MaybeUnits.Some(x) => x
    },
    CheckedUnits.Err(reason) => 0
  }
}
fn maybe_bool(on: Bool, x: Units) -> MaybeBool {
  if x == 0 { MaybeBool.None } else { MaybeBool.Some(on) }
}
fn read_bool(v: MaybeBool) -> Bool {
  match v { MaybeBool.None => false, MaybeBool.Some(on) => on }
}
fn checked_bool(x: Units, on: Bool) -> CheckedBool {
  if on { CheckedBool.Ok(x > 0) } else { CheckedBool.Err(Failure.Missing) }
}
fn read_checked_bool(v: CheckedBool) -> Bool {
  match v {
    CheckedBool.Ok(on) => on,
    CheckedBool.Err(reason) => match reason {
      Failure.Denied => false, Failure.Missing => false
    }
  }
}
table Probe {
  input: Units;
  on: Bool;
  output: Units;
  shadowed: Units;
  nested_output: Units;
  option_flag: Bool;
  result_flag: Bool;
  transition compute() {
    set output = safe(row.input, row.on);
    set shadowed = shadow(row.input, row.on);
    set nested_output = nested(row.input, row.on);
    set option_flag = read_bool(maybe_bool(row.on, row.input));
    set result_flag = read_checked_bool(checked_bool(row.input, row.on));
  }
}
"""

PREFIX = """type Units = Int[0, 10];
type Other = Int[0, 10];
enum Failure { Missing, Denied }
type Maybe = Option[Units];
type Different = Option[Units];
type Verdict = Result[Units, Failure];
"""

# Invalid source programs must be rejected by the CLI, not crash the compiler.
# Diagnostics are retained as evidence, not pinned to incidental wording.
NEGATIVES = {
    'missing-branch': PREFIX + 'fn bad(x:Maybe)->Units { match x { Maybe.None=>0 } }',
    'duplicate-branch': PREFIX + 'fn bad(x:Maybe)->Units { match x { Maybe.None=>0,Maybe.None=>1,Maybe.Some(y)=>y } }',
    'wrong-branch': PREFIX + 'fn bad(x:Maybe)->Units { match x { Different.None=>0,Maybe.Some(y)=>y } }',
    'missing-result-branch': PREFIX + 'fn bad(x:Verdict)->Units { match x { Verdict.Ok(y)=>y } }',
    'duplicate-result-branch': PREFIX + 'fn bad(x:Verdict)->Units { match x { Verdict.Ok(y)=>y,Verdict.Err(e)=>0,Verdict.Err(e)=>0 } }',
    'wrong-result-branch': PREFIX + 'fn bad(x:Verdict)->Units { match x { Maybe.None=>0,Verdict.Ok(y)=>y } }',
    'missing-payload-binding': PREFIX + 'fn bad(x:Maybe)->Units { match x { Maybe.None=>0,Maybe.Some=>1 } }',
    'unexpected-payload-binding': PREFIX + 'fn bad(x:Maybe)->Units { match x { Maybe.None(y)=>0,Maybe.Some(y)=>y } }',
    'forbidden-row-binding': PREFIX + 'fn bad(x:Maybe)->Units { match x { Maybe.None=>0,Maybe.Some(row)=>row } }',
    'forbidden-wildcard-binding': PREFIX + 'fn bad(x:Maybe)->Units { match x { Maybe.None=>0,Maybe.Some(_)=>0 } }',
    'missing-constructor-argument': PREFIX + 'fn bad()->Maybe { Maybe.Some }',
    'extra-constructor-argument': PREFIX + 'fn bad()->Maybe { Maybe.Some(1,2) }',
    'none-with-argument': PREFIX + 'fn bad()->Maybe { Maybe.None(1) }',
    'enum-with-argument': PREFIX + 'fn bad()->Verdict { Verdict.Err(Failure.Missing(1)) }',
    'missing-ok-argument': PREFIX + 'fn bad()->Verdict { Verdict.Ok }',
    'missing-err-argument': PREFIX + 'fn bad()->Verdict { Verdict.Err }',
    'extra-ok-argument': PREFIX + 'fn bad()->Verdict { Verdict.Ok(1,2) }',
    'extra-err-argument': PREFIX + 'fn bad()->Verdict { Verdict.Err(Failure.Missing,Failure.Denied) }',
    'wrong-err-enum': PREFIX + 'enum DifferentFailure { Missing } fn bad()->Verdict { Verdict.Err(DifferentFailure.Missing) }',
    'nominal-payload': PREFIX + 'fn bad(x:Other)->Maybe { Maybe.Some(x) }',
    'nominal-sum': PREFIX + 'fn bad(x:Different)->Maybe { x }',
    'payload-range': PREFIX + 'fn bad()->Maybe { Maybe.Some(11) }',
    'ignored-payload-range': PREFIX + 'fn bad()->Units { match Maybe.Some(11) { Maybe.None=>0,Maybe.Some(x)=>0 } }',
    'payload-overflow': 'type Big=Int[0,9223372036854775807]; type MaybeBig=Option[Big]; fn bad(x:Big)->MaybeBig { MaybeBig.Some(x+1) }',
    'unknown-payload': PREFIX + 'type Invalid=Option[Unknown];',
    'unknown-result-payload': PREFIX + 'type Invalid=Result[Units, Unknown];',
    'recursive-sum': PREFIX + 'type Loop=Option[Loop];',
    'sum-equality': PREFIX + 'fn bad(x:Maybe)->Bool { x==Maybe.None }',
    'sum-arithmetic': PREFIX + 'fn bad(x:Maybe)->Maybe { x+x }',
    'implicit-unwrap': PREFIX + 'fn bad(x:Maybe)->Units { x }',
    'escaping-binder': PREFIX + 'fn bad(x:Maybe)->Units { if true { match x { Maybe.None=>0,Maybe.Some(y)=>y } } else { y } }',
    'constructor-recursion': PREFIX + 'fn bad(x:Maybe)->Maybe { Maybe.Some(match bad(x) { Maybe.None=>0,Maybe.Some(y)=>y }) }',
    'reserved-option': PREFIX + 'fn Option()->Units { 0 }',
    'reserved-result': PREFIX + 'fn Result()->Units { 0 }',
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--compiler', type=Path, default=ROOT / 'target/debug/ralc')
    parser.add_argument('--out', type=Path, default=ROOT / 'verification' / f'outcomes-{time.time_ns()}')
    options = parser.parse_args()
    out = options.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    compiler = options.compiler.resolve(strict=True)
    records, servers, logs = [], [], []
    result = {'passed': False, 'scope': 'Generated native HTTP/SQLite and finite static rejection scenarios; not a compiler-refinement proof.', 'records': records}
    paths = {'script': Path(__file__), 'compiler': compiler, 'example': ROOT / 'examples/outcomes.ral'}

    def command(label, argv, *, accepted=True):
        arguments = [str(item) for item in argv]
        try:
            completed = subprocess.run(arguments, capture_output=True, text=True, timeout=300)
        except subprocess.TimeoutExpired as error:
            (out / f'{label}.stdout').write_bytes(error.stdout or b'')
            (out / f'{label}.stderr').write_bytes(error.stderr or b'')
            records.append({'command': label, 'argv': arguments, 'timeout_seconds': 300})
            raise
        (out / f'{label}.stdout').write_text(completed.stdout)
        (out / f'{label}.stderr').write_text(completed.stderr)
        records.append({'command': label, 'argv': arguments, 'exit': completed.returncode})
        assert completed.returncode == (0 if accepted else 1), (label, completed.returncode, completed.stderr)
        return completed

    def launch(binary, db):
        label = f'server-{len(servers)}'
        log = (out / f'{label}.stderr').open('w')
        logs.append(log)
        argv = [str(binary), 'serve', str(db), '127.0.0.1:0']
        process = subprocess.Popen(argv, stdout=subprocess.PIPE, stderr=log, text=True)
        servers.append(process)
        receipt = {'server': label, 'argv': argv, 'pid': process.pid}
        records.append(receipt)
        with selectors.DefaultSelector() as selector:
            selector.register(process.stdout, selectors.EVENT_READ)
            assert selector.select(15), (label, 'did not announce listening address')
            address = process.stdout.readline().strip()
        (out / f'{label}.stdout').write_text(address + '\n')
        assert re.fullmatch(r'127\.0\.0\.1:[0-9]+', address), (label, address)
        assert process.poll() is None, (label, 'server exited after announcing address')
        receipt['address'] = address
        return 'http://' + address

    def http(base, label, method, route, body, expected_status, expected_body=None, expected_error=None):
        data = json.dumps(body).encode() if body is not None else None
        request = urllib.request.Request(base + route, data=data, method=method,
                                         headers={'Content-Type': 'application/json'})
        try:
            response = urllib.request.urlopen(request, timeout=15)
        except urllib.error.HTTPError as error:
            response = error
        with response:
            status = response.status
            payload = json.loads(response.read())
        records.append({'http': label, 'method': method, 'route': route, 'body': body,
                        'status': status, 'response': payload})
        assert status == expected_status, (label, status, payload)
        if expected_body is not None:
            assert payload == expected_body, (label, payload, expected_body)
        if expected_error is not None:
            assert set(payload) == {'error'} and set(payload['error']) == {'code', 'message'}, (label, payload)
            assert payload['error']['code'] == expected_error, (label, payload)
        return payload

    def stored(db, table, columns, row_id):
        with sqlite3.connect(db) as connection:
            row = connection.execute(f'SELECT {columns} FROM {table} WHERE id=?', (row_id,)).fetchone()
        records.append({'sqlite': f'{table}/{row_id}', 'columns': columns, 'row': row})
        return row

    def reservation():
        binary, db = out / 'reservation', out / 'reservation.sqlite'
        paths.update({'reservation-binary': binary, 'reservation-db': db,
                      'reservation-generated-rust': out / 'reservation.build/src/main.rs'})
        command('build-reservation', [compiler, 'build', paths['example'], '-o', binary])
        command('init-reservation', [binary, 'init', db])
        base = launch(binary, db)
        row = {'id': 1, 'stock': 10, 'accepted': False}
        http(base, 'create-reservation', 'POST', '/Reservation/1', {'stock': 10, 'accepted': False}, 201, row)
        def attempt(host, label, key, q, expected_status, expected_body=None, expected_error=None):
            return http(host, label, 'POST', '/Reservation/1/attempt',
                        {'key': key, 'args': {'q': q}}, expected_status, expected_body, expected_error)
        taken = {'id': 1, 'stock': 7, 'accepted': True}
        rejected = {'id': 1, 'stock': 7, 'accepted': False}
        attempt(base, 'some-ok', 'take', 3, 200, taken)
        attempt(base, 'same-key-replay', 'take', 3, 200, taken)
        attempt(base, 'some-err-insufficient', 'too-much', 8, 200, rejected)
        attempt(base, 'none-err-empty', 'empty', 0, 200, rejected)
        attempt(base, 'historical-replay', 'take', 3, 200, taken)
        http(base, 'current-after-replay', 'GET', '/Reservation/1', None, 200, rejected)
        attempt(base, 'key-payload-conflict', 'take', 4, 409, expected_error='key_conflict')
        assert stored(db, 'Reservation', 'stock,accepted', 1) == (7, 0)
        final = {'id': 1, 'stock': 0, 'accepted': True}
        attempt(base, 'exact-stock', 'all', 7, 200, final)
        assert stored(db, 'Reservation', 'stock,accepted', 1) == (0, 1)
        process = servers[-1]
        process.terminate()
        process.wait(timeout=10)
        restarted = launch(binary, db)
        http(restarted, 'restart-state', 'GET', '/Reservation/1', None, 200, final)
        attempt(restarted, 'restart-historical-replay', 'take', 3, 200, taken)
        http(restarted, 'restart-current-still-final', 'GET', '/Reservation/1', None, 200, final)
        assert stored(db, 'Reservation', 'stock,accepted', 1) == (0, 1)

    def probe():
        source, binary, db = out / 'probe.ral', out / 'probe', out / 'probe.sqlite'
        source.write_text(PROBE)
        paths.update({'probe-source': source, 'probe-binary': binary, 'probe-db': db,
                      'probe-generated-rust': out / 'probe.build/src/main.rs'})
        command('build-probe', [compiler, 'build', source, '-o', binary])
        command('init-probe', [binary, 'init', db])
        base = launch(binary, db)
        for row_id, value, enabled in ((1, 7, True), (2, 7, False), (3, 10, True), (4, 0, True)):
            initial = {'input': value, 'on': enabled, 'output': 0, 'shadowed': 0,
                       'nested_output': 0, 'option_flag': False, 'result_flag': False}
            http(base, f'probe-create-{row_id}', 'POST', f'/Probe/{row_id}', initial, 201,
                 {'id': row_id, **initial})
            expected = {'id': row_id, **initial,
                        'output': (min(value + 1, 10) if enabled else 0),
                        'shadowed': (0 if enabled else value),
                        'nested_output': (value if enabled else 0),
                        'option_flag': (enabled and value != 0),
                        'result_flag': (enabled and value > 0)}
            http(base, f'probe-compute-{row_id}', 'POST', f'/Probe/{row_id}/compute', {}, 200, expected)
            http(base, f'probe-read-{row_id}', 'GET', f'/Probe/{row_id}', None, 200, expected)
            assert stored(db, 'Probe', 'input,"on",output,shadowed,nested_output,option_flag,result_flag', row_id) == (
                value, int(enabled), expected['output'], expected['shadowed'], expected['nested_output'],
                int(expected['option_flag']), int(expected['result_flag']))

    def negatives():
        for label, source in NEGATIVES.items():
            fixture = out / f'reject-{label}.ral'
            fixture.write_text(source + '\n')
            paths[f'reject-{label}'] = fixture
            command(f'reject-{label}', [compiler, 'check', fixture], accepted=False)

    failure = None
    try:
        reservation()
        probe()
        negatives()
        result['passed'] = True
        result['negative_programs'] = len(NEGATIVES)
    except BaseException as error:
        failure = error
        result['failure'] = {'type': type(error).__name__, 'message': str(error), 'traceback': traceback.format_exc()}
    finally:
        for process in servers:
            if process.poll() is None:
                process.terminate()
                try:
                    process.wait(timeout=10)
                except subprocess.TimeoutExpired:
                    process.kill()
                    process.wait(timeout=5)
            if process.stdout:
                process.stdout.close()
        for log in logs:
            log.close()
        result['servers'] = [{'pid': process.pid, 'exit': process.returncode} for process in servers]
        (out / 'result.json').write_text(json.dumps(result, indent=2) + '\n')
        for path in (out / 'result.json', *out.glob('*.stdout'), *out.glob('*.stderr')):
            paths[path.name] = path
        hashes = {name: {'path': str(path), 'sha256': hashlib.sha256(path.read_bytes()).hexdigest()}
                  for name, path in paths.items() if path.is_file()}
        (out / 'hashes.json').write_text(json.dumps(hashes, indent=2) + '\n')
    if failure is not None:
        raise failure
    print(json.dumps({'passed': True, 'receipts': str(out), 'negative_programs': len(NEGATIVES)}))


if __name__ == '__main__':
    main()
