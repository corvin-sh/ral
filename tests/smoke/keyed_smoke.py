"""End-to-end RAL keyed transitions, including a real post-commit SIGKILL."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import selectors
import signal
import sqlite3
import subprocess
import sys
import time
import urllib.error
import urllib.request

ROOT = Path(__file__).resolve().parents[2]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--compiler', type=Path, default=ROOT / 'target/debug/ralc')
    parser.add_argument('--out', type=Path, required=True)
    parser.add_argument('--certify-scalar', action='store_true',
                        help='require the pinned program-specific scalar certificate on the built native artifact')
    options = parser.parse_args()
    out = options.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    compiler = options.compiler.resolve(strict=True)
    binary, db = out / 'counter', out / 'counter.sqlite'
    records, servers, logs = [], [], []

    def command(label, argv):
        result = subprocess.run(list(map(str, argv)), capture_output=True, text=True, timeout=300)
        (out / (label + '.stdout')).write_text(result.stdout)
        (out / (label + '.stderr')).write_text(result.stderr)
        records.append({'command': label, 'argv': list(map(str, argv)), 'exit': result.returncode})
        assert result.returncode == 0, (label, result.stderr)
        return result.stdout

    def start():
        log = (out / f'server-{len(logs)}.stderr').open('w')
        logs.append(log)
        process = subprocess.Popen([str(binary), 'serve', str(db), '127.0.0.1:0'],
                                   stdout=subprocess.PIPE, stderr=log, text=True)
        servers.append(process)
        with selectors.DefaultSelector() as selector:
            selector.register(process.stdout, selectors.EVENT_READ)
            assert selector.select(15), 'server startup deadline'
            address = process.stdout.readline().strip()
        assert address.startswith('127.0.0.1:') and address.split(':')[1].isdigit(), address
        return 'http://' + address

    def http(base, method, route, body=None):
        data = body if isinstance(body, bytes) else json.dumps(body).encode() if body is not None else None
        request = urllib.request.Request(base + route, data=data, method=method,
                                         headers={'Content-Type': 'application/json'})
        try:
            response = urllib.request.urlopen(request, timeout=20)
        except urllib.error.HTTPError as error:
            response = error
        with response:
            value = json.loads(response.read())
            status = response.status
        records.append({'http': method, 'route': route, 'request': data.decode() if data else None,
                        'status': status, 'response': value})
        return status, value

    def apply(base, row, key, delta):
        return http(base, 'POST', f'/Counter/{row}/add', {'key': key, 'args': {'delta': delta}})

    def stored(row=2):
        with sqlite3.connect(db) as connection:
            return connection.execute('SELECT value,enabled FROM Counter WHERE id=?', (row,)).fetchone()

    try:
        mode = '--certify-scalar' if options.certify_scalar else '--validate-lowering'
        command('build', [compiler, 'build', ROOT / 'examples/keyed-counter.ral', '-o', binary, mode])
        build_dir = binary.with_name(binary.name + '.build')
        if options.certify_scalar:
            certificate = build_dir / 'scalar-certificate-proof' / 'manifest.json'
            manifest = json.loads(certificate.read_text())
            assert manifest['status'] == 'passed'
            assert manifest['inputs']['source.ral']['sha256'] == hashlib.sha256((build_dir / 'source.ral').read_bytes()).hexdigest()
            assert manifest['inputs']['validated-main.rs']['sha256'] == hashlib.sha256((build_dir / 'src/main.rs').read_bytes()).hexdigest()
            records.append({'scenario': 'native-keyed-with-program-specific-source-target-certificate',
                            'certificate': str(certificate), 'passed': True})
            # A valid proof must not certify a different source or emitted unit.
            for label, changed, addition in (
                ('source', 'source.ral', b'\ntype UncertifiedExtra = Int[0, 1];\n'),
                ('target', 'validated-main.rs', b'\nfn uncertified_extra() {}\n'),
            ):
                altered = out / f'certificate-altered-{label}'
                altered.mkdir()
                for name in manifest['inputs']:
                    (altered / name).write_bytes((build_dir / name).read_bytes())
                path = altered / changed
                path.write_bytes(path.read_bytes() + addition)
                attempt = subprocess.run(
                    [sys.executable, str(altered / 'certify.py'), '--build-dir', str(altered)],
                    capture_output=True, text=True, timeout=30)
                (altered / 'stdout').write_text(attempt.stdout)
                (altered / 'stderr').write_text(attempt.stderr)
                rejected = json.loads((altered / 'scalar-certificate-proof/manifest.json').read_text())
                assert attempt.returncode != 0 and rejected['status'] == 'failed'
                assert not rejected['runs'], 'mixed input must be rejected before proof execution'
                records.append({'scenario': f'certificate-rejects-altered-{label}',
                                'exit': attempt.returncode, 'errors': rejected['errors']})
        else:
            assert (build_dir / 'lowering-validation.txt').is_file()
        assert (build_dir / 'validated-main.rs').is_file()
        command('native-file', ['file', binary])
        command('init', [binary, 'init', db])
        base, other = start(), start()
        for row in (1, 2):
            assert http(base, 'POST', f'/Counter/{row}', {'value': 0, 'enabled': True})[0] == 201
        first = (200, {'id': 1, 'value': 5, 'enabled': True})
        assert apply(base, 1, 'first', 5) == first
        assert apply(other, 1, 'first', 5) == first
        assert apply(base, 1, 'later', 2) == (200, {'id': 1, 'value': 7, 'enabled': True})
        assert apply(other, 1, 'first', 5) == first
        for row, delta in ((1, 6), (2, 5)):
            status, error = apply(base, row, 'first', delta)
            assert status == 409 and error['error']['code'] == 'key_conflict'
        assert stored(1) == (7, 1) and stored(2) == (0, 1)

        assert http(base, 'POST', '/Counter/1/disable', {}) == (200, {'id': 1, 'value': 7, 'enabled': False})
        assert apply(other, 1, 'first', 5) == first  # Replay before current guard evaluation.
        assert apply(base, 1, 'previously-rejected', 1)[0] == 409
        assert apply(base, 2, 'previously-rejected', 1) == (200, {'id': 2, 'value': 1, 'enabled': True})
        records.append({'scenario': 'historical-replay-conflict-target-and-rejection-without-key-consumption', 'passed': True})

        def repeat(i):
            return apply(base if i % 2 else other, 2, 'concurrent', 3)
        with ThreadPoolExecutor(max_workers=16) as pool:
            results = list(pool.map(repeat, range(16)))
        assert results == [(200, {'id': 2, 'value': 4, 'enabled': True})] * 16
        assert stored() == (4, 1)
        with ThreadPoolExecutor(max_workers=16) as pool:
            results = list(pool.map(lambda i: apply(base if i % 2 else other, 2, f'unique-{i}', 1), range(16)))
        assert all(status == 200 for status, _ in results)
        assert sorted(value['value'] for _, value in results) == list(range(5, 21))
        assert stored() == (20, 1)
        records.append({'scenario': 'concurrent-replay-and-distinct-keys', 'passed': True})

        bad = [
            b'{}', b'{"key":"missing"}', b'{"args":{"delta":1}}',
            b'{"key":"x","args":{"delta":1},"extra":0}',
            b'{"key":"x","key":"y","args":{"delta":1}}',
            b'{"key":"x","args":{"delta":1},"args":{"delta":2}}',
            b'{"key":"x","args":{"delta":1,"delta":2}}',
            b'{"key":"x","args":{"delta":1,"delt\\u0061":2}}',
            b'{"key":"","args":{"delta":1}}',
            b'{"key":3,"args":{"delta":1}}',
            b'{"key":"x","args":{"delta":true}}',
            b'{"key":"x","args":{"delta":1.0}}',
            b'{"key":"x","args":{"delta":-1}}',
            b'{"key":"overflow","args":{"delta":9223372036854775808}}',
            b'{"key":"out-of-domain","args":{"delta":1000001}}',
            b'{"key":"x","args":{"delta":1}} trailing',
            json.dumps({'key': 'x' * 129, 'args': {'delta': 1}}).encode(),
        ]
        for body in bad:
            assert http(base, 'POST', '/Counter/2/add', body)[0] == 400, body
        assert stored() == (20, 1)
        assert apply(base, 2, 'capacity', 1000000)[0] == 409
        assert stored() == (20, 1)
        assert apply(base, 2, 'capacity', 0)[0] == 200  # Rejected request didn't occupy key.
        records.append({'scenario': 'strict-envelope-and-frame-preservation', 'passed': True})

        # Native `call` uses exactly the HTTP transaction handler, no fault hooks.
        read_fd, write_fd = os.pipe()
        child = None
        filler = 0
        try:
            os.set_blocking(write_fd, False)
            for chunk in (b'x' * 65536, b'x'):
                while True:
                    try:
                        filler += os.write(write_fd, chunk)
                    except BlockingIOError:
                        break
            os.set_blocking(write_fd, True)
            request = json.dumps({'key': 'lost-response', 'args': {'delta': 7}})
            child = subprocess.Popen([str(binary), 'call', str(db), '/Counter/2/add', request],
                                     stdout=write_fd, stderr=subprocess.PIPE)
            os.close(write_fd)
            write_fd = -1
            deadline = time.monotonic() + 15
            while stored() == (20, 1):
                assert child.poll() is None and time.monotonic() < deadline, 'native call failed before commit'
                time.sleep(0.01)
            assert stored() == (27, 1)
            assert child.poll() is None, 'response must still be blocked'
            child.kill()
            assert child.wait(timeout=5) == -signal.SIGKILL
            received = bytearray()
            while True:
                chunk = os.read(read_fd, 65536)
                if not chunk:
                    break
                received.extend(chunk)
            assert received == b'x' * filler
            records.append({'scenario': 'sigkill-after-commit-before-response', 'exit': child.returncode,
                            'committed_value': 27, 'response_bytes': 0, 'stderr': child.stderr.read().decode(), 'passed': True})
        finally:
            if child is not None:
                if child.poll() is None:
                    child.kill()
                child.wait(timeout=5)
                child.stderr.close()
            os.close(read_fd)
            if write_fd >= 0:
                os.close(write_fd)
        for process in servers:
            process.terminate()
            process.wait(timeout=10)
        restarted = start()
        assert apply(restarted, 2, 'lost-response', 7) == (200, {'id': 2, 'value': 27, 'enabled': True})
        assert stored() == (27, 1)
        assert apply(restarted, 2, 'lost-response', 8)[0] == 409
        # A held read transaction blocks SQLite's rollback-journal COMMIT,
        # after the callback and ledger insert have run but before publication.
        # A successful response here would be a success-before-commit bug.
        reader = sqlite3.connect(db, timeout=10)
        try:
            assert reader.execute('PRAGMA journal_mode').fetchone() == ('delete',)
            reader.execute('BEGIN')
            assert reader.execute('SELECT value FROM Counter WHERE id=2').fetchone() == (27,)
            blocked = subprocess.run(
                [str(binary), 'call', str(db), '/Counter/2/add',
                 json.dumps({'key': 'commit-blocked', 'args': {'delta': 1}})],
                capture_output=True, text=True, timeout=20,
            )
            assert blocked.returncode != 0 and blocked.stdout == '' and 'outcome_unknown' in blocked.stderr, blocked
            records.append({'scenario': 'no-success-before-failed-commit',
                            'exit': blocked.returncode, 'stdout': blocked.stdout,
                            'stderr': blocked.stderr, 'passed': True})
        finally:
            reader.rollback()
            reader.close()
        with sqlite3.connect(db) as connection:
            assert stored() == (27, 1)
            assert connection.execute('SELECT count(*) FROM ral_internal_operations WHERE key=?',
                                      ('commit-blocked',)).fetchone() == (0,)
        assert apply(restarted, 2, 'commit-blocked', 1) == (200, {'id': 2, 'value': 28, 'enabled': True})
        # Separately mutate a disposable copy outside the trusted adapter.
        # An effect without its receipt *does* double-apply on retry: this is
        # a negative witness to the required atomic publication premise, not
        # a claim that the runtime tolerates arbitrary external SQL writers.
        split = out / 'split-effect-only.sqlite'
        with sqlite3.connect(db) as original, sqlite3.connect(split) as copy:
            original.backup(copy)
            copy.execute('UPDATE Counter SET value = value + 1 WHERE id = 2')
            assert copy.execute('SELECT count(*) FROM ral_internal_operations WHERE key=?',
                                ('unreceipted',)).fetchone() == (0,)
            copy.commit()
        split_call = subprocess.run(
            [str(binary), 'call', str(split), '/Counter/2/add',
             json.dumps({'key': 'unreceipted', 'args': {'delta': 1}})],
            capture_output=True, text=True, timeout=20,
        )
        assert split_call.returncode == 0, split_call.stderr
        assert json.loads(split_call.stdout)['value'] == 30
        with sqlite3.connect(split) as copy:
            assert copy.execute('SELECT value FROM Counter WHERE id=2').fetchone() == (30,)
            assert copy.execute('SELECT count(*) FROM ral_internal_operations WHERE key=?',
                                ('unreceipted',)).fetchone() == (1,)
        records.append({'scenario': 'external-sql-split-effect-receipt-counterexample',
                        'trust_boundary': 'untrusted direct SQL mutation of copied database',
                        'duplicate_effect': True, 'passed': True})
        with sqlite3.connect(db) as connection:
            assert connection.execute('PRAGMA integrity_check').fetchone() == ('ok',)
        records.append({'scenario': 'restart-retry-without-second-effect', 'passed': True})
        validated = binary.with_name(binary.name + '.build') / 'validated-main.rs'
        checked_source = binary.with_name(binary.name + '.build') / 'source.ral'
        assert checked_source.read_bytes() == (ROOT / 'examples/keyed-counter.ral').read_bytes()
        assert validated.read_bytes() == (binary.with_name(binary.name + '.build') / 'src/main.rs').read_bytes()
        inputs = [compiler, binary, ROOT / 'examples/keyed-counter.ral', checked_source, validated,
                  ROOT / 'runtime/src/lib.rs', ROOT / 'src/codegen.rs',
                  ROOT / 'src/lowering_validation.rs', ROOT / 'src/semantics.rs',
                  ROOT / 'proofs/RalSemantics.lean', ROOT / 'proofs/ScalarLowering.lean',
                  ROOT / 'proofs/check.py']
        if options.certify_scalar:
            inputs.extend([ROOT / 'src/scalar_certificate.rs', ROOT / 'proofs/certify.py',
                           build_dir / 'scalar-certificate.lean',
                           build_dir / 'scalar-certificate-proof' / 'manifest.json'])
        hashes = {str(path): hashlib.sha256(path.read_bytes()).hexdigest() for path in inputs}
        report = {'passed': True, 'records': records, 'sha256': hashes,
                  'scope': 'Generated native program; finite scenarios, trusted adapter and compiler not proved. External SQL split is an out-of-contract counterexample.'}
        (out / 'result.json').write_text(json.dumps(report, indent=2) + '\n')
        print(json.dumps({'passed': True, 'receipts': str(out), 'scenarios': sum('scenario' in r for r in records)}))
    finally:
        for process in servers:
            if process.poll() is None:
                process.terminate()
                process.wait(timeout=10)
            process.stdout.close()
        for log in logs:
            log.close()


if __name__ == '__main__':
    main()
