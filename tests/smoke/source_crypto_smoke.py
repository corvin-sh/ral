"""Native source-crypto regression. Keys, bearer and test plaintext never enter argv.

Run: python3 tests/smoke/source_crypto_smoke.py --compiler target/debug/ralc
Requires z3, cargo, OpenSSL CLI. Captured compiler receipts contain source, not keys.
"""
import argparse
import base64
from http.client import HTTPConnection
import hashlib
import json
import os
from pathlib import Path
import secrets
import selectors
import struct
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]


def private_json(path, value):
    with os.fdopen(os.open(path, os.O_CREAT | os.O_EXCL | os.O_WRONLY, 0o600), 'w') as handle:
        json.dump(value, handle)


def frame(*parts):
    return b''.join(struct.pack('<I', len(part)) + part for part in parts)


def public_key(seed):
    der = bytes.fromhex('302e020100300506032b657004220420') + seed
    result = subprocess.run(['openssl', 'pkey', '-inform', 'DER', '-pubout', '-outform', 'DER'],
                            input=der, capture_output=True, timeout=10)
    assert result.returncode == 0, 'OpenSSL could not derive Ed25519 public key'
    prefix = bytes.fromhex('302a300506032b6570032100')
    assert result.stdout.startswith(prefix) and len(result.stdout) == len(prefix) + 32
    return result.stdout[len(prefix):]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--compiler', type=Path, default=ROOT / 'target/debug/ralc')
    options = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix='ral-source-crypto-') as directory:
        root = Path(directory)
        binary, db = root / 'app', root / 'app.sqlite'
        source = ROOT / 'examples/source-crypto.ral'
        built = subprocess.run([str(options.compiler.resolve()), 'build', str(source), '-o', str(binary)],
                               capture_output=True, timeout=300)
        assert built.returncode == 0, ('source crypto native compiler build failed', built.stderr.decode(errors='replace'))
        for rejected in ('crypto/secret-output.ral', 'crypto/secret-record.ral',
                         'crypto/decrypted-output.ral', 'crypto/secret-format.ral',
                         'crypto/secret-table.ral'):
            candidate = ROOT / 'examples/rejected' / rejected
            denied = subprocess.run([str(options.compiler.resolve()), 'check', str(candidate)],
                                    capture_output=True, timeout=30)
            assert denied.returncode != 0, (
                f'forbidden Secret flow accepted: {rejected}'
            )
        initialized = subprocess.run([str(binary), 'init', str(db)], capture_output=True, timeout=20)
        assert initialized.returncode == 0, 'source crypto schema init failed'

        operator_token, unprivileged_token = secrets.token_urlsafe(48), secrets.token_urlsafe(48)
        auth_file, secret_file = root / 'auth.json', root / 'secrets.json'
        wrong_file, different_file, missing_file = (root / name for name in
            ('wrong.json', 'different.json', 'missing.json'))
        private_json(auth_file, {'credentials': [
            {'token': operator_token, 'subject': 7, 'tenant': 42, 'role': 1},
            {'token': unprivileged_token, 'subject': 8, 'tenant': 42, 'role': 2},
        ]})
        plaintext = b'public ingress sample'
        seed = secrets.token_urlsafe(24).encode('ascii')
        aes = secrets.token_urlsafe(24)
        keys = {'mac_key': secrets.token_urlsafe(32), 'signing_key': seed.decode('ascii'),
                'aes_key': aes, 'expected_message': plaintext.decode('ascii'),
                'password': secrets.token_urlsafe(24)}
        private_json(secret_file, {'secrets': [{'name': name, 'value': value} for name, value in keys.items()]})
        private_json(wrong_file, {'secrets': [
            {'name': name, 'value': secrets.token_urlsafe(24) if name in ('aes_key', 'mac_key') else value}
            for name, value in keys.items()
        ]})
        private_json(different_file, {'secrets': [
            {'name': name, 'value': 'another secret payload' if name == 'expected_message' else value}
            for name, value in keys.items()
        ]})
        private_json(missing_file, {'secrets': []})
        env = os.environ.copy()
        env['RAL_AUTH_FILE'] = str(auth_file)
        env['RAL_SECRET_FILE'] = str(secret_file)
        env['RAL_AUTH_TOKEN'] = operator_token

        def invoke(name, *parts, environment=env, expected=None):
            process = subprocess.run([str(binary), 'crypto', str(db), name], input=frame(*parts),
                                     env=environment, capture_output=True, timeout=25)
            if expected is not None:
                assert process.returncode != 0 and process.stdout == b'' and expected in process.stderr, (
                    f'{name} failed without expected classified error'
                )
                return None
            assert process.returncode == 0, f'{name} operation failed'
            return process.stdout.strip()

        assert invoke('digest', plaintext) == hashlib.sha256(plaintext).hexdigest().encode()
        assert invoke('random_digest') != invoke('random_digest'), 'random source did not vary'
        tag = bytes.fromhex(invoke('tag', plaintext).decode())
        assert invoke('tag_valid', plaintext, tag,
                      environment=dict(env, RAL_SECRET_FILE=str(wrong_file))) == b'false'
        assert invoke('tag_valid', plaintext, tag) == b'true'
        assert invoke('tag_valid', plaintext + b'!', tag) == b'false'
        signature = bytes.fromhex(invoke('signature', plaintext).decode())
        public = public_key(seed)
        assert invoke('signature_valid', public, plaintext, signature) == b'true'
        assert invoke('signature_valid', public, plaintext, signature[:-1] + bytes([signature[-1] ^ 1])) == b'false'
        assert invoke('signature_valid', secrets.token_bytes(32), plaintext, signature) == b'false'
        aad = b'tenant=42'
        cipher = bytes.fromhex(invoke('encrypt', plaintext, aad).decode())
        assert cipher != plaintext and len(cipher) == len(plaintext) + 28
        assert invoke('decrypted_digest', cipher, aad) == hashlib.sha256(plaintext).hexdigest().encode()
        rewrapped = bytes.fromhex(invoke('rewrap', cipher, aad).decode())
        assert rewrapped != cipher and len(rewrapped) == len(cipher)
        assert invoke('decrypted_digest', rewrapped, aad) == hashlib.sha256(plaintext).hexdigest().encode()
        assert invoke('decrypted_equals', cipher, aad) == b'true'
        assert invoke('decrypted_equals', cipher, aad,
                      environment=dict(env, RAL_SECRET_FILE=str(different_file))) == b'false'
        invoke('decrypted_digest', b'short', aad, expected=b'crypto_invalid_ciphertext')
        invoke('decrypted_digest', cipher, b'tenant=43', expected=b'crypto_authentication_failed')
        invoke('decrypted_digest', cipher[:-1] + bytes([cipher[-1] ^ 1]), aad,
               expected=b'crypto_authentication_failed')
        wrong_env = dict(env, RAL_SECRET_FILE=str(wrong_file))
        invoke('decrypted_digest', cipher, aad, environment=wrong_env, expected=b'crypto_authentication_failed')
        stored = bytes.fromhex(invoke('password_record').decode())
        assert len(stored) == 48 and invoke('password_valid', stored) == b'true'
        assert invoke('password_valid', stored[:-1] + bytes([stored[-1] ^ 1])) == b'false'
        outsider = dict(env, RAL_AUTH_TOKEN=unprivileged_token)
        invoke('tag', plaintext, environment=dict(env, RAL_SECRET_FILE=str(missing_file)),
               expected=b'crypto_key_missing')
        invoke('tag', plaintext, environment=outsider, expected=b'forbidden')
        oversized = subprocess.run([str(binary), 'crypto', str(db), 'digest'], input=frame(b'X' * 513),
                                   env=env, capture_output=True, timeout=10)
        assert oversized.returncode != 0 and not oversized.stdout and b'crypto_input_too_large' in oversized.stderr

        server_env = dict(env)
        server_env.pop('RAL_AUTH_TOKEN')
        server = subprocess.Popen([str(binary), 'serve', str(db), '127.0.0.1:0'], env=server_env,
                                  stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True)
        try:
            with selectors.DefaultSelector() as selector:
                selector.register(server.stdout, selectors.EVENT_READ)
                assert selector.select(15), 'protected native service did not start'
                address = server.stdout.readline().strip()
            host, port = address.rsplit(':', 1)
            assert host == '127.0.0.1'

            def post(route, token, data):
                connection = HTTPConnection(host, int(port), timeout=10)
                connection.request('POST', route, json.dumps(data).encode(),
                                   {'Authorization': 'Bearer ' + token, 'Content-Type': 'application/json'})
                response = connection.getresponse()
                body = response.read()
                status = response.status
                connection.close()
                assert status in (200, 201), f'identity action failed: {route}'
                return json.loads(body)

            def crypto_call(name, token, fields, *, status=200, raw=None, method='POST', extra=None):
                connection = HTTPConnection(host, int(port), timeout=10)
                payload = raw if raw is not None else json.dumps({
                    field: base64.b64encode(value).decode('ascii') for field, value in fields.items()
                }).encode('ascii')
                headers = {'Authorization': 'Bearer ' + token, 'Content-Type': 'application/json'}
                if extra:
                    headers.update(extra)
                connection.request(method, '/@crypto/' + name, payload, headers)
                reply = connection.getresponse()
                data, code = reply.read(), reply.status
                connection.close()
                assert code == status, f'crypto HTTP {name} returned unexpected status {code}'
                result = json.loads(data)
                if status != 200:
                    assert 'result' not in result and 'error' in result
                    for forbidden in (token, operator_token, unprivileged_token, seed.decode(), aes,
                                      keys['mac_key'], plaintext.decode('ascii')):
                        assert forbidden not in data.decode('utf-8')
                    return result['error']['code']
                assert list(result) == ['result']
                return result['result']

            assert base64.b64decode(crypto_call('digest', operator_token, {'message': plaintext})) == hashlib.sha256(plaintext).digest()
            assert crypto_call('random_digest', operator_token, {}) != crypto_call('random_digest', operator_token, {})
            http_tag = base64.b64decode(crypto_call('tag', operator_token, {'message': plaintext}))
            assert crypto_call('tag_valid', operator_token, {'message': plaintext, 'tag': http_tag}) is True
            assert crypto_call('tag_valid', operator_token, {'message': plaintext + b'!', 'tag': http_tag}) is False
            http_cipher = base64.b64decode(crypto_call('encrypt', operator_token, {
                'message': plaintext, 'associated': aad}))
            assert http_cipher != plaintext and len(http_cipher) == len(plaintext) + 28
            assert base64.b64decode(crypto_call('decrypted_digest', operator_token, {
                'cipher': http_cipher, 'associated': aad})) == hashlib.sha256(plaintext).digest()
            assert crypto_call('decrypted_equals', operator_token, {
                'cipher': http_cipher, 'associated': aad}) is True
            assert crypto_call('decrypted_digest', operator_token, {
                'cipher': http_cipher[:-1] + bytes([http_cipher[-1] ^ 1]), 'associated': aad},
                status=400) == 'crypto_authentication_failed'
            assert crypto_call('decrypted_digest', operator_token, {
                'cipher': http_cipher, 'associated': b'wrong'}, status=400) == 'crypto_authentication_failed'
            assert crypto_call('digest', operator_token, {}, status=400) == 'crypto_invalid_input'
            over_field = b'{"message":"' + base64.b64encode(b'X' * 513) + b'"}'
            assert crypto_call('digest', operator_token, {}, raw=over_field, status=400) == 'crypto_invalid_input'
            assert crypto_call('digest', operator_token, {}, raw=b'X' * 1024, status=413) == 'body_too_large'
            assert crypto_call('digest', operator_token, {}, raw=b'{"message":"Zg"}', status=400) == 'crypto_invalid_input'
            assert crypto_call('digest', operator_token, {}, raw=b'{"message":"Zg==","message":"Zg=="}',
                               status=400) == 'crypto_invalid_input'
            assert crypto_call('digest', operator_token, {}, raw=b'{"message":"Zg==","other":"Zg=="}',
                               status=400) == 'crypto_invalid_input'
            assert crypto_call('digest', operator_token, {'message': plaintext}, method='GET',
                               status=405) == 'method_not_allowed'
            assert crypto_call('nonexistent', operator_token, {}, status=404) == 'not_found'
            assert crypto_call('tag', unprivileged_token, {'message': plaintext}, status=403) == 'forbidden'
            assert crypto_call('tag', unprivileged_token, {'message': plaintext},
                               extra={'X-RAL-Generation': 'wrong'}, status=403) == 'forbidden'
            assert crypto_call('tag', operator_token, {'message': plaintext},
                               extra={'X-RAL-Generation': 'wrong'}, status=409) == 'history_mismatch'

            challenge = post('/ral/challenge', operator_token, {})['challenge']
            session = post('/ral/session', operator_token, {'challenge': challenge})['session']
            session_env = dict(env, RAL_AUTH_TOKEN=session)
            assert invoke('tag', plaintext, environment=session_env) == invoke('tag', plaintext)
            assert base64.b64decode(crypto_call('tag', session, {'message': plaintext})) == http_tag
            post('/ral/session/end', session, {})
            invoke('tag', plaintext, environment=session_env, expected=b'unauthorized')
            assert crypto_call('tag', session, {'message': plaintext}, status=401) == 'unauthorized'
            assert crypto_call('tag', session, {'message': plaintext},
                               extra={'X-RAL-Generation': 'wrong'}, status=401) == 'unauthorized'
        finally:
            server.terminate()
            server.wait(timeout=10)
            server.stdout.close()
        print('native source-crypto regression passed')


if __name__ == '__main__':
    main()
