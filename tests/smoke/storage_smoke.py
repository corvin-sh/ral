"""Native storage regression: execute generated SQLite/filesystem program, not a mock.

python3 tests/smoke/storage_smoke.py --compiler target/debug/ralc
This creates a temporary database and credential file; does not claim formal refinement.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sqlite3
import tempfile
import time
import urllib.error
import urllib.request

ROOT = Path(__file__).resolve().parents[2]

def main():
    p = argparse.ArgumentParser()
    p.add_argument('--compiler', type=Path, required=True)
    args = p.parse_args()
    compiler = args.compiler.resolve()
    with tempfile.TemporaryDirectory(prefix='ral-storage-native-') as tmp:
        root = Path(tmp)
        binary = root / 'storage'
        db = root / 'store.sqlite'
        auth = root / 'credentials.json'
        secret = root / 'secrets.json'
        secret.write_text(json.dumps({'secrets':[{'name':'storage_link_key','value':'01234567890123456789012345678901'}]}))
        secret.chmod(0o600)
        token = 'a' * 64
        other = 'b' * 64
        tenant_other = 'c' * 64
        tenant_reader = 'd' * 64
        auth.write_text(json.dumps({'credentials': [
            {'token': token, 'subject': 7}, {'token': other, 'subject': 8},
            {'token': tenant_other, 'subject': 7, 'tenant': 1, 'role': 0},
            {'token': tenant_reader, 'subject': 7, 'tenant': 1, 'role': 2}]}))
        auth.chmod(0o600)
        env = os.environ.copy()
        env['RAL_AUTH_FILE'] = str(auth)
        env['RAL_AUTH_TOKEN'] = token
        env['RAL_SECRET_FILE'] = str(secret)
        for name, source in {
            'zero-size':'object_store Assets(0, 65536) { permit read role 0; permit write role 0; }',
            'quota-below-object':'object_store Assets(100, 99) { permit read role 0; permit write role 0; }',
            'duplicate':'object_store Assets(10, 20) { permit read role 0; permit write role 0; } object_store Assets(10, 20) { permit read role 0; permit write role 0; }',
            'missing-policy':'object_store Assets(10, 20) { permit read role 0; }',
            'duplicate-policy':'object_store Assets(10, 20) { permit read role 0; permit read role 0; permit write role 0; }',
            'reserved-table':'table ral_internal_storage_cache { value: Bool; }',
        }.items():
            candidate = root / (name + '.ral')
            candidate.write_text(source)
            rejected = subprocess.run([str(compiler),'check',str(candidate)],text=True,capture_output=True)
            assert rejected.returncode != 0, f'compiler accepted invalid storage source: {name}'
        subprocess.run([str(compiler), 'build', str(ROOT / 'examples/storage-upload.ral'), '-o', str(binary)], check=True)
        subprocess.run([str(binary), 'init', str(db)], check=True, env=env)
        marker = 'never_show_operator_key_87654321'
        invalid_secrets = root / 'invalid-secrets.json'
        invalid_secrets.write_text(json.dumps({'secrets':[
            {'name':'storage_link_key','value':marker},
            {'name':'storage_link_key','value':marker}]}))
        invalid_secrets.chmod(0o600)
        rejected_secret = subprocess.run([str(binary),'call',str(db),'/_storage/Assets/quota','{}'],
                                         env=dict(env,RAL_SECRET_FILE=str(invalid_secrets)),
                                         text=True,capture_output=True)
        assert rejected_secret.returncode != 0
        assert marker not in rejected_secret.stderr + rejected_secret.stdout
        def request(name, body, *, as_token=token, ok=True):
            runenv = dict(env, RAL_AUTH_TOKEN=as_token)
            result = subprocess.run([str(binary), 'call', str(db), '/_storage/Assets/' + name, json.dumps(body)], env=runenv, text=True, capture_output=True)
            if ok:
                assert result.returncode == 0, (name, result.stderr)
                return json.loads(result.stdout)
            assert result.returncode != 0, (name, result.stdout)
            return result.stderr
        no_auth = subprocess.run([str(binary),'call',str(db),'/_storage/Assets/quota','{}'],
                                 env={k:v for k,v in env.items() if k not in ('RAL_AUTH_FILE','RAL_AUTH_TOKEN')},
                                 text=True,capture_output=True)
        assert no_auth.returncode != 0, (no_auth.stdout, no_auth.stderr)
        ambiguous = subprocess.run([str(binary),'call',str(db),'/_storage/Assets/begin',
                                    '{"id":"file","id":"other"}'],env=env,text=True,capture_output=True)
        assert ambiguous.returncode != 0 and 'invalid_storage_input' in ambiguous.stderr
        assert request('begin', {'id':'file'})['version'] == 1
        assert request('part', {'id':'file', 'offset':0, 'hex':'6162'})['received'] == 2
        assert request('part', {'id':'file', 'offset':0, 'hex':'6162'})['received'] == 2
        assert 'storage_conflict' in request('part', {'id':'file','offset':0,'hex':'ffff'},ok=False)
        uploading = subprocess.Popen([str(binary),'serve',str(db),'127.0.0.1:0'],
                                     env=env,stdout=subprocess.PIPE,stderr=subprocess.PIPE,text=True)
        try:
            address = uploading.stdout.readline().strip()
            assert address and ':' in address, 'upload server did not bind'
            finish = urllib.request.Request('http://' + address + '/_storage/Assets/finish',
                                            data=b'{"id":"file"}',
                                            headers={'Authorization':'Bearer ' + token,
                                                     'Content-Type':'application/json'})
            with urllib.request.urlopen(finish,timeout=5) as response:
                assert response.status == 202 and json.load(response)['state'] == 'publishing'
        finally:
            # The DB intent committed but no read has yet renamed the staged bytes.
            # A forced server death must not publish an incomplete object as ready.
            uploading.kill()
            uploading.wait(timeout=5)
        assert request('read', {'id':'file'})['hex'] == '6162'
        assert request('quota', {})['used'] == 2
        assert 'not_found' in request('read', {'id':'file'},as_token=other,ok=False)
        assert 'not_found' in request('read', {'id':'file'},as_token=tenant_other,ok=False)
        assert request('quota', {},as_token=tenant_other)['used'] == 0
        assert request('begin', {'id':'file'},as_token=tenant_other)['version'] == 1
        assert request('part', {'id':'file','offset':0,'hex':'ff'},as_token=tenant_other)['received'] == 1
        assert request('finish', {'id':'file'},as_token=tenant_other)['state'] == 'publishing'
        assert request('read', {'id':'file'},as_token=tenant_other)['hex'] == 'ff'
        assert request('quota', {},as_token=tenant_other)['used'] == 1
        assert request('read',{'id':'file'},as_token=tenant_reader)['hex'] == 'ff'
        assert request('quota',{},as_token=tenant_reader)['used'] == 1
        assert 'forbidden' in request('begin',{'id':'reader-cannot-upload'},as_token=tenant_reader,ok=False)
        assert 'forbidden' in request('cache_put',{'key':'reader','value':'bad','generation':0,'ttl':1,'stale':0},as_token=tenant_reader,ok=False)
        assert request('read', {'id':'file'})['hex'] == '6162'
        assert request('cache_put',{'key':'shared','value':'private','generation':0,'ttl':30,'stale':30},as_token=tenant_other)['generation'] == 0
        assert request('cache_get',{'key':'shared'})['state'] == 'miss'
        assert request('flight_claim',{'key':'same','seconds':30},as_token=tenant_other)['leader'] is True
        assert request('flight_claim',{'key':'same','seconds':30})['leader'] is True
        assert request('cache_invalidate',{},as_token=tenant_other)['generation'] == 1
        assert request('cache_get',{'key':'shared'},as_token=tenant_other)['state'] == 'miss'
        assert request('cache_get',{'key':'shared'})['generation'] == 0
        assert request('reserve',{'key':'same-quota','amount':4},as_token=tenant_other)['state'] == 'reserved'
        assert request('reserve',{'key':'same-quota','amount':4},as_token=tenant_other)['state'] == 'reserved'
        assert request('return',{'key':'same-quota'},as_token=tenant_other)['state'] == 'returned'
        assert request('quota',{},as_token=tenant_other)['reserved'] == 0
        assert request('begin',{'id':'interrupted'},as_token=tenant_other)['version'] == 1
        assert request('part',{'id':'interrupted','offset':0,'hex':'aa'},as_token=tenant_other)['received'] == 1
        assert request('finish',{'id':'interrupted'},as_token=tenant_other)['state'] == 'publishing'
        with sqlite3.connect(db) as inspection:
            owner = inspection.execute('SELECT id FROM ral_internal_storage_namespace WHERE tenant=1 AND subject=7').fetchone()[0]
            assert owner < 0
            assert inspection.execute("SELECT state FROM ral_internal_storage_object WHERE store='Assets' AND subject=? AND id='interrupted'",(owner,)).fetchone()[0] == 'publishing'
        stage = Path(str(db)+'.ral-objects') / 'Assets' / str(owner) / 'interrupted.1.stage'
        stage.rename(stage.with_suffix('.data'))  # crash after rename, before DB ready commit
        assert request('range',{'id':'file','start':1,'end':2})['hex'] == '62'
        assert request('checksum',{'id':'file'})['sha256'] == hashlib.sha256(b'ab').hexdigest()
        page = request('list',{'after':'','limit':1})
        assert page['items'][0]['id'] == 'file' and page['after'] == 'file'
        assert request('list',{'after':page['after'],'limit':1})['items'] == []
        link = request('link_issue', {'id':'file','seconds':120})['url']
        assert request('replace', {'id':'file','expected_version':1,'hex':'616263'})['version'] == 2
        assert 'storage_conflict' in request('replace', {'id':'file','expected_version':1,'hex':'00'},ok=False)
        # Old links are version-scoped and may not access replacement bytes.
        # A real GET below also exercises the HTTP bearer boundary.
        server = subprocess.Popen([str(binary),'serve',str(db),'127.0.0.1:0'],env=env,stdout=subprocess.PIPE,stderr=subprocess.PIPE,text=True)
        try:
            address = server.stdout.readline().strip()
            assert address and ':' in address, 'server did not publish listening address'
            def get(path, auth_token):
                req = urllib.request.Request('http://' + address + path, headers={'Authorization':'Bearer ' + auth_token})
                try:
                    with urllib.request.urlopen(req,timeout=5) as response:
                        return response.status,json.load(response)
                except urllib.error.HTTPError as error:
                    return error.code,json.load(error)
            def post(path, payload, auth_token):
                req = urllib.request.Request('http://' + address + path,
                                             data=json.dumps(payload).encode(),
                                             headers={'Authorization':'Bearer ' + auth_token,
                                                      'Content-Type':'application/json'})
                try:
                    with urllib.request.urlopen(req,timeout=5) as response:
                        return response.status,json.load(response)
                except urllib.error.HTTPError as error:
                    return error.code,json.load(error)
            assert post('/_storage/Assets/read',{'id':'interrupted'},tenant_other)[1]['hex'] == 'aa'
            assert request('quota',{},as_token=tenant_other)['used'] == 2
            assert get(link,token)[0] == 403
            fresh_link = request('link_issue', {'id':'file','seconds':120})['url']
            assert get(fresh_link,token)[1]['hex'] == '616263'
            assert get(fresh_link,other)[0] != 200
            tenant_link = post('/_storage/Assets/link_issue',{'id':'file','seconds':120},tenant_other)[1]['url']
            assert get(tenant_link,tenant_other)[1]['hex'] == 'ff'
            assert get(tenant_link,token)[0] == 403
            reader_link = post('/_storage/Assets/link_issue',{'id':'file','seconds':120},tenant_reader)[1]['url']
            assert get(reader_link,tenant_reader)[1]['hex'] == 'ff'
            assert get(reader_link,tenant_other)[0] == 403
            assert post('/_storage/Assets/cache_invalidate',{},tenant_other)[1]['generation'] == 2
            assert get(tenant_link,tenant_other)[0] == 403
            assert get(fresh_link,token)[1]['hex'] == '616263'
            delegated = post('/_storage/Assets/delegate',{'id':'file','action':'read','seconds':120},tenant_other)[1]['capability']
            assert post('/_storage/Assets/read',{'id':'file'},delegated)[1]['hex'] == 'ff'
            delegated_link = post('/_storage/Assets/link_issue',{'id':'file','seconds':120},delegated)[1]['url']
            assert get(delegated_link,delegated)[1]['hex'] == 'ff'
            assert get(delegated_link,tenant_other)[0] == 403
            child = post('/_storage/Assets/delegate',{'id':'file','action':'read','seconds':60},delegated)[1]['capability']
            assert post('/_storage/Assets/read',{'id':'file'},child)[1]['hex'] == 'ff'
            assert post('/_storage/Assets/read',{'id':'interrupted'},child)[0] == 403
            assert post('/_storage/Assets/part',{'id':'file','offset':1,'hex':'00'},delegated)[0] == 403
            assert post('/_storage/Assets/cache_get',{'key':'permission'},delegated)[0] == 403
            assert post('/_storage/Assets/delegate',{'id':'file','action':'write','seconds':120},delegated)[0] == 403
            assert post('/ral/capability/revoke',{'capability':delegated},tenant_other)[0] == 200
            assert get(delegated_link,delegated)[0] == 401
            assert get(delegated_link,tenant_other)[0] == 403
            assert post('/_storage/Assets/read',{'id':'file'},delegated)[0] == 401
            assert post('/_storage/Assets/read',{'id':'file'},child)[0] == 401
            challenge = post('/ral/challenge', {}, token)[1]['challenge']
            session = post('/ral/session', {'challenge':challenge}, token)[1]['session']
            assert post('/_storage/Assets/cache_put',
                        {'key':'permission','value':'cached','generation':0,'ttl':1,'stale':30},session)[0] == 200
            session_link = post('/_storage/Assets/link_issue',{'id':'file','seconds':120},session)[1]['url']
            assert get(session_link,session)[0] == 200
            expiring = post('/_storage/Assets/link_issue',{'id':'file','seconds':1},session)[1]['url']
            time.sleep(2)
            assert post('/_storage/Assets/cache_get',{'key':'permission'},session)[1]['state'] == 'stale'
            assert get(expiring,session)[0] == 403
            assert post('/ral/session/revoke-all',{},token)[0] == 200
            assert post('/_storage/Assets/cache_get',{'key':'permission'},session)[0] == 401
            assert get(session_link,session)[0] == 401
            assert get(session_link,token)[0] == 403
            raw = urllib.request.Request('http://' + address + '/_storage/Assets/replace-bytes/file/2',
                                         data=b'Z' * 32768,
                                         headers={'Authorization':'Bearer ' + token,
                                                  'Content-Type':'application/octet-stream'})
            with urllib.request.urlopen(raw,timeout=5) as response:
                replaced=json.load(response)
                assert replaced['version'] == 3 and replaced['size'] == 32768
            assert post('/_storage/Assets/range',
                        {'id':'file','start':32767,'end':32768},token)[1]['hex'] == '5a'
            outdated = urllib.request.Request('http://' + address + '/_storage/Assets/replace-bytes/file/2',
                                              data=b'x',headers={'Authorization':'Bearer '+token})
            try:
                urllib.request.urlopen(outdated,timeout=5)
                raise AssertionError('outdated binary CAS unexpectedly succeeded')
            except urllib.error.HTTPError as error:
                assert error.code == 409
        finally:
            server.terminate()
            server.wait(timeout=5)
        assert request('cache_put', {'key':'v','value':'old','ttl':1,'stale':30,'generation':0})['generation'] == 0
        assert request('cache_get', {'key':'v'})['value'] == 'old'
        # Distinct native processes compete through real SQLite BEGIN IMMEDIATE.
        with ThreadPoolExecutor(max_workers=8) as workers:
            claims = list(workers.map(lambda _:request('flight_claim',{'key':'stampede','seconds':30}),range(8)))
        assert sum(c['leader'] is True for c in claims) == 1, claims
        assert request('cache_invalidate', {})['generation'] == 1
        assert request('cache_get', {'key':'v'})['state'] == 'miss'
        assert 'storage_conflict' in request('cache_put',{'key':'v','value':'stale','ttl':60,'stale':0,'generation':0},ok=False)
        assert request('reserve', {'key':'account-1','amount':4})['state'] == 'reserved'
        assert request('reserve', {'key':'account-1','amount':4})['state'] == 'reserved'
        assert 'storage_conflict' in request('reserve', {'key':'account-1','amount':5},ok=False)
        assert request('return', {'key':'account-1'})['state'] == 'returned'
        assert request('return', {'key':'account-1'})['state'] == 'returned'
        assert 'storage_conflict' in request('consume', {'key':'account-1'},ok=False)
        assert request('begin',{'id':'aborted'})['version'] == 1
        assert request('part',{'id':'aborted','offset':0,'hex':'aabb'})['received'] == 2
        assert request('abort',{'id':'aborted'})['deleted'] is True
        assert request('quota',{})['reserved'] == 0
        assert not list((Path(str(db)+'.ral-objects')/'Assets'/'7').glob('aborted.*.stage'))
        assert request('delete',{'id':'file'})['deleted'] is True
        assert request('quota',{})['used'] == 0
        assert not list((Path(str(db)+'.ral-objects')/'Assets'/'7').glob('file.*.data'))
        def competing_upload(name):
            result = subprocess.run([str(binary),'call',str(db),'/_storage/Assets/begin',
                                     json.dumps({'id':name})],env=env,text=True,capture_output=True)
            return name,result
        with ThreadPoolExecutor(max_workers=3) as workers:
            attempts = list(workers.map(competing_upload,('parallel-1','parallel-2','parallel-3')))
        accepted = [name for name,result in attempts if result.returncode == 0]
        denied = [result for _,result in attempts if result.returncode != 0]
        assert len(accepted) == 2 and len(denied) == 1 and 'quota_exceeded' in denied[0].stderr, attempts
        assert request('quota',{})['reserved'] == 65536
        for name in accepted:
            assert request('abort',{'id':name})['deleted'] is True
        assert request('quota',{})['reserved'] == 0
        # Rotate credentials: old cache and signed links must not become permissions.
        auth.write_text(json.dumps({'credentials': [{'token':other,'subject':8}]}))
        auth.chmod(0o600)
        assert 'unauthorized' in request('cache_get',{'key':'v'},ok=False)
        assert 'unauthorized' in request('read',{'id':'file'},ok=False)
        print(json.dumps({'native':'passed','scenarios':['multipart-retry','process-recovery','quota','CAS','old-link','multi-tenant-same-subject','delegation-narrowing-and-revoke','stampede','generation','session-revocation-live','revoked-credential','secret-error-redaction']}))

if __name__ == '__main__':
    main()
