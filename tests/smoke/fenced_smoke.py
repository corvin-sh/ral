#!/usr/bin/env python3
"""Real etcd v3.5+ gateway/native SQLite integration; never starts a service.

Requires a disposable quorum-backed etcd v3.5+ cluster with a loopback JSON
v3 gateway and etcdctl pointed at that SAME cluster, plus RAL_ETCD_CLUSTER_ID.
The caller runs this after building examples/fenced-inventory.ral and installing
etcdctl; RAL_ETCD_ENDPOINT and ETCDCTL_ENDPOINTS must be preconfigured. Setting
RAL_ETCD_ALLOW_COMPACTION=1 opts into cluster-wide history compaction in the
isolated test cluster (NEVER against production). No mock backend is used.
"""
import json
import sqlite3
import os
from pathlib import Path
import secrets
import subprocess
import sys
import tempfile
import threading
import time


def main(app):
    for name in ('RAL_ETCD_ENDPOINT', 'ETCDCTL_ENDPOINTS', 'RAL_ETCD_CLUSTER_ID'):
        if not os.environ.get(name):
            raise RuntimeError(f'{name} required; no coordinator fallback')
    endpoints = [endpoint for endpoint in os.environ['ETCDCTL_ENDPOINTS'].split(',') if endpoint]
    if len(endpoints) != 3 or len(set(endpoints)) != 3:
        raise RuntimeError('three distinct etcdctl endpoints required')
    members = subprocess.run(['etcdctl', 'member', 'list', '--write-out=json'],
                             check=True, capture_output=True, text=True)
    roster = json.loads(members.stdout)['members']
    if len(roster) != 3 or any(not member.get('name') or member.get('isLearner') for member in roster):
        raise RuntimeError('three named voting etcd members required (not learners)')
    with tempfile.TemporaryDirectory(prefix='ral-real-etcd-') as root:
        db = str(Path(root, 'resource.db'))
        token = secrets.token_urlsafe(48)
        other_token = secrets.token_urlsafe(48)
        alien_tenant_token = secrets.token_urlsafe(48)
        permitted_role_token = secrets.token_urlsafe(48)
        forbidden_role_token = secrets.token_urlsafe(48)
        auth = Path(root, 'auth.json')
        auth.write_text(json.dumps({'credentials': [
            {'token': token, 'subject': 1, 'tenant': 1, 'role': 0},
            {'token': other_token, 'subject': 2, 'tenant': 1, 'role': 0},
            {'token': alien_tenant_token, 'subject': 1, 'tenant': 2, 'role': 0},
            {'token': permitted_role_token, 'subject': 1, 'tenant': 1, 'role': 4},
            {'token': forbidden_role_token, 'subject': 1, 'tenant': 1, 'role': 7}]}))
        auth.chmod(0o600)
        env = dict(os.environ, RAL_AUTH_FILE=str(auth), RAL_AUTH_TOKEN=token,
                   RAL_COORD_EPOCH=secrets.token_hex(16),
                   RAL_ETCD_NAMESPACE='ral_test_' + secrets.token_hex(12),
                   RAL_COORD_AUTH_SUBJECT='1',
                   RAL_COORD_SEMAPHORE_CAPACITY='1', RAL_COORD_BARRIER_SIZE='1')
        subprocess.run([app, 'init', db], env=env, check=True, capture_output=True)

        def request(op, *, environment=None, database=None, **data):
            result = subprocess.run([app, 'coord', db if database is None else database,
                                     'InventoryLeader', json.dumps(dict(op=op, **data))],
                                    env=env if environment is None else environment,
                                    capture_output=True, text=True)
            if result.returncode:
                raise AssertionError(f'{op}: {result.stderr}')
            return json.loads(result.stdout)

        def call(path, args, accepted=True, *, environment=None, database=None):
            result = subprocess.run([app, 'call', db if database is None else database, path, json.dumps(args)],
                                    env=env if environment is None else environment,
                                    capture_output=True, text=True)
            if (result.returncode == 0) != accepted:
                raise AssertionError((path, result.stdout, result.stderr))
            return json.loads(result.stdout) if accepted else result.stderr

        call('/Inventory/1', {'owner_id': 1, 'tenant_id': 1, 'stock': 10, 'reserved': 0})
        other = dict(env, RAL_AUTH_TOKEN=other_token)
        denied = subprocess.run([app, 'coord', db, 'InventoryLeader',
                                 json.dumps({'op': 'acquire', 'ttl': 5})],
                                env=other, capture_output=True, text=True)
        assert denied.returncode != 0, (denied.stdout, denied.stderr)
        wrong_role = dict(env, RAL_AUTH_TOKEN=forbidden_role_token)
        denied_role = subprocess.run([app, 'coord', db, 'InventoryLeader',
                                      json.dumps({'op': 'acquire', 'ttl': 5})],
                                     env=wrong_role, capture_output=True, text=True)
        assert denied_role.returncode != 0 and 'forbidden' in denied_role.stderr, denied_role.stderr
        alien = dict(env, RAL_AUTH_TOKEN=alien_tenant_token)
        alien_lease = request('acquire', ttl=5, environment=alien)['lease']
        assert alien_lease and f'/2/1/' in alien_lease['key']
        assert 'forbidden' in call('/Inventory/1/reserve',
                                   {'fence': alien_lease, 'args': {'key': 'alien', 'args': {'q': 1}}},
                                   False, environment=alien)
        request('release', lease=alien_lease, environment=alien)
        lease_a = request('acquire', ttl=5)['lease']
        assert lease_a is not None
        assert request('acquire', ttl=5)['lease'] is None
        assert request('renew', lease=lease_a)['ttl'] > 0
        args_a = {'fence': lease_a, 'args': {'key': 'a', 'args': {'q': 1}}}
        assert 'forbidden' in call('/Inventory/1/reserve',
                                   {'fence': lease_a, 'args': {'key': 'wrong-role', 'args': {'q': 1}}},
                                   False, environment=wrong_role)
        assert call('/Inventory/1/reserve', args_a)['reserved'] == 1
        assert call('/Inventory/1/reserve', args_a)['reserved'] == 1  # authorized historical replay
        assert 'forbidden' in call('/Inventory/1/reserve', args_a, False,
                                   environment=wrong_role)  # no historical disclosure
        wrong_cluster = json.loads(json.dumps(args_a))
        wrong_cluster['fence']['cluster'] = 0
        assert 'fence_rejected' in call('/Inventory/1/reserve', wrong_cluster, False)
        # A partition is an explicit UNKNOWN, not a successful lease renewal.
        partitioned = dict(env, RAL_ETCD_ENDPOINT='http://127.0.0.1:1')
        assert 'coordinator' in subprocess.run(
            [app, 'coord', db, 'InventoryLeader', json.dumps({'op': 'renew', 'lease': lease_a})],
            env=partitioned, capture_output=True, text=True).stderr.lower()
        deadline = time.monotonic() + 20
        lease_b = None
        while lease_b is None and time.monotonic() < deadline:
            time.sleep(0.5)
            lease_b = request('acquire', ttl=5)['lease']
        assert lease_b and lease_b['revision'] > lease_a['revision']
        args_b = {'fence': lease_b, 'args': {'key': 'b', 'args': {'q': 1}}}
        assert call('/Inventory/1/reserve', args_b)['reserved'] == 2
        # This assertion is resource-side: old token fails even if client lies.
        assert 'fence_rejected' in call('/Inventory/1/reserve',
                                        {'fence': lease_a, 'args': {'key': 'old', 'args': {'q': 1}}}, False)
        assert 'fence_rejected' in call('/Inventory/1/reserve', args_a, False)
        assert request('release', lease=lease_b) == {'released': True}
        with sqlite3.connect(db) as connection:
            assert connection.execute('SELECT stock, reserved FROM Inventory WHERE id=1').fetchone() == (8, 2)
        assert request('state_cas', revision=0, value='one')['revision'] > 0
        initial = request('state_read')['state']
        assert initial[1] == 'one'
        permitted_role = dict(env, RAL_AUTH_TOKEN=permitted_role_token)
        assert request('state_read', environment=permitted_role)['state'] == initial
        delegated = subprocess.run([app, 'coord-delegate', db, 'InventoryLeader', 'read', '120'],
                                   env=env, capture_output=True, text=True, check=True)
        capability = json.loads(delegated.stdout)['capability']
        delegate_env = dict(env, RAL_AUTH_TOKEN=capability)
        assert request('state_read', environment=delegate_env)['state'] == initial
        read_only = subprocess.run([app, 'coord', db, 'InventoryLeader',
                                    json.dumps({'op': 'state_cas', 'revision': 0, 'value': 'forbidden'})],
                                   env=delegate_env, capture_output=True, text=True)
        assert read_only.returncode != 0 and 'forbidden' in read_only.stderr
        call('/ral/capability/revoke', {'capability': capability})
        revoked = subprocess.run([app, 'coord', db, 'InventoryLeader', json.dumps({'op': 'state_read'})],
                                 env=delegate_env, capture_output=True, text=True)
        assert revoked.returncode != 0
        assert request('state_cas', revision=0, value='wrong')['revision'] is None
        assert request('state_cas', revision=initial[0], value='two')['revision'] > initial[0]
        observed = []
        watcher = threading.Thread(target=lambda: observed.append(request('watch', revision=initial[0] + 1)))
        watcher.start()
        time.sleep(0.2)
        request('state_cas', revision=request('state_read')['state'][0], value='three')
        watcher.join(5)
        assert not watcher.is_alive() and observed and observed[0]['events']
        slot = request('semaphore_acquire', capacity=1, ttl=5)['lease']
        assert slot and request('semaphore_acquire', capacity=1, ttl=5)['lease'] is None
        request('release', lease=slot)
        arrival = request('barrier_arrive', group='group', participant='one', size=1, ttl=5)
        assert arrival['observed_ready']
        request('release', lease=arrival['lease'])
        if os.environ.get('RAL_ETCD_ALLOW_COMPACTION') == '1':
            revision = request('state_read')['state'][0]
            subprocess.run(['etcdctl', 'compact', str(revision)], env=env, check=True,
                           capture_output=True)
            # The compaction boundary's current value remains watchable.
            # Request an earlier version whose history has actually been removed.
            assert initial[0] < revision
            stale = subprocess.run([app, 'coord', db, 'InventoryLeader',
                                    json.dumps({'op': 'watch', 'revision': initial[0]})],
                                   env=env, capture_output=True, text=True)
            assert stale.returncode != 0, (stale.stdout, stale.stderr)
        # The SQLite history restores into a new generation, while the etcd
        # cluster is deliberately NOT rolled back. Old live tokens must not
        # address the restored resource or coordination namespace.
        old_generation_lease = request('acquire', ttl=30)['lease']
        restored = str(Path(root, 'restored.db'))
        generation = secrets.token_hex(20)
        subprocess.run([app, 'restore', db, restored, generation], env=env,
                       check=True, capture_output=True, text=True)
        restored_env = dict(env, RAL_HISTORY_GENERATION=generation)
        missing_generation = subprocess.run([app, 'coord', restored, 'InventoryLeader',
                                             json.dumps({'op': 'state_read'})],
                                            env=env, capture_output=True, text=True)
        assert missing_generation.returncode != 0 and 'history_required' in missing_generation.stderr
        old_capability = subprocess.run([app, 'coord', restored, 'InventoryLeader',
                                         json.dumps({'op': 'state_read'})],
                                        env=dict(restored_env, RAL_AUTH_TOKEN=capability),
                                        capture_output=True, text=True)
        assert old_capability.returncode != 0
        replay = {'fence': old_generation_lease, 'args': {'key': 'restore-old', 'args': {'q': 1}}}
        assert 'fence_rejected' in call('/Inventory/1/reserve', replay, False,
                                        environment=restored_env, database=restored)
        fresh = request('acquire', ttl=30, environment=restored_env, database=restored)['lease']
        assert fresh and fresh['key'] != old_generation_lease['key']
        updated = call('/Inventory/1/reserve',
                       {'fence': fresh, 'args': {'key': 'restore-new', 'args': {'q': 1}}},
                       environment=restored_env, database=restored)
        assert updated['reserved'] == 3
        assert request('state_read', environment=restored_env, database=restored)['state'] is None
        assert request('state_read')['state'][1] == 'three'
        request('release', lease=fresh, environment=restored_env, database=restored)
        request('release', lease=old_generation_lease)
        print('REAL etcd gateway + SQLite scenarios exercised (no abstract refinement claimed)')


if __name__ == '__main__':
    if len(sys.argv) != 2:
        raise SystemExit('usage: python3 tests/smoke/fenced_smoke.py ABSOLUTE_NATIVE_APP')
    main(sys.argv[1])
