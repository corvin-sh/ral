"""Finite imported coordination-client evidence, not an etcd/SQLite implementation.

The oracle is an independent transcription of runtime/src/coordination.rs using
ordinary integers, byte slicing and parsed observations. Observed native outputs
feed subsequent chain inputs; authentic external responses and atomic resource
transactions remain explicit premises. UNKNOWN never means rollback or success.
"""
from __future__ import annotations

from copy import deepcopy
from pathlib import Path
import re

from bootstrap_support.evidence import digest, save, command_timeout
from proofs.native_build import stage_native_modules
from proofs.storage_checks import _compact, _equal, _load_json, _facts, _facts_wire
from proofs.value_checks import BUDGET_MODES, _pair, _natural, _sequence

OPERATIONS = ("acquire", "grantResponse", "acquireResponse", "owner", "ownerResponse",
              "renew", "renewResponse", "release", "releaseResponse", "revokeResponse",
              "stateRead", "stateReadResponse", "stateCAS", "stateCASResponse",
              "semaphore", "semaphoreResponse", "barrier", "barrierAcquireResponse",
              "barrierResponse", "watch", "watchResponse", "resource", "resourceResponse")
CLIENTS = OPERATIONS + ("fence",)
KINDS = ("denied", "invalid", "unknown", "lost", "clusterChanged", "gap", "conflict",
         "grant", "acquireTxn", "acquired", "ownerRead", "ownerObserved", "keepalive",
         "renewed", "releaseTxn", "revoke", "released", "stateRange", "stateAbsent",
         "stateValue", "stateVersionCAS", "stateModCAS", "stateWritten", "semaphoreSlot",
         "semaphoreFull", "barrierAcquire", "barrierRange", "barrierObserved", "watchCreate",
         "watchNextFrame", "watchEvents", "resourcePrepared", "resourceCommitted", "resourceRolledBack")


def signed_id(value):
    """Injective signed representation: unlike revisions, negative IDs are valid."""
    return 2 * value if value >= 0 else -2 * value - 1


def baseline():
    return {"numbers": [22, 10, 0, 10, 22, 2, 5, 0, 1, 12, 0, 1, 22, 22, 5, 0,
                        2, 10, 22, 0, 0, 1, 1, 0, 1, 0, 10, 0, 0, 0, 2, 12, 0, 0,
                        10, 1, 1, 2, 2, 12],
            "texts": [list(x) for x in (b"cluster", b"cluster", b"cluster", b"/ral/ns/C/e/g/0/1/",
                      b"/ral/ns/C/e/g/0/1/leader", b"/ral/ns/C/e/g/0/1/leader", b"cluster",
                      b"epoch", b"epoch", b"next", b"group", b"participant", b"old",
                      b'[{"kv":{"mod_revision":"12"}}]')]}


def result(kind, numbers=(), texts=()):
    return {"kind": kind, "numbers": list(numbers), "texts": deepcopy(list(texts))}


def allowed(facts):
    def row_ok(row):
        return row["requester"] == row["owner"] and row["exists"] and row["policy"]
    return (facts["session"] and row_ok(facts["row"]) and len(facts["history"]) <= 16
            and all(facts["history"]) and all(row_ok(row) for row in facts["sources"]))


def oracle(row):
    """No Lean AST, interpreter result, or emitted Rust is consulted here."""
    op, obs = row["client"], row["input"]
    if op != "fence" and not allowed(row["facts"]):
        return result("denied")
    n, t = obs["numbers"], obs["texts"]
    if op != "fence" and (len(n) != 40 or len(t) != 14):
        return result("invalid")
    # Standalone fence has the total lookup semantics of its certified interface.
    n = list(n) + [0] * max(0, 40 - len(n))
    t = list(t) + [[] for _ in range(max(0, 14 - len(t)))]

    def header():
        if n[8] != 1:
            return "unknown"
        return None if t[0] == t[2] else "clusterChanged"

    def lease_valid():
        return t[0] == t[1] and t[4][:len(t[3])] == t[3] and n[0] != 0 and n[2] == 0 and n[1] > 0

    def owner(second=False):
        if not lease_valid():
            return "lost"
        status, revision, lease = (16, 17, 18) if second else (5, 3, 4)
        if n[status] == 0:
            return "unknown"
        if n[status] == 3:
            return "clusterChanged"
        return None if n[status] == 2 and n[revision] == n[1] and n[lease] == n[0] else "lost"

    def transaction():
        error = header()
        if error:
            return error
        return "success" if n[11] == 1 else "conflict" if n[11] == 0 else "unknown"

    def fence():
        return t[0] == t[6] and t[7] == t[8] and n[34] <= n[1]

    ttl_valid = n[7] == 0 and 5 <= n[6] <= 3600
    size_valid = n[21] == n[22] and 1 <= n[21] <= 256
    if op == "fence":
        return result("resourcePrepared", [n[1]], [t[0], t[7], t[9]]) if fence() else result("lost")
    if op == "acquire":
        return result("grant", [n[6]], [t[5]]) if ttl_valid else result("invalid")
    if op == "grantResponse":
        error = header()
        return result(error or "unknown") if error or n[12] == 0 else result("acquireTxn", [n[12], 0], [t[4]])
    if op in ("acquireResponse", "semaphoreResponse", "barrierAcquireResponse", "releaseResponse", "stateCASResponse"):
        status = transaction()
        if status not in ("success", "conflict"):
            return result(status)
        if status == "conflict":
            if op in ("barrierAcquireResponse", "releaseResponse"):
                return result("lost")
            payload = [n[12]] if op == "acquireResponse" else [n[23] + 1, n[12]] if op == "semaphoreResponse" else []
            return result("conflict", payload)
        if op == "releaseResponse":
            return result("revoke", [n[0]])
        if op == "stateCASResponse":
            return result("stateWritten", [n[9], n[10]])
        if op == "barrierAcquireResponse":
            return result("barrierRange", [n[12], n[9], n[10]], [t[0], t[4], t[3], t[10]])
        return result("acquired", [n[12], n[9], n[10]], [t[0], t[4]])
    if op == "owner":
        return result("ownerRead", [], [t[4]]) if lease_valid() else result("lost")
    if op in ("ownerResponse", "renew", "release", "renewResponse"):
        if op in ("renew", "release") and len(t[4]) > 768:
            return result("lost")
        error = owner()
        if error:
            return result(error)
        if op == "ownerResponse":
            return result("ownerObserved", n[:3], [t[1], t[4]])
        if op == "renew":
            return result("keepalive", [n[0]])
        if op == "release":
            return result("releaseTxn", [n[1]], [t[4]])
        error = header()
        if error:
            return result(error)
        if n[13] != n[0] or n[15] != 0 or n[14] <= 0:
            return result("lost")
        error = owner(True)
        return result(error) if error else result("renewed", [n[14]])
    if op == "revokeResponse":
        return result("unknown" if n[36] != 1 else header() or "released")
    if op == "stateRead":
        return result("stateRange", [], [t[3]])
    if op == "stateReadResponse":
        error = header()
        if error:
            return result(error)
        if n[38] == 1:
            return result("stateAbsent")
        return result("stateValue", [n[39], n[10]], [t[9]]) if n[38] == 2 else result("unknown")
    if op == "stateCAS":
        if n[20] or len(t[9]) > 4096:
            return result("invalid")
        return result("stateVersionCAS" if n[19] == 0 else "stateModCAS", [n[19]], [t[3], t[9]])
    if op == "semaphore":
        if not size_valid or not ttl_valid:
            return result("invalid")
        return result("semaphoreFull") if n[23] >= n[21] else result("semaphoreSlot", [n[23], n[6]], [t[3]])
    if op == "barrier":
        def part(value):
            return 1 <= len(value) <= 64 and all(48 <= b <= 57 or 65 <= b <= 90 or 97 <= b <= 122 or b == 95 for b in value)
        if not size_valid or not part(t[10]) or not part(t[11]) or not ttl_valid:
            return result("invalid")
        return result("barrierAcquire", [n[6]], [t[3], t[10], t[11]])
    if op == "barrierResponse":
        error = header()
        return result(error) if error else result("barrierObserved", [int(n[25] == 0 and n[24] == n[21]), *n[:3]], [t[1], t[4]])
    if op == "watch":
        return result("watchCreate", [n[26]], [t[3]]) if n[27] == 0 and n[26] > 0 else result("invalid")
    if op == "watchResponse":
        if n[28] or n[29]:
            return result("gap")
        if n[8] == 2:
            return result("unknown")
        if n[8] != 1:
            return result("gap")
        if t[0] != t[2]:
            return result("clusterChanged")
        if n[30] == 2:
            return result("watchEvents", [n[31]], [t[13]]) if n[32] == 0 and n[31] >= n[26] else result("gap")
        return result("watchNextFrame" if n[30] == 0 and n[33] == 0 else "gap")
    if op in ("resource", "resourceResponse"):
        if t[4] != t[5]:
            return result("lost")
        error = owner()
        if error:
            return result(error)
        if n[35] not in (0, 1):
            return result("unknown")
        if n[35] == 1 and not fence():
            return result("lost")
        if op == "resourceResponse" and n[37] != 2:
            return result("resourceRolledBack" if n[37] == 1 else "unknown")
        return result("resourcePrepared" if op == "resource" else "resourceCommitted", [n[1]], [t[0], t[7], t[9]])
    raise ValueError("unknown coordination operation: " + op)


def _numbers(values):
    return _sequence([_natural(value) for value in values])


def _core_wire(obs):
    return _pair(_numbers(obs["numbers"]), _sequence([_numbers(text) for text in obs["texts"]]))


def _input_wire(row):
    core = _core_wire(row["input"])
    return core if row["client"] == "fence" else _pair(_facts_wire(row["facts"]), core)


def _result_wire(value):
    return _pair(_natural(KINDS.index(value["kind"])),
                 _pair(_numbers(value["numbers"]), _sequence([_numbers(text) for text in value["texts"]])))


def _decode_number(value):
    if value == ["left", "unit"]:
        return 0
    if not isinstance(value, list) or len(value) != 2 or value[0] != "right":
        raise ValueError("invalid canonical binary number")
    node, shift, total = value[1], 0, 0
    while node != ["roll", ["left", "unit"]]:
        if node[0] != "roll" or node[1][0] != "right" or node[1][1][0] != "pair":
            raise ValueError("invalid positive binary spine")
        digit, node = node[1][1][1:]
        if digit not in (["left", "unit"], ["right", "unit"]):
            raise ValueError("invalid binary digit")
        total += int(digit[0] == "left") << shift
        shift += 1
    return total + (1 << shift)


def _decode_sequence(value):
    values = []
    while value != ["roll", ["left", "unit"]]:
        if value[0] != "roll" or value[1][0] != "right" or value[1][1][0] != "pair":
            raise ValueError("invalid sequence spine")
        item, value = value[1][1][1:]
        values.append(item)
    return values


def _decode_result(value):
    if value[0] != "pair" or value[2][0] != "pair":
        raise ValueError("invalid outcome product")
    tag = _decode_number(value[1])
    if tag >= len(KINDS):
        raise ValueError("invalid outcome kind")
    return result(KINDS[tag], [_decode_number(n) for n in _decode_sequence(value[2][1])],
                  [[_decode_number(n) for n in _decode_sequence(text)] for text in _decode_sequence(value[2][2])])


def fixtures():
    """Complete preallocated cases, including actual-output-dependent chains."""
    rows = []

    def add(name, client, numbers=None, texts=None, facts=None, bindings=(), chain=None, requires=()):
        obs = baseline()
        for index, value in (numbers or {}).items():
            obs["numbers"][index] = value
        for index, value in (texts or {}).items():
            obs["texts"][index] = list(value)
        row = {"name": name, "client": client, "input": obs,
               "facts": deepcopy(_facts() if facts is None else facts), "bindings": list(bindings),
               "requires": list(requires)}
        if chain:
            row["chain"] = chain
        rows.append(row)
        return row

    for op in CLIENTS:
        add("success_" + op, op)
    mutations = {
        "acquire": {6: (0, 4, 5, 3600, 3601), 7: (1,)},
        "grantResponse": {8: (0,), 12: (0, signed_id(-1), signed_id(-(2**63)))},
        "acquireResponse": {8: (0,), 9: (0, 2**63 - 1), 10: (1,), 11: (0, 2)},
        "owner": {0: (0,), 1: (0,), 2: (1,)},
        "ownerResponse": {5: (0, 1, 3), 3: (9, 11), 4: (0, 24)},
        "renew": {5: (0, 1, 3)},
        "renewResponse": {5: (0, 1, 3), 8: (0,), 13: (0, 24), 14: (0, 1, 3600),
                          15: (1,), 16: (0, 1, 3), 17: (9, 11), 18: (0, 24)},
        "release": {5: (0, 1), 3: (11,)},
        "releaseResponse": {8: (0,), 11: (0, 2)},
        "revokeResponse": {8: (0,), 36: (0,)},
        "stateReadResponse": {8: (0,), 38: (0, 1), 39: (0, 2**63 - 1)},
        "stateCAS": {19: (0, 1, 2**63 - 1), 20: (1,)},
        "stateCASResponse": {8: (0,), 11: (0, 2)},
        "semaphore": {21: (0, 2, 257), 22: (0, 2), 23: (1, 256), 6: (4, 3601)},
        "semaphoreResponse": {8: (0,), 11: (0, 2)},
        "barrier": {21: (0, 2, 257), 22: (0,), 6: (4, 3601)},
        "barrierAcquireResponse": {8: (0,), 11: (0, 2)},
        "barrierResponse": {8: (0,), 24: (0, 1, 2, 2**63 - 1), 25: (1,)},
        "watch": {26: (0, 1, 2**63 - 1), 27: (1,)},
        "watchResponse": {8: (0, 2), 28: (1,), 29: (1,), 30: (0, 1), 31: (9, 10, 2**63 - 1), 32: (1,)},
        "resource": {5: (0, 1, 3), 34: (0, 9, 10, 11, 2**63 - 1), 35: (0, 2)},
        "resourceResponse": {5: (0, 1), 35: (2,), 37: (0, 1)},
        "fence": {34: (0, 9, 10, 11, 2**63 - 1)},
    }
    for op, slots in mutations.items():
        for slot, values in slots.items():
            for value in values:
                add(f"{op}_n{slot}_{value}", op, {slot: value})
    for op in ("ownerResponse", "renewResponse", "release", "resource"):
        for identity in (-1, -7, -(2**63), 2**63 - 1):
            encoded = signed_id(identity)
            add(f"{op}_signed_id_{identity}", op, {0: encoded, 4: encoded, 13: encoded, 18: encoded})
    for size in (0, 1, 4096, 4097):
        add("CAS_bytes_" + str(size), "stateCAS", texts={9: b"x" * size})
    for size in (0, 1, 64, 65):
        for slot in (10, 11):
            add(f"barrier_part_{slot}_{size}", "barrier", texts={slot: b"a" * size})
    for byte in (0, 47, 48, 57, 58, 64, 65, 90, 91, 95, 96, 97, 122, 123, 255, 256):
        add("barrier_byte_" + str(byte), "barrier", texts={10: [byte]})
    for op in ("renew", "release"):
        for length in (768, 769):
            prefix = bytes(baseline()["texts"][3])
            add(f"{op}_key_{length}", op, texts={4: prefix + b"x" * (length - len(prefix))})
    for size in (0, 1, 256, 257):
        add("semaphore_capacity_" + str(size), "semaphore", {21: size, 22: size, 23: max(0, size - 1)})
    add("watch_second_empty_frame", "watchResponse", {30: 0, 33: 1})
    for op, fields in (("owner", (1, 4)), ("renewResponse", (2,)),
                       ("resource", (4, 6, 8)), ("fence", (6, 8))):
        for field in fields:
            original = baseline()["texts"][field]
            for change, value in (("empty", []), ("suffix", original + [0]),
                                  ("first", [0] + original[1:])):
                add(f"{op}_text_{field}_{change}", op, texts={field: value})
    for op in OPERATIONS:
        denied = _facts()
        denied["session"] = False
        add(op + "_revoked", op, facts=denied)
    for name, modify in (
        ("wrong_role", lambda f: f["row"].update(policy=False)),
        ("missing_row", lambda f: f["row"].update(exists=False)),
        ("wrong_owner", lambda f: f["row"].update(owner=[9, 2])),
        ("wrong_tenant", lambda f: f["row"].update(owner=[1, 9])),
        ("revoked_ancestor", lambda f: f.update(history=[True, False])),
        ("history_16", lambda f: f.update(history=[True] * 16)),
        ("history_17", lambda f: f.update(history=[True] * 17)),
        ("source_missing", lambda f: f["sources"][1].update(exists=False)),
        ("source_revoked", lambda f: f["sources"][1].update(policy=False)),
    ):
        facts = _facts()
        modify(facts)
        add("authority_" + name, "resource", facts=facts)
    for op in ("renewResponse", "resourceResponse", "stateCAS"):
        row = add(op + "_missing_schema_fields", op)
        row["input"] = {"numbers": [], "texts": []}

    # Binding entries are (destination-vector, destination-slot, preceding case,
    # result-vector, result-slot). The executor reads ACTUAL successful native
    # outputs, not the oracle or prewritten expected states, to realize each edge.
    def lease_bind(source):
        return [("numbers", 0, source, "numbers", 0), ("numbers", 1, source, "numbers", 1),
                ("numbers", 2, source, "numbers", 2), ("numbers", 3, source, "numbers", 1),
                ("numbers", 4, source, "numbers", 0), ("numbers", 13, source, "numbers", 0),
                ("numbers", 17, source, "numbers", 1), ("numbers", 18, source, "numbers", 0),
                ("texts", 1, source, "texts", 0), ("texts", 4, source, "texts", 1)]

    for suffix, lease_id in (("positive", 11), ("negative", -7)):
        chain = "lease_resource_" + suffix
        def step(name, op, numbers=None, texts=None, bindings=(), requires=()):
            return add(chain + "_" + name, op, numbers, texts, bindings=bindings, chain=chain, requires=requires)
        grant = step("grant", "acquire")["name"]
        proposal = step("grant_reply", "grantResponse", {12: signed_id(lease_id)},
                        bindings=[("numbers", 6, grant, "numbers", 0)])["name"]
        acquired = step("acquired", "acquireResponse",
                        bindings=[("numbers", 12, proposal, "numbers", 0)])["name"]
        step("owner", "ownerResponse", bindings=lease_bind(acquired))
        step("renewed", "renewResponse", bindings=lease_bind(acquired))
        step("prepare_old", "resource", {34: 0}, bindings=lease_bind(acquired))
        committed = step("commit_old", "resourceResponse", {34: 0},
                         bindings=lease_bind(acquired), requires=[(chain + "_prepare_old", "resourcePrepared")])["name"]
        newer = step("new_holder", "acquireResponse", {12: signed_id(lease_id + 1), 9: 20})["name"]
        new_bind = lease_bind(newer) + [("numbers", 34, committed, "numbers", 0)]
        prepared = step("prepare_newer", "resource", bindings=new_bind)["name"]
        newest = step("commit_newer", "resourceResponse", bindings=new_bind,
                      requires=[(prepared, "resourcePrepared")])["name"]
        step("old_fence_rejected", "fence",
             bindings=[("numbers", 1, acquired, "numbers", 1), ("numbers", 34, newest, "numbers", 0)])
        step("old_owner_lost", "ownerResponse",
             bindings=lease_bind(acquired) + [("numbers", 3, newer, "numbers", 1),
                                             ("numbers", 4, newer, "numbers", 0)])
        current = lease_bind(newer) + [("numbers", 34, newest, "numbers", 0)]
        pending = step("prepare_pending", "resource", texts={9: b"uncertain"}, bindings=current)["name"]
        step("unknown_commit", "resourceResponse", {37: 0}, {9: b"uncertain"},
             bindings=current, requires=[(pending, "resourcePrepared")])
        step("changed_cluster", "resource", texts={6: b"other-cluster"}, bindings=current)
        step("changed_epoch", "resource", texts={8: b"other-epoch"}, bindings=current)
        step("expired_holder", "renewResponse", {16: 1}, bindings=current)
        # The known limitation: owner observation was live, then the holder
        # expired while SQLite paused. A matching committed response remains
        # admissible; this is not evidence of lease/effect atomicity.
        paused = step("prepare_before_expiry", "resource", texts={9: b"late"}, bindings=current)["name"]
        step("commit_after_expiry", "resourceResponse", texts={9: b"late"}, bindings=current,
             requires=[(paused, "resourcePrepared")])
        step("release_CREATE", "release", bindings=lease_bind(newer))
        step("delete_then_revoke", "releaseResponse", bindings=lease_bind(newer))
        step("revoke_unknown", "revokeResponse", {36: 0})
    chain = "state_watch"
    cas = add("state_chain_prepare", "stateCAS", chain=chain)["name"]
    written = add("state_chain_written", "stateCASResponse", chain=chain,
                  requires=[(cas, "stateVersionCAS")])["name"]
    add("state_chain_read", "stateReadResponse", chain=chain,
        bindings=[("numbers", 39, written, "numbers", 0)])
    add("state_chain_replace", "stateCAS", chain=chain,
        bindings=[("numbers", 19, written, "numbers", 0)])
    add("state_chain_conflict", "stateCASResponse", {11: 0}, chain=chain)
    created = add("watch_chain_created", "watchResponse", {30: 0}, chain=chain)["name"]
    event = add("watch_chain_event", "watchResponse", {33: 1}, chain=chain,
                bindings=[("numbers", 26, written, "numbers", 0)],
                requires=[(created, "watchNextFrame")])["name"]
    add("watch_chain_resume", "watch", chain=chain,
        bindings=[("numbers", 26, event, "numbers", 0)])
    add("watch_chain_compaction", "watchResponse", {29: 1}, chain=chain,
        bindings=[("numbers", 26, event, "numbers", 0)])
    chain = "semaphore_scan"
    conflict = add("semaphore_chain_conflict", "semaphoreResponse", {11: 0}, chain=chain)["name"]
    add("semaphore_chain_full", "semaphore", chain=chain,
        bindings=[("numbers", 23, conflict, "numbers", 0)])
    add("semaphore_chain_next", "semaphore", {21: 2, 22: 2}, chain=chain,
        bindings=[("numbers", 23, conflict, "numbers", 0)])
    chain = "barrier_observation"
    arrived = add("barrier_chain_acquired", "barrierAcquireResponse", chain=chain)["name"]
    ready = add("barrier_chain_ready", "barrierResponse", chain=chain,
                bindings=lease_bind(arrived))["name"]
    add("barrier_chain_release", "release", chain=chain,
        bindings=[("numbers", 0, ready, "numbers", 1), ("numbers", 1, ready, "numbers", 2),
                  ("numbers", 2, ready, "numbers", 3), ("numbers", 3, ready, "numbers", 2),
                  ("numbers", 4, ready, "numbers", 1), ("texts", 1, ready, "texts", 0),
                  ("texts", 4, ready, "texts", 1)])
    add("barrier_chain_duplicate", "barrierAcquireResponse", {11: 0}, chain=chain)
    return rows


def check_coordination(root, output, lean, environment, manifest, execute, require):
    """Existing check_* callback contract; no commands run at import time."""
    root, output = Path(root).resolve(), Path(output).resolve()
    directory = output / "coordination"
    corpus = directory / "corpus"
    corpus.mkdir(parents=True)
    target = corpus / "target"
    rows = fixtures()
    report = {
        "sources": {}, "artifacts": {}, "receipts": {}, "programs": [],
        "fixture_count": len(rows), "planned_case_count": len(rows) * len(BUDGET_MODES),
        "passed_case_count": 0, "completed": False, "chains": [],
        "scope": "finite imported P0 coordination decisions and observed-output protocol chains",
        "actual_external_services_executed": False,
        "cost_units": "exact CEK steps and cumulative logical cells, not physical memory or elapsed time",
        "remaining_premises": [
            "All observation slots are complete, authentic, current parsed responses bound to their prepared requests.",
            "Operator-authenticated gateway, exact cluster/epoch/namespace/history identities, loopback/TLS policy, "
            "etcd linearizability, clocks and lease expiry are external premises, not proved by these fixtures.",
            "The current source role/action and live DomainAuthority facts are source-bound, not request-selected.",
            "A prepared request performs no I/O. A committed observation requires the matching atomic SQLite "
            "resource transaction to have committed the value and max revision together.",
            "UNKNOWN retains uncertainty and last-known state; it never means successful renewal, commit, or rollback.",
            "Lease validation and SQLite commit are split: expiry after owner-read may still precede an accepted "
            "commit when no newer fence has been committed. Both baseline counterexample and chain are retained.",
            "Chains consume actual validated native outcomes but their external response observations are fixtures; "
            "they do not simulate network execution or substitute for real_etcd_faults.py/fenced_smoke.py.",
            "Conditional Lean/C reference compiler, renderer/Rust/BigUint/Arc/JSON/toolchain boundary; finite agreement does not "
            "prove universal native refinement or service-wide resource bounds.",
        ],
        "required_existing_evidence": ["proofs/Coordination.lean", "tests/smoke/fenced_smoke.py", "real_etcd_faults.py",
                                       "runtime pause_after_lease_read_before_sqlite_commit counterexample"],
        "cases": [{"name": row["name"] + "_" + mode, "fixture": row["name"],
                   "client": row["client"], "mode": mode, "status": "pending"}
                  for row in rows for mode in BUDGET_MODES],
    }
    manifest["coordination_clients"] = report

    def checkpoint():
        save(directory / "results.json", report)

    def artifact(path):
        report["artifacts"][str(path.relative_to(output))] = digest(path.read_bytes())

    def compact_save(path, value):
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(_compact(value) + "\n", encoding="utf-8")
        artifact(path)

    def freeze(relative):
        data = (root / relative).read_bytes()
        report["sources"][relative] = digest(data)
        path = directory / "frozen" / relative
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
        artifact(path)
        return data

    def command(name, argv, timeout=None):
        timeout = command_timeout(manifest, timeout)
        report["active_command"] = name
        checkpoint()
        try:
            receipt = execute(name, argv, timeout=timeout)
            report["receipts"][name] = receipt
        finally:
            for path in sorted((output / "commands" / name).rglob("*")):
                if path.is_file():
                    artifact(path)
            checkpoint()
        require(receipt["returncode"] == 0, "coordination command failed: " + name)
        return receipt

    def json_command(name, argv):
        command(name, argv)
        value = _load_json((output / "commands" / name / "stdout").read_text())
        require(isinstance(value, dict), "coordination command omitted object: " + name)
        return value

    def perform():
        for relative in ("proofs/coordination_checks.py", "proofs/storage_checks.py",
                         "proofs/value_checks.py", "proofs/reference_build.py", "proofs/lean-toolchain",
                         "bootstrap_support/evidence.py",
                         "runtime/src/coordination.rs", "runtime/src/runtime_application.rs",
                         "runtime/src/security.rs", "src/codegen.rs", "src/verify.rs",
                         "examples/fenced-inventory.ral", "tests/smoke/fenced_smoke.py", "real_etcd_faults.py",
                         "Cargo.toml", "Cargo.lock", "runtime/Cargo.toml"):
            freeze(relative)
        freeze("proofs/native_build.py")
        (corpus / "rt.rs").write_bytes(freeze("proofs/native_runtime.rs"))
        (corpus / "runtime").mkdir(exist_ok=True)
        for name in ("Cargo.toml", "Cargo.lock", "runtime/Cargo.toml"):
            (corpus / name).write_bytes(freeze("proofs/native/" + name))
        pending, seen = ["Ral.CoordinationRun"], set()
        while pending:
            module = pending.pop()
            if module in seen:
                continue
            seen.add(module)
            data = freeze("proofs/" + module.replace(".", "/") + ".lean")
            source = output / (module.replace(".", "/") + ".lean")
            checkpoint()
            require(source.is_file() and source.read_bytes() == data,
                    "coordination compiled source mismatch: " + module)
            for imports in re.findall(r"^import\s+([^\n]+)", data.decode(), re.MULTILINE):
                pending.extend(name for name in imports.split()
                               if name.startswith("Ral.") or name == "Coordination")
        require("Coordination" in seen, "original Coordination baseline was not frozen")
        from proofs.reference_build import compile_reference
        report["reference_build"] = compile_reference(
            root, output, lean, "Ral.CoordinationRun", command, require, artifact)
        runner = report["reference_build"]["argv"]
        schemas, modules, dispatch = {}, [], []
        for index, client in enumerate(CLIENTS):
            emitted = json_command("coordination_emit_" + client, runner + ["--emit", client])
            require(emitted.get("status") == "compiled" and emitted.get("renderer_checked") is True,
                    "coordination renderer rejected " + client)
            schemas[client] = emitted["schema"]
            module = "client_" + str(index)
            (corpus / (module + ".rs")).write_text(emitted["program"])
            compact_save(corpus / (module + ".json"), emitted["schema"])
            artifact(corpus / (module + ".rs"))
            report["programs"].append({"client": client,
                "source_bytes": (corpus / (module + ".rs")).stat().st_size})
            modules.append((module, module + ".rs"))
            dispatch.append(f'        "{client}" => rt::run_cli_args({module}::entry, '
                            f'include_str!("{module}.json"), &args[1..]),')
        modules = stage_native_modules(corpus, modules, command, require, artifact, "coordination")
        (corpus / "main.rs").write_text('use ral_native_runtime as rt;\n' + '\n'.join(modules) +
            '\nfn main() {\n    let args: Vec<String> = std::env::args().skip(1).collect();\n' +
            '    if args.len() != 4 { std::process::exit(2); }\n    match args[0].as_str() {\n' +
            '\n'.join(dispatch) + '\n        _ => std::process::exit(2),\n    }\n}\n')
        for name in ("main.rs", "rt.rs", "Cargo.toml", "Cargo.lock", "runtime/Cargo.toml"):
            artifact(corpus / name)
        command("coordination_native_build", ["cargo", "build", "--jobs", "4", "--locked", "--offline", "--manifest-path",
                str(corpus / "Cargo.toml"), "--target-dir", str(target)], timeout=600)
        binary = target / "debug/ral-native"
        require(binary.is_file(), "coordination native executable missing")
        artifact(binary)
        observed, observations, chain_states = {}, {}, {}
        for index, planned in enumerate(rows):
            row = deepcopy(planned)
            client, name = row["client"], row["name"]
            report["active_fixture"] = name
            edges = []
            for source, kind in row["requires"]:
                require(source in observed and observed[source]["kind"] == kind,
                        "coordination observed predecessor mismatch: " + name)
                edges.append({"source": source, "required_kind": kind, "receipt": observations[source]})
            for target_vector, target_slot, source, vector, source_slot in row["bindings"]:
                require(source in observed, "coordination missing observed chain source: " + source)
                value = deepcopy(observed[source][vector][source_slot])
                row["input"][target_vector][target_slot] = value
                edges.append({"source": source, "source_path": [vector, source_slot],
                              "target_path": [target_vector, target_slot], "value": value,
                              "receipt": observations[source]})
            compact_save(directory / "realized" / (name + ".json"), row)
            schema, value = schemas[client], _input_wire(row)
            expected = oracle(row)
            expected_wire = _result_wire(expected)
            path = directory / "worlds" / (name + ".json")
            events = ["unit"] * (1 + index % 3)
            compact_save(path, {"memory": [[schema["store"][0], value]], "event": "Unit", "events": events})
            cost = json_command("coordination_cost_" + name, runner + ["--cost", client, str(path)])
            steps, cells = cost["steps"], cost["cells"]
            require(type(steps) is int and type(cells) is int and steps > 0 and cells > 0,
                    "coordination invalid positive costs: " + name)
            budgets = (("exact", steps, cells), ("spare", steps + 17, cells + 19),
                       ("short_steps", steps - 1, cells), ("short_cells", steps, cells - 1))
            budget_path = directory / "worlds" / (name + "-budgets.json")
            compact_save(budget_path, [[s, c] for _, s, c in budgets])
            reference_name = "coordination_models_" + name
            reference = json_command(reference_name, runner + ["--batch", client, str(path), str(budget_path)])
            models = reference.get("observations")
            require(isinstance(models, list) and len(models) == len(budgets),
                    "coordination reference batch omitted observations: " + name)
            exact_result = None
            for mode_index, (mode, supplied_steps, supplied_cells) in enumerate(budgets):
                case = report["cases"][index * len(BUDGET_MODES) + mode_index]
                case.update(status="running", steps=supplied_steps, cells=supplied_cells,
                            exact_steps=steps, exact_cells=cells, world=str(path.relative_to(output)))
                report["active_case"] = case["name"]
                native_name = "coordination_native_" + case["name"]
                case["native_stdout"] = str((output / "commands" / native_name / "stdout").relative_to(output))
                case["reference_stdout"] = str((output / "commands" / reference_name / "stdout").relative_to(output))
                case["reference_index"] = mode_index
                checkpoint()
                native = json_command(native_name, [str(binary), client, str(path),
                                      str(supplied_steps), str(supplied_cells)])
                require(_equal(native, models[mode_index]), "coordination native/reference mismatch: " + case["name"])
                observation = native["observation"]
                case["observation_kind"] = observation.get("kind")
                require(_equal(observation["memory"], [value]) and observation["events"] == events,
                        "pure coordination client changed world: " + case["name"])
                require(native.get("status") == "executed", "coordination execution status: " + case["name"])
                if mode in ("exact", "spare"):
                    require(_equal(observation, {"kind": "success", "type": schema["result"],
                            "value": expected_wire, "memory": [value], "events": events}),
                            "coordination independent result mismatch: " + case["name"])
                    require((native["steps_left"], native["cells_left"]) ==
                            (supplied_steps - steps, supplied_cells - cells),
                            "coordination exact credit mismatch: " + case["name"])
                    if mode == "exact":
                        exact_result = _decode_result(observation["value"])
                        observations[name] = case["native_stdout"]
                else:
                    resource = "steps" if mode == "short_steps" else "cells"
                    require(observation["kind"] == "resource" and observation["resource"] == resource,
                            "coordination budget boundary: " + case["name"])
                    case["resource"] = resource
                case["status"] = "passed"
                report["passed_case_count"] += 1
                report.pop("active_case", None)
                checkpoint()
            require(exact_result is not None, "coordination exact chain observation missing")
            observed[name] = exact_result
            if "chain" in row:
                state = chain_states.setdefault(row["chain"], {
                    "last_known_resource": None, "pending": None, "uncertain_commit_history": []})
                before = deepcopy(state)
                kind = exact_result["kind"]
                if kind in ("resourcePrepared", "resourceCommitted"):
                    proposal = {"cluster": exact_result["texts"][0], "epoch": exact_result["texts"][1],
                                "max_revision": exact_result["numbers"][0], "value": exact_result["texts"][2]}
                    if kind == "resourcePrepared":
                        state["pending"] = proposal
                    else:
                        state["last_known_resource"] = proposal
                        state["pending"] = None
                        state["commit_knowledge"] = "matching atomic commit observed"
                elif kind == "resourceRolledBack":
                    state["pending"] = None
                    state["commit_knowledge"] = "matching transaction rollback observed"
                elif client == "resourceResponse" and kind == "unknown":
                    state["commit_knowledge"] = "unknown; last-known and candidate retained"
                    state["uncertain_commit_history"].append({
                        "fixture": name, "candidate": deepcopy(state["pending"]),
                        "last_known": deepcopy(state["last_known_resource"])})
                if kind == "watchEvents":
                    state["watch_cursor"] = exact_result["numbers"][0]
                if client == "renewResponse":
                    state["renewal"] = kind
                    state["guarded_work_must_stop"] = kind != "renewed"
                report["chains"].append({"chain": row["chain"], "fixture": name, "edges": edges,
                    "actual_result": exact_result, "native_stdout": observations[name],
                    "knowledge_before": before, "knowledge_after": deepcopy(state),
                    "external_response_authenticity": "conditional fixture premise"})
                checkpoint()
        report["completed"] = True
        for key in ("active_command", "active_fixture"):
            report.pop(key, None)

    checkpoint()
    try:
        compact_save(directory / "fixtures.json", rows)
        perform()
    except Exception as error:
        report["failure"] = {"type": type(error).__name__, "message": str(error)}
        for case in report["cases"]:
            if case["status"] == "running":
                case["status"] = "failed"
        checkpoint()
        raise
    checkpoint()
    return report
