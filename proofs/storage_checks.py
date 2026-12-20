"""Finite actual Storage clients; external durability/authenticity remain premises.

The oracle uses ordinary Python integers, byte slicing and explicit state updates.
It never consumes Lean observations to decide an expected result. In particular,
unknown is not rollback: retained state is last-known, and unknown replacement
resolution retains BOTH last-known and candidate states.
"""
from __future__ import annotations

from copy import deepcopy
import json
from pathlib import Path
import re

from bootstrap_support.evidence import digest, save, command_timeout
from proofs.native_build import stage_native_modules
from proofs.value_checks import BUDGET_MODES, _pair, _nat, _natural, _sequence


OPERATIONS = ("begin", "part", "finish", "abort", "delete", "recover", "read",
              "replacePrepare", "replaceResolve")
# Slots are exactly StorageData's order. Keeping the oracle flat avoids a second
# copy of the deeply recursive wire worlds in each manifest checkpoint.
STORE, OWNER, TENANT, OBJECT, LIMIT, USED, HELD, MAXIMUM, VERSION, PHASE, SETTLED, DIGEST = range(12)
ABSENT, STAGED, PUBLISHING, READY, DELETED = range(5)
NONE, RESERVED, CONSUMED, RETURNED = range(4)
REJECTED, PREPARED, UNKNOWN, ORPHAN = range(4)
IDENTITY, INVALID, QUOTA, PART, EVIDENCE, PENDING, SETTLEMENT, STALE, FS_FAILURE, DB_FAILURE = range(1, 11)


def _boolean(value):
    return ["left" if value else "right", "unit"]


def _slots(values):
    result = "unit"
    for value in reversed(values):
        result = _pair(_natural(value), result)
    return result


def _state_wire(state):
    return _pair(_slots(state["fields"]), _sequence(list(map(_nat, state["bytes"]))))


def _row(requester=(1, 2), owner=(1, 2), exists=True, policy=True):
    return {"requester": list(requester), "owner": list(owner), "exists": exists, "policy": policy}


def _facts():
    return {"session": True, "row": _row(), "history": [True, True], "sources": [_row(), _row()]}


def _facts_wire(facts):
    def row_wire(row):
        return _pair(_pair(_pair(*map(_nat, row["requester"])),
                           _pair(*map(_nat, row["owner"]))),
                     _pair(_boolean(row["exists"]), _boolean(row["policy"])))
    return _pair(_boolean(facts["session"]), _pair(row_wire(facts["row"]),
                 _pair(_sequence(list(map(_boolean, facts["history"]))),
                       _sequence(list(map(row_wire, facts["sources"]))))))


def _input_wire(row):
    return _pair(_facts_wire(row["facts"]),
                 _pair(_state_wire(row["state"]),
                       _pair(_pair(_slots(row["request"]),
                                   _sequence(list(map(_nat, row["payload"])))),
                             _slots(row["evidence"]))))


def oracle(operation, state, request, payload, evidence, facts):
    """Mathematical interpretation, independent of the P0 construction/evaluator.

    Result is None for authority denial, otherwise (disposition, reason, proposal).
    No result here asserts that an external transaction has actually run.
    """
    def row_allowed(row):
        return row["requester"] == row["owner"] and row["exists"] and row["policy"]

    s, data, r, e = state["fields"], state["bytes"], request, evidence
    allowed = (facts["session"] and row_allowed(facts["row"])
               and len(facts["history"]) <= 16 and all(facts["history"])
               and all(row_allowed(row) for row in facts["sources"])
               and facts["row"]["owner"] == [s[OWNER], s[TENANT]])
    if not allowed:
        return None

    def result(tag=PREPARED, reason=0, proposal=None):
        return tag, reason, deepcopy(state if proposal is None else proposal)

    def reject(reason):
        return result(REJECTED, reason)

    def unknown(proposal=None):
        return result(UNKNOWN, PENDING, proposal)

    def update(changes, content=None):
        fields = list(s)
        for key, value in changes.items():
            fields[key] = value
        return {"fields": fields, "bytes": list(data if content is None else content)}

    size, count = len(data), len(payload)
    reserved = s[SETTLED] == RESERVED and s[MAXIMUM] <= s[HELD]
    consumed = s[SETTLED] == CONSUMED and size <= s[USED]
    expected_digest = lambda value: r[7] == 0 or (r[7] == 1 and r[6] == value)
    evidence_identity = lambda version: e[:4] == s[:4] and e[4] == version

    def observation_refusal():
        if e[7] == 0:
            return unknown()
        if e[7] != 2:
            return reject(FS_FAILURE)
        return None

    def recover():
        if not consumed:
            return reject(SETTLEMENT)
        refusal = observation_refusal()
        if refusal is not None:
            return refusal
        if not evidence_identity(s[VERSION]) or e[5] != size or e[6] != s[DIGEST]:
            return reject(EVIDENCE)
        if e[11] == 1 and (e[9] == 1 or e[10] == 1):
            return result(proposal=update({PHASE: READY}))
        return unknown()

    if r[:4] != s[:4]:
        return reject(IDENTITY)
    if s[USED] + s[HELD] > s[LIMIT]:
        return reject(QUOTA)
    if size > s[MAXIMUM]:
        return reject(INVALID)
    if operation == "begin":
        if s[PHASE] == STAGED:
            return result() if reserved else reject(SETTLEMENT)
        if s[PHASE] != ABSENT:
            return reject(INVALID)
        if s[SETTLED] != NONE or size != 0:
            return reject(SETTLEMENT)
        if s[MAXIMUM] < 1 or s[USED] + s[HELD] + s[MAXIMUM] > s[LIMIT]:
            return reject(QUOTA)
        return result(proposal=update({HELD: s[HELD] + s[MAXIMUM], VERSION: 1,
                                      PHASE: STAGED, SETTLED: RESERVED, DIGEST: 0}, []))
    if operation == "part":
        if s[PHASE] != STAGED:
            return reject(INVALID)
        if not reserved:
            return reject(SETTLEMENT)
        end = r[5] + count
        if not 1 <= count <= 65536 or any(byte > 255 for byte in payload) or end > s[MAXIMUM]:
            return reject(PART)
        refusal = observation_refusal()
        if refusal is not None:
            return refusal
        if not evidence_identity(s[VERSION]) or e[5] < size:
            return reject(EVIDENCE)
        if end <= size:
            return result() if data[r[5]:end] == payload else reject(PART)
        if r[5] != size:
            return reject(PART)
        return result(proposal=update({}, data + payload)) if e[8] == 1 else unknown()
    if operation == "finish":
        if s[PHASE] == READY:
            return result() if expected_digest(s[DIGEST]) else reject(EVIDENCE)
        if s[PHASE] == PUBLISHING:
            return recover() if expected_digest(s[DIGEST]) else reject(EVIDENCE)
        if s[PHASE] != STAGED:
            return reject(INVALID)
        if not reserved:
            return reject(SETTLEMENT)
        refusal = observation_refusal()
        if refusal is not None:
            return refusal
        if not evidence_identity(s[VERSION]) or e[5] != size or not expected_digest(e[6]):
            return reject(EVIDENCE)
        return result(proposal=update({USED: s[USED] + size, HELD: s[HELD] - s[MAXIMUM],
                                      PHASE: PUBLISHING, SETTLED: CONSUMED, DIGEST: e[6]}))
    if operation == "recover":
        return recover() if s[PHASE] == PUBLISHING else reject(INVALID)
    if operation in ("abort", "delete"):
        if s[PHASE] == DELETED:
            return result()
        if s[PHASE] == STAGED:
            return (result(proposal=update({HELD: s[HELD] - s[MAXIMUM], PHASE: DELETED,
                                           SETTLED: RETURNED})) if reserved else reject(SETTLEMENT))
        if operation == "abort" or s[PHASE] != READY:
            return reject(INVALID)
        return (result(proposal=update({USED: s[USED] - size, PHASE: DELETED}))
                if consumed else reject(SETTLEMENT))
    if operation == "read":
        if s[PHASE] != READY:
            return reject(INVALID)
        refusal = observation_refusal()
        if refusal is not None:
            return refusal
        return (result() if evidence_identity(s[VERSION]) and e[5] == size and e[6] == s[DIGEST]
                else reject(EVIDENCE))
    if operation not in ("replacePrepare", "replaceResolve"):
        raise ValueError("unknown storage operation: " + operation)
    if s[PHASE] != READY:
        return reject(INVALID)
    if not consumed:
        return reject(SETTLEMENT)
    if r[4] != s[VERSION]:
        return reject(STALE)
    if not 1 <= count <= s[MAXIMUM] or any(byte > 255 for byte in payload):
        return reject(PART)
    used = s[USED] - size + count
    if used + s[HELD] > s[LIMIT]:
        return reject(QUOTA)
    refusal = observation_refusal()
    if refusal is not None:
        return refusal
    if not evidence_identity(s[VERSION] + 1) or e[5] != count or not expected_digest(e[6]):
        return reject(EVIDENCE)
    if not (e[8] == e[10] == e[11] == 1):
        return unknown()
    proposal = update({USED: used, VERSION: s[VERSION] + 1, DIGEST: e[6], PHASE: READY}, payload)
    if operation == "replacePrepare" or e[12] == 2:
        return result(proposal=proposal)
    return result(ORPHAN, DB_FAILURE) if e[12] == 1 else unknown(proposal)


def _expected_wire(row):
    expected = row["expected"]
    if expected is None:
        return ["left", "unit"]
    tag, reason, proposed = expected
    return ["right", _pair(_nat(tag), _pair(_nat(reason),
            _pair(_state_wire(row["state"]), _state_wire(proposed))))]


def fixtures():
    """Full preallocated plan, including production probes that may not execute.

    The contract is unbounded Nat, not signed-i64 arithmetic. i64/64-bit/256-bit
    boundary probes therefore do NOT silently expect wraparound or overflow
    rejection. Faithful native lowering remains a separate obligation.
    """
    rows = []

    def base(operation):
        phase = (ABSENT if operation == "begin" else
                 PUBLISHING if operation == "recover" else
                 READY if operation in ("read", "delete", "replacePrepare", "replaceResolve") else STAGED)
        data = [] if phase == ABSENT else [0, 1]
        settled = NONE if phase == ABSENT else RESERVED if phase == STAGED else CONSUMED
        state = {"fields": [3, 1, 2, 4, 20, 0 if phase < PUBLISHING else 2,
                            4 if phase == STAGED else 0, 4, 1, phase, settled, 7], "bytes": data}
        payload = [2, 255] if operation in ("part", "replacePrepare", "replaceResolve") else []
        request = [3, 1, 2, 4, 1, len(data) if operation == "part" else 0, 7, 1]
        evidence = [3, 1, 2, 4, 2 if operation.startswith("replace") else 1,
                    len(payload) if operation.startswith("replace") else len(data), 7, 2, 1, 1, 1, 1, 2]
        return {"client": operation, "state": state, "request": request, "payload": payload,
                "evidence": evidence, "facts": _facts()}

    def add(name, row, expected=None, origin=None):
        row = deepcopy(row)
        row["name"] = name
        row["expected"] = oracle(row["client"], row["state"], row["request"], row["payload"],
                                 row["evidence"], row["facts"])
        if expected is not None:
            actual = None if row["expected"] is None else tuple(row["expected"][:2])
            if actual != expected:
                raise ValueError("storage fixture law mismatch: " + name)
        if origin is not None:
            row["state_from"] = origin
        rows.append(row)
        return row

    def mutate(name, operation, section, key, value, expected=None):
        row = base(operation)
        target = row[section]
        if section == "state":
            target = target["fields"]
        target[key] = value
        return add(name, row, expected)

    for operation in OPERATIONS:
        add(operation + "-success", base(operation), (PREPARED, 0))

    # An independent expected chain is compared with actual native proposals at
    # runtime. Persisting a proposal here is a fixture assumption, not a DB call.
    start = add("chain-begin", base("begin"), (PREPARED, 0))

    def following(name, operation, prior, **changes):
        row = base(operation)
        row["state"] = deepcopy(prior["expected"][2])
        row["request"][4] = row["state"]["fields"][VERSION]
        row["request"][5] = len(row["state"]["bytes"]) if operation == "part" else 0
        row["evidence"][4] = row["state"]["fields"][VERSION] + int(operation.startswith("replace"))
        row["evidence"][5] = (len(row["payload"]) if operation.startswith("replace")
                               else len(row["state"]["bytes"]))
        row.update(changes)
        return add(name, row, (PREPARED, 0), prior["name"])

    following("chain-begin-replay", "begin", start)
    part = following("chain-part", "part", start)
    intent = following("chain-finish-invisible", "finish", part)
    ready = following("chain-recover-ready", "recover", intent)
    following("chain-finish-no-double-consume", "finish", ready)
    deleted = following("chain-delete-used", "delete", ready)
    following("chain-delete-no-double-subtract", "delete", deleted)
    following("chain-abort-deleted-no-return", "abort", deleted)
    aborted = following("chain-abort-held", "abort", start)
    following("chain-abort-no-double-return", "abort", aborted)
    replacement = following("chain-replace-committed", "replaceResolve", ready)
    following("chain-read-new-version", "read", replacement)

    for operation in OPERATIONS:
        for field in range(4):
            mutate(f"{operation}-request-binding-{field}", operation, "request", field, 99,
                   (REJECTED, IDENTITY))
        mutate(operation + "-global-quota-over", operation, "state", USED, 21, (REJECTED, QUOTA))
        row = base(operation)
        row["state"]["bytes"] = [0] * 5
        add(operation + "-stored-size-over-limit", row, (REJECTED, INVALID))
        for label, change in (
                ("session-revoked", lambda f: f.update(session=False)),
                ("current-policy", lambda f: f["row"].update(policy=False)),
                ("current-missing", lambda f: f["row"].update(exists=False)),
                ("current-identity", lambda f: f["row"].update(requester=[9, 2])),
                ("owner-binding", lambda f: f["row"].update(requester=[9, 2], owner=[9, 2])),
                ("tenant-binding", lambda f: f["row"].update(requester=[1, 9], owner=[1, 9])),
                ("history-revoked", lambda f: f.update(history=[True, False])),
                ("history-too-deep", lambda f: f.update(history=[True] * 17)),
                ("source-revoked", lambda f: f["sources"][-1].update(policy=False)),
                ("source-missing", lambda f: f["sources"][-1].update(exists=False)),
                ("source-identity", lambda f: f["sources"][-1].update(owner=[1, 9]))):
            row = base(operation)
            change(row["facts"])
            added = add(operation + "-denied-" + label, row)
            if added["expected"] is not None:
                raise ValueError("authority denial fixture unexpectedly allowed")
        row = base(operation)
        row["facts"]["history"] = [True] * 16
        add(operation + "-history-boundary", row, (PREPARED, 0))
        # Empty provenance is accepted by the actual universal quantifier.
        # Completeness of those supplied sources is an external premise.
        row = base(operation)
        row["facts"]["sources"] = []
        add(operation + "-empty-source-premise", row, (PREPARED, 0))
        for phase in (ABSENT, STAGED, PUBLISHING, READY, DELETED, 5):
            mutate(f"{operation}-phase-{phase}", operation, "state", PHASE, phase)

    for operation in ("part", "finish", "recover", "read", "replacePrepare", "replaceResolve"):
        for observation, expected in ((0, (UNKNOWN, PENDING)), (1, (REJECTED, FS_FAILURE)),
                                      (2, (PREPARED, 0)), (3, (REJECTED, FS_FAILURE))):
            mutate(f"{operation}-observation-{observation}", operation, "evidence", 7, observation, expected)
        for field in range(5):
            mutate(f"{operation}-evidence-binding-{field}", operation, "evidence", field, 99,
                   (REJECTED, EVIDENCE))
        mutate(operation + "-observed-size-short", operation, "evidence", 5, 1, (REJECTED, EVIDENCE))
        mutate(operation + "-observed-size-long", operation, "evidence", 5, 3,
               (PREPARED, 0) if operation == "part" else (REJECTED, EVIDENCE))
        if operation != "part":
            mutate(operation + "-observed-digest-mismatch", operation, "evidence", 6, 8,
                   (REJECTED, EVIDENCE))
        for field in (8, 9, 10, 11, 12):
            mutate(f"{operation}-external-fact-{field}-missing", operation, "evidence", field, 0)

    for operation in ("begin", "part", "finish", "abort", "delete", "recover",
                      "replacePrepare", "replaceResolve"):
        for settlement in (NONE, RESERVED, CONSUMED, RETURNED, 4):
            mutate(f"{operation}-settlement-{settlement}", operation, "state", SETTLED, settlement)
        if operation in ("part", "finish", "abort"):
            mutate(operation + "-reservation-short", operation, "state", HELD, 3,
                   (REJECTED, SETTLEMENT))
        if operation in ("delete", "recover", "replacePrepare", "replaceResolve"):
            mutate(operation + "-consumed-short", operation, "state", USED, 1,
                   (REJECTED, SETTLEMENT))

    for limit in (3, 4, 5):
        mutate(f"begin-reservation-quota-{limit}", "begin", "state", LIMIT, limit,
               (REJECTED, QUOTA) if limit == 3 else (PREPARED, 0))
    mutate("begin-zero-maximum", "begin", "state", MAXIMUM, 0, (REJECTED, QUOTA))
    row = base("begin")
    row["state"]["bytes"] = [0]
    add("begin-nonempty-absent", row, (REJECTED, SETTLEMENT))
    for offset, payload, label, expected in (
            (0, [0, 1], "exact-retry", (PREPARED, 0)),
            (0, [0], "prefix-retry", (PREPARED, 0)),
            (1, [1], "subrange-retry", (PREPARED, 0)),
            (0, [0, 2], "conflicting-retry", (REJECTED, PART)),
            (1, [1, 2], "overlapping-extension", (REJECTED, PART)),
            (3, [2], "offset-gap", (REJECTED, PART)),
            (4, [2], "past-maximum", (REJECTED, PART)),
            (2, [], "empty-part", (REJECTED, PART)),
            (2, [256], "nonbyte", (REJECTED, PART))):
        row = base("part")
        row["request"][5], row["payload"] = offset, payload
        add("part-" + label, row, expected)
    row = base("part")
    row["request"][5], row["payload"], row["evidence"][8] = 0, [0, 1], 0
    add("part-exact-retry-does-not-require-new-sync", row, (PREPARED, 0))
    for operation in ("finish", "replacePrepare", "replaceResolve"):
        for flag in (0, 1, 2):
            row = base(operation)
            row["request"][7], row["request"][6] = flag, 8
            add(f"{operation}-expected-digest-flag-{flag}", row,
                (PREPARED, 0) if flag == 0 else (REJECTED, EVIDENCE))
    for operation in ("recover", "finish"):
        for final, renamed, directory in ((0, 0, 1), (1, 0, 0), (0, 1, 0), (1, 0, 1), (0, 1, 1)):
            row = base("recover")
            row["client"] = operation
            row["evidence"][9:12] = [final, renamed, directory]
            add(f"{operation}-interrupted-{final}-{renamed}-{directory}", row,
                (PREPARED, 0) if directory and (final or renamed) else (UNKNOWN, PENDING))
    row = base("finish")
    row["evidence"][8:13] = [0, 0, 0, 0, 0]
    add("finish-only-intent-not-publication", row, (PREPARED, 0))
    for operation in ("replacePrepare", "replaceResolve"):
        for db in (0, 1, 2, 3):
            mutate(f"{operation}-database-outcome-{db}", operation, "evidence", 12, db,
                   (PREPARED, 0) if operation == "replacePrepare" or db == 2 else
                   (ORPHAN, DB_FAILURE) if db == 1 else (UNKNOWN, PENDING))
        mutate(operation + "-stale-cas", operation, "request", 4, 0, (REJECTED, STALE))
        for payload, label in (([], "empty"), ([256], "nonbyte"), ([0] * 5, "too-large")):
            row = base(operation)
            row["payload"] = payload
            add(operation + "-" + label, row, (REJECTED, PART))
        for limit in (2, 3, 4):
            row = base(operation)
            row["state"]["fields"][LIMIT] = limit
            row["payload"] = [0, 1, 2]
            row["evidence"][5] = 3
            add(f"{operation}-replacement-quota-{limit}", row,
                (REJECTED, QUOTA) if limit == 2 else (PREPARED, 0))

    # Real magnitude boundaries are not replaced by toy stand-ins. Slots use
    # canonical unbounded binary naturals; any execution failure and every
    # still-pending execution remain evidence, never a claimed passing corpus.
    for bound in (65536, 8 * 1024 * 1024, (1 << 63) - 1, (1 << 64) - 1):
        for delta in (-1, 0, 1):
            row = base("begin")
            row["state"]["fields"][MAXIMUM] = 32768
            row["state"]["fields"][USED] = bound - 32768
            row["state"]["fields"][LIMIT] = bound + delta
            add(f"production-reservation-{bound}-{delta + 1}", row,
                (REJECTED, QUOTA) if delta < 0 else (PREPARED, 0))
    for value in ((1 << 63) - 1, 1 << 63, (1 << 64) - 1, 1 << 64):
        row = base("replaceResolve")
        row["state"]["fields"][VERSION] = row["request"][4] = value
        row["evidence"][4] = value + 1
        add(f"production-version-increment-{value}", row, (PREPARED, 0))
        row = base("part")
        row["request"][5] = value
        add(f"production-offset-{value}", row, (REJECTED, PART))
    for value in ((1 << 255) - 1, 1 << 255, (1 << 256) - 1):
        row = base("read")
        row["state"]["fields"][DIGEST] = row["request"][6] = row["evidence"][6] = value
        add(f"production-sha256-encoding-{value}", row, (PREPARED, 0))
    for size in (32767, 32768, 32769):
        row = base("part")
        row["state"]["fields"][LIMIT] = 65536
        row["state"]["fields"][HELD] = row["state"]["fields"][MAXIMUM] = 32768
        row["state"]["bytes"] = []
        row["request"][5], row["evidence"][5] = 0, 0
        row["payload"] = [255] * size
        add(f"production-object-byte-count-{size}", row,
            (PREPARED, 0) if size <= 32768 else (REJECTED, PART))
    for size in (65535, 65536, 65537):
        row = base("part")
        row["state"]["fields"][LIMIT] = row["state"]["fields"][HELD] = size
        row["state"]["fields"][MAXIMUM] = size
        row["state"]["bytes"] = []
        row["request"][5], row["evidence"][5] = 0, 0
        row["payload"] = [255] * size
        add(f"production-part-byte-count-{size}", row,
            (PREPARED, 0) if size <= 65536 else (REJECTED, PART))
    return rows


def _compact(value):
    """Iterative JSON encoding for genuine 64KiB linked-list byte fixtures.

    No Python/Lean/native stack limit is raised to make a probe pass.
    """
    stack, output = [(False, value)], []
    while stack:
        raw, item = stack.pop()
        if raw:
            output.append(item)
        elif isinstance(item, (list, tuple)):
            output.append("[")
            stack.append((True, "]"))
            for index in range(len(item) - 1, -1, -1):
                stack.append((False, item[index]))
                if index:
                    stack.append((True, ","))
        elif isinstance(item, dict):
            output.append("{")
            stack.append((True, "}"))
            pairs = list(item.items())
            for index in range(len(pairs) - 1, -1, -1):
                key, child = pairs[index]
                stack.extend(((False, child), (True, ":"), (False, key)))
                if index:
                    stack.append((True, ","))
        else:
            output.append(json.dumps(item, ensure_ascii=True, allow_nan=False, separators=(",", ":")))
    return "".join(output)


def _load_json(text):
    """Parse deep receipt arrays without increasing the process recursion limit.

    Container syntax is validated by a shallow JSON skeleton; scalar syntax by
    the standard decoder. The actual contents stay in the original receipt.
    """
    decoder, stack, roots = json.JSONDecoder(), [], []
    index = 0
    while index < len(text):
        char = text[index]
        if char.isspace():
            index += 1
            continue
        if char in "[{":
            stack.append([char, [], []])
            index += 1
            continue
        if char in "]}":
            if not stack:
                raise ValueError("unmatched JSON closing delimiter")
            opener, skeleton, children = stack.pop()
            if (opener, char) not in (("[", "]"), ("{", "}")):
                raise ValueError("mismatched JSON delimiter")
            shape = json.loads(opener + "".join(skeleton) + char)
            if opener == "[":
                value = children
            else:
                value = {children[i]: children[i + 1] for i in range(0, len(children), 2)}
            if len(shape) != len(value):
                raise ValueError("duplicate JSON key")
            index += 1
        elif char in ",:":
            if not stack:
                raise ValueError("unexpected JSON separator")
            stack[-1][1].append(char)
            index += 1
            continue
        else:
            value, index = decoder.raw_decode(text, index)
        if stack:
            # Quoted placeholders are valid both as object keys and values.
            stack[-1][1].append(json.dumps(str(len(stack[-1][2]))))
            stack[-1][2].append(value)
        else:
            roots.append(value)
    if stack or len(roots) != 1:
        raise ValueError("incomplete or multiple JSON documents")
    return roots[0]


def _equal(left, right):
    pending = [(left, right)]
    while pending:
        left, right = pending.pop()
        if type(left) is not type(right):
            return False
        if isinstance(left, dict):
            if left.keys() != right.keys():
                return False
            pending.extend((left[key], right[key]) for key in left)
        elif isinstance(left, list):
            if len(left) != len(right):
                return False
            pending.extend(zip(left, right))
        elif left != right:
            return False
    return True


def check_storage(root, output, lean, environment, manifest, execute, require):
    """Standard callback interface; execute owns the supplied environment.

    Stop at the first failed prerequisite/command/assertion. Never retry a crash,
    change limits, weaken the corpus, or infer a pass from a planned case count.
    """
    root, output = Path(root).resolve(), Path(output).resolve()
    directory = output / "storage"
    corpus = directory / "corpus"
    corpus.mkdir(parents=True)
    target = corpus / "target"
    rows = fixtures()
    report = {
        "sources": {}, "artifacts": {}, "receipts": {}, "programs": [],
        "fixture_count": len(rows), "planned_case_count": len(rows) * len(BUDGET_MODES),
        "passed_case_count": 0, "completed": False,
        "scope": "finite actual certified Storage Operation clients; independent Python oracle; "
                 "not universal native refinement or external storage execution",
        "cost_units": "exact CEK steps and cumulative logical cells, not host memory or wall time",
        "unknown_semantics": "last-known state is retained, not rollback/no external effect; "
                             "unknown DB replacement also retains its candidate",
        "remaining_premises": [
            "Authenticated, injective store/owner/tenant/object and Nat digest representations.",
            "Fresh session/policy and bounded live ancestry; complete current source provenance. "
            "The current Facts type cannot detect an omitted source.",
            "FilesystemInterpretation: exact file/version identity, faithful actual bytes/size/SHA256 "
            "observation and truthful file-sync/final-existence/rename/directory-sync facts.",
            "MultipartMirrorPremise: committed pure prefix equals actual file prefix; digest/size alone "
            "do not establish it. Existing stored bytes are not revalidated as octets by all operations.",
            "DatabaseInterpretation: current writer/CAS lock, current authority, atomic before/proposal "
            "commit and truthful failure/commit observations; unknown needs reconciliation.",
            "Pure proposed states are not authoritative persisted states. Lifecycle persistence is "
            "an explicit fixture premise; no SQLite/filesystem adapter runs in this corpus.",
            "Secure directories, isolation, crash recovery scheduling, locked orphan cleanup and "
            "signed-i64 overflow/native lowering remain separate obligations.",
            "Source-checked stores constrain maximum object size to 1..65536 and quota >= maximum; "
            "the unbounded Checked State type does not itself enforce source configuration or i64 range. "
            "Out-of-range fixtures probe that Nat contract, not valid native store configurations.",
            "Conditional Lean/C reference compiler, native renderer, Rust/BigUint/Arc/JSON/toolchain boundary; "
            "finite agreement does not prove universal refinement or physical resource bounds.",
        ],
        "cases": [{"name": row["name"] + "_" + mode, "fixture": row["name"],
                   "client": row["client"], "mode": mode, "status": "pending"}
                  for row in rows for mode in BUDGET_MODES],
    }
    manifest["storage_clients"] = report

    def checkpoint():
        save(directory / "results.json", report)

    def artifact(path):
        report["artifacts"][str(path.relative_to(output))] = digest(path.read_bytes())

    def compact_save(path, value):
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
            # Even callback exceptions/timeouts retain any original partial logs.
            for path in sorted((output / "commands" / name).rglob("*")):
                if path.is_file():
                    artifact(path)
            checkpoint()
        require(receipt["returncode"] == 0, "storage command failed: " + name)
        return receipt

    def json_command(name, argv):
        command(name, argv)
        value = _load_json((output / "commands" / name / "stdout").read_text())
        require(isinstance(value, dict), "storage command omitted object: " + name)
        return value

    def perform():
        for relative in ("proofs/storage_checks.py", "proofs/value_checks.py", "proofs/reference_build.py",
                         "proofs/lean-toolchain", "bootstrap_support/evidence.py"):
            freeze(relative)
        freeze("proofs/native_build.py")
        (corpus / "rt.rs").write_bytes(freeze("proofs/native_runtime.rs"))
        (corpus / "runtime").mkdir(exist_ok=True)
        for name in ("Cargo.toml", "Cargo.lock", "runtime/Cargo.toml"):
            (corpus / name).write_bytes(freeze("proofs/native/" + name))
        pending, seen = ["Ral.StorageRun"], set()
        while pending:
            module = pending.pop()
            if module in seen:
                continue
            seen.add(module)
            data = freeze("proofs/" + module.replace(".", "/") + ".lean")
            source = output / (module.replace(".", "/") + ".lean")
            checkpoint()
            require(source.is_file() and source.read_bytes() == data,
                    "storage compiled source mismatch: " + module)
            for imports in re.findall(r"^import\s+([^\n]+)", data.decode(), re.MULTILINE):
                pending.extend(name for name in imports.split() if name.startswith("Ral."))
        from proofs.reference_build import compile_reference
        report["reference_build"] = compile_reference(
            root, output, lean, "Ral.StorageRun", command, require, artifact)
        runner = report["reference_build"]["argv"]
        schemas, modules, dispatch = {}, [], []
        for client in OPERATIONS:
            emitted = json_command("storage_emit_" + client, runner + ["--emit", client])
            require(emitted.get("status") == "compiled" and emitted.get("renderer_checked") is True,
                    "storage renderer rejected " + client)
            schemas[client] = emitted["schema"]
            (corpus / (client + ".rs")).write_text(emitted["program"])
            compact_save(corpus / (client + ".json"), emitted["schema"])
            artifact(corpus / (client + ".rs"))
            report["programs"].append({"client": client,
                "source_bytes": (corpus / (client + ".rs")).stat().st_size})
            modules.append((client, client + ".rs"))
            dispatch.append(f'        "{client}" => rt::run_cli_args({client}::entry, '
                            f'include_str!("{client}.json"), &args[1..]),')
        modules = stage_native_modules(corpus, modules, command, require, artifact, "storage")
        (corpus / "main.rs").write_text('use ral_native_runtime as rt;\n' + '\n'.join(modules) +
            '\nfn main() {\n    let args: Vec<String> = std::env::args().skip(1).collect();\n' +
            '    if args.len() != 4 { std::process::exit(2); }\n    match args[0].as_str() {\n' +
            '\n'.join(dispatch) + '\n        _ => std::process::exit(2),\n    }\n}\n')
        for name in ("main.rs", "rt.rs", "Cargo.toml", "Cargo.lock", "runtime/Cargo.toml"):
            artifact(corpus / name)
        command("storage_native_build", ["cargo", "build", "--jobs", "4", "--locked", "--offline", "--manifest-path",
                str(corpus / "Cargo.toml"), "--target-dir", str(target)], timeout=600)
        binary = target / "debug/ral-native"
        require(binary.is_file(), "storage native executable missing")
        artifact(binary)
        observed_proposals = {}
        for index, row in enumerate(rows):
            client, name = row["client"], row["name"]
            report["active_fixture"] = name
            schema, value = schemas[client], _input_wire(row)
            expected = _expected_wire(row)
            if "state_from" in row:
                require(row["state_from"] in observed_proposals and
                        _equal(observed_proposals[row["state_from"]], _state_wire(row["state"])),
                        "storage lifecycle predecessor mismatch: " + name)
            path = directory / "worlds" / (name + ".json")
            path.parent.mkdir(exist_ok=True)
            events = ["unit"] * (1 + index % 3)
            compact_save(path, {"memory": [[schema["store"][0], value]], "event": "Unit", "events": events})
            cost = json_command("storage_cost_" + name, runner + ["--cost", client, str(path)])
            steps, cells = cost["steps"], cost["cells"]
            require(type(steps) is int and type(cells) is int and steps > 0 and cells > 0,
                    "storage invalid positive costs: " + name)
            budgets = (("exact", steps, cells), ("spare", steps + 17, cells + 19),
                       ("short_steps", steps - 1, cells), ("short_cells", steps, cells - 1))
            # Each large-budget reference keeps its own 180s command deadline.
            # Grouping four executions narrowed that envelope on production-size inputs.
            for mode_index, (mode, supplied_steps, supplied_cells) in enumerate(budgets):
                case = report["cases"][index * len(BUDGET_MODES) + mode_index]
                case.update(status="running", steps=supplied_steps, cells=supplied_cells,
                            exact_steps=steps, exact_cells=cells,
                            world=str(path.relative_to(output)))
                report["active_case"] = case["name"]
                checkpoint()
                arguments = [client, str(path), str(supplied_steps), str(supplied_cells)]
                native_name = "storage_native_" + case["name"]
                reference_name = "storage_model_" + case["name"]
                case["native_stdout"] = str((output / "commands" / native_name / "stdout").relative_to(output))
                case["reference_stdout"] = str((output / "commands" / reference_name / "stdout").relative_to(output))
                checkpoint()
                native = json_command(native_name, [str(binary)] + arguments)
                model = json_command(reference_name, runner + arguments)
                require(_equal(native, model), "storage native/reference mismatch: " + case["name"])
                observation = native["observation"]
                case["observation_kind"] = observation.get("kind")
                require(_equal(observation["memory"], [value]) and observation["events"] == events,
                        "pure storage client changed world: " + case["name"])
                require(native.get("status") == "executed", "storage execution status: " + case["name"])
                if mode in ("exact", "spare"):
                    require(_equal(observation, {"kind": "success", "type": schema["result"],
                            "value": expected, "memory": [value], "events": events}),
                            "storage independent result mismatch: " + case["name"])
                    require((native["steps_left"], native["cells_left"]) ==
                            (supplied_steps - steps, supplied_cells - cells),
                            "storage exact credit mismatch: " + case["name"])
                    if row["expected"] is not None:
                        case["disposition"], case["reason"] = row["expected"][:2]
                        # Exact equality above includes the entire old state and
                        # proposal; immutable namespace/limits cannot disappear.
                        old, proposed = observation["value"][1][2][2][1:3]
                        require(_equal(old, _state_wire(row["state"])), "storage old-state mutation: " + name)
                        if mode == "exact":
                            observed_proposals[name] = proposed
                else:
                    resource = "steps" if mode == "short_steps" else "cells"
                    require(observation["kind"] == "resource" and observation["resource"] == resource,
                            "storage budget boundary: " + case["name"])
                    case["resource"] = resource
                case["status"] = "passed"
                report["passed_case_count"] += 1
                report.pop("active_case", None)
                checkpoint()
        report["completed"] = True
        for key in ("active_command", "active_fixture"):
            report.pop(key, None)

    checkpoint()
    try:
        # One compact oracle corpus, not full worlds repeated in every case.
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
