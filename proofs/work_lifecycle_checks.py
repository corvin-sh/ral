"""Independent work lifecycle/source-order oracle and native publication evidence.

Not part of the old 876 single-candidate Work cases. Expected transitions below
are Python algorithms, not Lean outputs. Snapshot authenticity/completeness,
JSON/UTF-8 adapters, SQLite serialization/durability and external acknowledgement
remain premises; native results are fed into subsequent calls without replacing
them by expected fixtures. Production numeric bounds and 128 cleanup iterations
are never reduced to obtain a cheaper passing run.
"""
from __future__ import annotations

from copy import deepcopy
import json
from pathlib import Path
import re

from bootstrap_support.evidence import digest, save, command_timeout
from proofs.native_build import stage_native_modules
from proofs.domain_checks import _bool, _facts, _list, _nat, _pair, _row
from proofs.storage_checks import _compact
from proofs.value_checks import _natural
from proofs.work_checks import (MACHINE_MAX, MAX_DURATION, REQUEST_FIELDS, _record,
                               _snapshot, _decode_snapshot, _decode_natural, request, snapshot)

LIFECYCLE = ("enqueue", "schedule", "status", "claim", "from_outbox", "request_compensation")
FINALIZE = ("ack", "finish", "compensate", "ack_unaudited")
OPERATIONS = LIFECYCLE + FINALIZE + tuple(op+"_publish" for op in LIFECYCLE+FINALIZE)
BUDGET_MODES = ("exact", "spare", "short_steps", "short_cells")


def product(*values):
    value = values[-1]
    for item in reversed(values[:-1]):
        value = _pair(item, value)
    return value


def parts(value, count):
    result = []
    for _ in range(count-1):
        if not isinstance(value, list) or len(value) != 3 or value[0] != "pair":
            raise ValueError("malformed native lifecycle product")
        result.append(value[1])
        value = value[2]
    return result+[value]


def sequence(value):
    result = []
    while value != ["roll", ["left", "unit"]]:
        if not isinstance(value, list) or len(value) != 2 or value[0] != "roll":
            raise ValueError("malformed native lifecycle list")
        branch = value[1]
        if not isinstance(branch, list) or branch[0] != "right":
            raise ValueError("malformed native lifecycle list branch")
        head, value = parts(branch[1], 2)
        result.append(head)
    return result


def option(value, encode):
    return ["left", "unit"] if value is None else ["right", encode(value)]


def unoption(value, decode):
    if value == ["left", "unit"]:
        return None
    if not isinstance(value, list) or len(value) != 2 or value[0] != "right":
        raise ValueError("malformed native lifecycle option")
    return decode(value[1])


def encode_bytes(value):
    return _list([_nat(byte) for byte in value])


def decode_bytes(value):
    return [byte[1] for byte in sequence(value)]


def encode_orders(values):
    return product(*map(_natural, values))


def decode_orders(value):
    return list(map(_decode_natural, parts(value, 3)))


def row(**changes):
    state = snapshot(status=0, token=0, expires=0, attempts=0, name=0, key=0,
                     generation=0, ordinal=0, due=7, payload=6, checkpoint=6, origin=6)
    state_changes = {key: value for key, value in changes.items() if key in state}
    state.update(state_changes)
    result = {"s": state, "name_bytes": list(b"Incoming" if state["kind"] == 0 else b"Fulfillment"),
              "key_bytes": list(b"customer/1"), "history_bytes": list(b"history-A"),
              "origin_due": state["due"], "output": None, "facts": _facts(),
              "compensation": list(b"Orders.reverse") if state["kind"] == 1 else None}
    result.update({key: value for key, value in changes.items() if key not in state})
    return result


def encode_row(value):
    return product(_snapshot(value["s"]), encode_bytes(value["name_bytes"]),
                   encode_bytes(value["key_bytes"]), encode_bytes(value["history_bytes"]),
                   _natural(value["origin_due"]), option(value["output"], encode_orders), value["facts"],
                   option(value["compensation"], encode_bytes))


def decode_row(value):
    s, name, key, history, origin_due, output, facts, compensation = parts(value, 8)
    return {"s": _decode_snapshot(s), "name_bytes": decode_bytes(name), "key_bytes": decode_bytes(key),
            "history_bytes": decode_bytes(history), "origin_due": _decode_natural(origin_due),
            "output": unoption(output, decode_orders), "facts": facts,
            "compensation": unoption(compensation, decode_bytes)}


def event(payload=None, **changes):
    return {"id": list(b"event-1"), "row": row() if payload is None else payload,
            "facts": _facts(), "delivered": False} | changes


def encode_event(value):
    return product(encode_bytes(value["id"]), encode_row(value["row"]),
                   value["facts"], _bool(value["delivered"]))


def decode_event(value):
    event_id, payload, facts, delivered = parts(value, 4)
    return {"id": decode_bytes(event_id), "row": decode_row(payload), "facts": facts,
            "delivered": delivered == ["left", "unit"]}


def encode_state(state):
    return _pair(_list([encode_row(r) for r in state[0]]), _list([encode_event(e) for e in state[1]]))


def decode_state(value):
    rows, events = parts(value, 2)
    return [[decode_row(r) for r in sequence(rows)], [decode_event(e) for e in sequence(events)]]


def invocation(template=None, rows=(), events=(), req=None, history=None, event_id=None):
    return {"template": row() if template is None else template,
            "request": request(history=0, currentHistory=0) if req is None else req,
            "history": list(b"history-A") if history is None else history,
            "event_id": list(b"event-1") if event_id is None else event_id,
            "state": [list(rows), list(events)]}


def encode_input(x):
    return product(encode_row(x["template"]), _record(REQUEST_FIELDS, x["request"]),
                   encode_bytes(x["history"]), encode_bytes(x["event_id"]), encode_state(x["state"]))


def encode_lifecycle_request(x):
    return product(encode_row(x["template"]), _record(REQUEST_FIELDS, x["request"]),
                   encode_bytes(x["history"]), encode_bytes(x["event_id"]))


def permitted(facts):
    session, rowfacts, ancestors, sources = parts(facts, 4)
    def allowed(value):
        identities, exists, policy = parts(value, 3)
        a, b = parts(identities, 2)
        return a == b and exists == ["left", "unit"] and policy == ["left", "unit"]
    ancestry = sequence(ancestors)
    return session == ["left", "unit"] and allowed(rowfacts) and len(ancestry) <= 16 and all(
        a == ["left", "unit"] for a in ancestry) and all(allowed(source) for source in sequence(sources))


def principal_permitted(facts):
    session, _, ancestors, _ = parts(facts, 4)
    ancestry = sequence(ancestors)
    return session == ["left", "unit"] and len(ancestry) <= 16 and all(
        a == ["left", "unit"] for a in ancestry)


def same_table(a, b):
    return a["s"]["kind"] == b["s"]["kind"] and a["name_bytes"] == b["name_bytes"]


def same_id(a, b):
    return same_table(a, b) and a["s"]["id"] == b["s"]["id"]


def same_owner(a, b):
    return (a["s"]["tenant"], a["s"]["subject"]) == (b["s"]["tenant"], b["s"]["subject"])


def result(code, state, disclosed=None, command=None):
    return {"code": code, "state": state, "row": disclosed, "command": command}


def encode_result(value):
    command = option(value["command"], lambda c: ["right" if c[0] else "left", encode_row(c[1])])
    return product(_nat(value["code"]), encode_state(value["state"]), option(value["row"], encode_row), command)


def encode_lifecycle_result(value):
    return product(_nat(value["code"]), option(value["row"], encode_row),
                   option(value["command"], lambda c: ["right" if c[0] else "left", encode_row(c[1])]))


def key_valid(value):
    return 1 <= len(value) <= 128 and all(0 <= byte <= 255 for byte in value)


def lifecycle(op, original):
    x = deepcopy(original)
    template, req, (rows, events) = x["template"], x["request"], x["state"]
    s = template["s"]
    fail = lambda code: result(code, deepcopy(original["state"]))
    if op != "admit" and not principal_permitted(template["facts"]):
        return fail(10)
    if op in ("enqueue", "schedule", "admit"):
        if op == "enqueue" and s["kind"] != 0 or op == "schedule" and s["kind"] != 1:
            return fail(14)
        if s["kind"] not in (0, 1) or any(s[f] > MACHINE_MAX for f in ("id", "target", "due")):
            return fail(14)
        if s["kind"] == 0:
            if s["version"] != req["version"]:
                return fail(13)
            if not key_valid(template["key_bytes"]):
                return fail(14)
        if not permitted(template["facts"]):
            return fail(10)
        old = next((r for r in rows if same_id(r, template)), None)
        if old is not None:
            if not same_owner(old, template):
                return fail(10)
            os = old["s"]
            equal = old["history_bytes"] == x["history"] and os["target"] == s["target"]
            if s["kind"] == 0:
                equal = equal and old["key_bytes"] == template["key_bytes"] and all(
                    os[f] == s[f] for f in ("payload", "version", "due"))
            else:
                equal = equal and os["origin"] == s["checkpoint"] and old["origin_due"] == s["due"]
            return result(2, x["state"], old) if equal else fail(12)
        ordinal = max((r["s"]["ordinal"]+1 for r in rows if same_table(r, template)), default=0)
        if s["kind"] == 0 and ordinal > MACHINE_MAX:
            return fail(15)
        for f in ("name", "key", "generation", "status", "token", "expires", "attempts", "cycle"):
            s[f] = 0
        s["ordinal"] = ordinal if s["kind"] == 0 else 0
        s["origin"] = 0 if s["kind"] == 0 else s["checkpoint"]
        template.update(history_bytes=x["history"], origin_due=s["due"], output=None)
        return result(1, [[template]+rows, events], template)
    if op in ("status", "request_compensation"):
        old = next((r for r in rows if same_id(r, template)), None)
        if old is None:
            return fail(11)
        if not same_owner(old, template) or not permitted(old["facts"]):
            return fail(10)
        if op == "status":
            return result(3, x["state"], old)
        os = old["s"]
        if old["history_bytes"] != x["history"]:
            return fail(16)
        if os["kind"] != 1 or os["period"] != 0 or old["compensation"] is None or os["status"] != 2:
            return fail(17)
        source = deepcopy(old)
        os.update(status=7, attempts=0, due=req["now"])
        return result(5, x["state"], old, [True, source])
    if op == "from_outbox":
        if s["kind"] != 0:
            return fail(14)
        if not key_valid(x["event_id"]):
            return fail(14)
        source = next((e for e in events if e["id"] == x["event_id"]), None)
        if source is None:
            return fail(11)
        if not permitted(source["facts"]) or not same_owner(source["row"], template):
            return fail(10)
        envelope = deepcopy(source["row"])
        envelope["name_bytes"] = template["name_bytes"]
        envelope["s"].update(kind=0, period=0, maxAttempts=s["maxAttempts"])
        envelope.update(history_bytes=x["history"], origin_due=envelope["s"]["due"], output=None, compensation=None)
        admitted = lifecycle("admit", x | {"template": envelope})
        if admitted["code"] not in (1, 2):
            return fail(admitted["code"])
        for e in events:
            if e["id"] == x["event_id"]:
                e["delivered"] = True
        return result(admitted["code"], [admitted["state"][0], events], admitted["row"])
    if op != "claim":
        raise ValueError(op)
    if not 1 <= req["duration"] <= MAX_DURATION or req["leaseBase"]+req["duration"] > MACHINE_MAX:
        return fail(14)
    def eligible(r):
        rs = r["s"]
        if not same_table(r, template) or not same_owner(r, template):
            return False
        expired, due = rs["expires"] <= req["now"], rs["due"] <= req["now"]
        if rs["kind"] == 0:
            blocked = any(same_table(p, r) and same_owner(p, r) and p["key_bytes"] == r["key_bytes"]
                          and p["s"]["ordinal"] < rs["ordinal"] and p["s"]["status"] in (0, 1) for p in rows)
            return due and (rs["status"] == 0 or rs["status"] == 1 and expired) and not blocked
        return (due or rs["status"] == 4 and expired) and (rs["status"] in (0, 7)
                or rs["status"] in (1, 4, 6) and expired)
    for _ in range(128):
        candidates = [r for r in rows if eligible(r)]
        if not candidates:
            return result(0, x["state"])
        candidate = min(candidates, key=lambda r: (r["s"]["due"], r["s"]["ordinal" if s["kind"] == 0 else "id"]))
        cs = candidate["s"]
        if not permitted(candidate["facts"]):
            return fail(10)
        if candidate["history_bytes"] != x["history"]:
            return fail(16)
        if cs["kind"] == 0 and cs["version"] != req["version"]:
            return fail(13)
        if not 1 <= cs["maxAttempts"] <= MACHINE_MAX:
            return fail(14)
        if cs["kind"] == 1 and cs["status"] == 4:
            cs.update(status=5, expires=0)
            continue
        if cs["attempts"] >= cs["maxAttempts"]:
            cs.update(status=3, expires=0)
            continue
        if cs["token"] == MACHINE_MAX or cs["attempts"] == MACHINE_MAX:
            return fail(15)
        cs.update(status=6 if cs["status"] in (6, 7) else 1, token=cs["token"]+1,
                  attempts=cs["attempts"]+1, expires=req["leaseBase"]+req["duration"], name=0, key=0, generation=0)
        return result(4, x["state"], candidate)
    return result(0, x["state"])


def effect_identity(op, r):
    s = r["s"]
    return [dict(ack=0, finish=1, compensate=2)[op], r["name_bytes"], s["id"], s["target"],
            s["payload" if op == "ack" else "checkpoint"], s["version" if op == "ack" else "cycle"], r["history_bytes"]]


def encode_identity(identity):
    tag, name, key, target, arg, version, history = identity
    return product(_nat(tag), encode_bytes(name), _natural(key), _natural(target), _natural(arg),
                   _natural(version), encode_bytes(history))


def decode_identity(value):
    tag, name, key, target, arg, version, history = parts(value, 7)
    return [tag[1], decode_bytes(name), _decode_natural(key), _decode_natural(target), _decode_natural(arg),
            _decode_natural(version), decode_bytes(history)]


def work_state(work_row=None, orders=(100, 0, 0), receipts=(), audits=()):
    return {"row": row(status=1, token=1, expires=20, attempts=1) if work_row is None else work_row,
            "orders": list(orders), "receipts": list(receipts), "audits": list(audits)}


def encode_work_state(s):
    return product(encode_row(s["row"]), encode_orders(s["orders"]),
                   _list([_pair(encode_identity(i), encode_orders(o)) for i, o in s["receipts"]]),
                   _list([product(encode_identity(i), encode_orders(old), encode_orders(new)) for i, old, new in s["audits"]]))


def decode_work_state(value):
    r, orders, receipts, audits = parts(value, 4)
    return {"row": decode_row(r), "orders": decode_orders(orders),
            "receipts": [[decode_identity(i), decode_orders(o)] for i, o in map(lambda v: parts(v, 2), sequence(receipts))],
            "audits": [[decode_identity(i), decode_orders(o), decode_orders(n)] for i, o, n in map(lambda v: parts(v, 3), sequence(audits))]}


def final_request(**changes):
    return {"request": request(token=1, history=0, currentHistory=0), "history": list(b"history-A"),
            "current_history": list(b"history-A"), "facts": _facts()} | changes


def encode_work_request(r):
    return product(_record(REQUEST_FIELDS, r["request"]), encode_bytes(r["history"]),
                   encode_bytes(r["current_history"]), r["facts"])


def finalize(op, before, request_value, audited=True):
    s, r = deepcopy(before), request_value["request"]
    row_value, old = s["row"], deepcopy(s["orders"])
    ws = row_value["s"]
    fail = lambda reason: [deepcopy(before), ["left", _nat(reason)]]
    if not permitted(request_value["facts"]) or (ws["tenant"], ws["subject"]) != (r["tenant"], r["subject"]):
        return fail(10)
    if not row_value["history_bytes"] == request_value["history"] == request_value["current_history"]:
        return fail(16)
    if op == "ack" and ws["kind"] != 0 or op != "ack" and ws["kind"] != 1:
        return fail(17)
    if ws["status"] not in ((1,) if op == "ack" else (1, 4, 6)) or ws["token"] != r["token"] or ws["expires"] <= r["now"]:
        return fail(18)
    if op == "ack" and ws["version"] != r["version"]:
        return fail(18)
    if ws["status"] != (6 if op == "compensate" else 1):
        return fail(17)
    if op == "compensate" and (ws["period"] != 0 or row_value["compensation"] is None):
        return fail(17)
    identity = effect_identity(op, row_value)
    def same_key(i):
        return i[:3] == identity[:3] and (op == "ack" or i[5] == identity[5])
    receipt = next((v for v in s["receipts"] if same_key(v[0])), None)
    replay = receipt is not None
    if replay:
        if receipt[0] != identity:
            return fail(12)
        out = deepcopy(receipt[1])
    else:
        stock, reserved, completed = old
        q = identity[4]
        if any(not 0 <= v <= 100 for v in old+[q]) or sum(old) != 100:
            return fail(19)
        available = {"ack": stock, "finish": reserved, "compensate": completed}[op]
        if q > available:
            return fail(19)
        out = {"ack": [stock-q, reserved+q, completed],
               "finish": [stock, reserved-q, completed+q],
               "compensate": [stock+q, reserved, completed-q]}[op]
    # Source performs receipt identity/effect rejection first. Only a successful
    # provisional output reaches periodic overflow and final-time revalidation.
    if op == "finish" and ws["period"] and (ws["due"]+ws["period"] > MACHINE_MAX or ws["cycle"] == MACHINE_MAX):
        return fail(15)
    if ws["expires"] <= r["finalNow"]:
        return fail(18)
    if not replay:
        s["orders"] = out
        s["receipts"].insert(0, [identity, out])
        if audited:
            s["audits"].insert(0, [identity, old, out])
    ws.update(name=0, key=0, generation=0, status=8 if op == "compensate" else 2, expires=0)
    if op != "ack":
        ws["attempts"] = 0
    if op == "finish" and ws["period"]:
        ws.update(status=0, due=ws["due"]+ws["period"], cycle=ws["cycle"]+1, checkpoint=ws["origin"])
    row_value["output"] = out
    return [s, ["right", _pair(_bool(replay), encode_orders(out))]]


def life_case(name, op, x):
    expected = lifecycle(op, x)
    return {"name": name, "client": op, "memory": [encode_input(x)], "expected": encode_result(expected),
            "expected_memory": [encode_input(x)], "model_input": x}


def final_case(name, op, s, r, audited=True, publish=False):
    next_state, result_value = finalize(op, s, r, audited)
    client = op + ("_unaudited" if not audited else "") + ("_publish" if publish else "")
    old, req, new = encode_work_state(s), encode_work_request(r), encode_work_state(next_state)
    return {"name": name, "client": client, "memory": [old, req] if publish else [_pair(old, req)],
            "expected": result_value if publish else _pair(new, result_value),
            "expected_memory": [new, req] if publish else [_pair(old, req)],
            "publication": publish}


def life_publication(case):
    x = case["model_input"]
    expected = lifecycle(case["client"], x)
    return {"name": case["name"]+"-publish", "client": case["client"]+"_publish",
            "memory": [encode_state(x["state"]), encode_lifecycle_request(x)],
            "expected": encode_lifecycle_result(expected),
            "expected_memory": [encode_state(expected["state"]), encode_lifecycle_request(x)], "publication": True}


def fixtures():
    cases = []
    def add(name, op, x):
        case = life_case(name, op, x)
        cases.extend([case, life_publication(case)])
    for kind, op in ((0, "enqueue"), (1, "schedule")):
        template = row(kind=kind, id=MACHINE_MAX, target=MACHINE_MAX, due=MACHINE_MAX)
        add(op+"-production-new", op, invocation(template))
        accepted = lifecycle(op, invocation(template))["state"][0][0]
        add(op+"-duplicate", op, invocation(template, [accepted]))
        for field in ("target", "payload" if kind == 0 else "checkpoint", "due"):
            changed = deepcopy(template)
            changed["s"][field] = 5
            add(op+"-conflict-"+field, op, invocation(changed, [accepted]))
        add(op+"-history-conflict", op, invocation(template, [accepted], history=list(b"history-B")))
        add(op+"-owner-conflict", op, invocation(template, [row(kind=kind, id=MACHINE_MAX, subject=99)]))
        add(op+"-revoked", op, invocation(row(kind=kind, facts=_facts(session=False))))
    scheduled = lifecycle("schedule", invocation(row(kind=1)))["state"][0][0]
    advanced = deepcopy(scheduled)
    advanced["s"].update(checkpoint=77, due=999, cycle=8, status=2)
    add("schedule-dedup-origin-not-current", "schedule", invocation(row(kind=1), [advanced]))
    add("queue-global-ordinal-other-owner", "enqueue", invocation(row(), [row(id=1, subject=99, ordinal=11)]))
    add("queue-ordinal-exhausted", "enqueue", invocation(row(), [row(id=1, ordinal=MACHINE_MAX)]))
    for key in ([], list(b"x"*129), [256]):
        add("queue-invalid-key-"+str(len(key))+"-"+str(key[:1]), "enqueue", invocation(row(key_bytes=key)))
    add("queue-version", "enqueue", invocation(row(version=2)))
    add("status-missing", "status", invocation())
    add("status-stale-history-readable", "status", invocation(rows=[row(status=2, output=[94, 6, 0])], history=[99]))
    add("status-owner-denied", "status", invocation(rows=[row(subject=99)]))
    add("status-current-read-denied", "status", invocation(rows=[row(facts=_facts(row=_row(policy=False)))]))
    add("queue-empty-claim", "claim", invocation())
    add("queue-deadline-invalid-empty", "claim", invocation(req=request(duration=0)))
    head = row(id=10, ordinal=0, due=99)
    later = row(id=1, ordinal=1, due=0)
    other = row(id=11, ordinal=2, due=3, key_bytes=list(b"other"))
    add("queue-future-head-blocks-lower-id", "claim", invocation(rows=[later, other, head]))
    add("queue-order-due-then-ordinal", "claim", invocation(rows=[row(id=2, ordinal=9, due=1, key_bytes=[2]), row(id=3, ordinal=4, due=1, key_bytes=[3])]))
    add("job-order-due-then-id", "claim", invocation(row(kind=1), [row(kind=1, id=9), row(kind=1, id=2)]))
    add("job-cancel-future-cleanup", "claim", invocation(row(kind=1), [row(kind=1, status=4, expires=10, due=999)]))
    for count in (127, 128):
        dead = [row(id=i, ordinal=i, attempts=3, key_bytes=list(str(i).encode())) for i in range(count)]
        add("queue-cleanup-bound-"+str(count), "claim", invocation(rows=dead+[row(id=999, ordinal=count, key_bytes=[255])]))
    add("cleanup-later-error-rolls-back", "claim", invocation(rows=[row(id=1, ordinal=0, attempts=3), row(id=2, ordinal=1, history_bytes=[99])]))
    add("queue-token-exhausted", "claim", invocation(rows=[row(token=MACHINE_MAX)]))
    add("queue-last-token", "claim", invocation(rows=[row(token=MACHINE_MAX-1)], req=request(duration=MAX_DURATION, leaseBase=MACHINE_MAX-MAX_DURATION)))
    add("outbox-fresh", "from_outbox", invocation(events=[event()]))
    add("outbox-duplicate", "from_outbox", invocation(rows=lifecycle("enqueue", invocation())["state"][0], events=[event()]))
    add("outbox-conflict-no-delivery", "from_outbox", invocation(rows=[row(payload=99)], events=[event()]))
    add("outbox-source-revoked", "from_outbox", invocation(events=[event(facts=_facts(session=False))]))
    add("outbox-target-revoked", "from_outbox", invocation(events=[event(row(facts=_facts(session=False)))]))
    add("outbox-principal-revoked-absent", "from_outbox", invocation(row(facts=_facts(session=False))))
    add("outbox-principal-revoked-invalid-event", "from_outbox",
        invocation(row(facts=_facts(session=False)), event_id=[]))
    add("outbox-ancestor-revoked-absent", "from_outbox", invocation(row(facts=_facts(ancestry=[False]))))
    add("outbox-target-denied-does-not-precede-absent", "from_outbox",
        invocation(row(facts=_facts(row=_row(policy=False)))))
    add("outbox-missing-target-does-not-precede-absent", "from_outbox",
        invocation(row(facts=_facts(row=_row(exists=False)))))
    add("enqueue-principal-revoked-before-version", "enqueue",
        invocation(row(version=2, facts=_facts(session=False))))
    add("compensation-begin", "request_compensation", invocation(row(kind=1), [row(kind=1, status=2, attempts=2)]))
    add("compensation-not-done", "request_compensation", invocation(row(kind=1), [row(kind=1)]))
    add("compensation-undeclared", "request_compensation", invocation(row(kind=1), [row(kind=1, status=2, compensation=None)]))
    add("compensation-periodic", "request_compensation", invocation(row(kind=1), [row(kind=1, status=2, period=60000)]))
    add("compensation-claim", "claim", invocation(row(kind=1), [row(kind=1, status=7)]))
    add("compensation-expired-reclaim", "claim", invocation(row(kind=1), [row(kind=1, status=6, expires=10)]))
    add("claim-revoked-even-empty", "claim", invocation(row(facts=_facts(session=False))))
    add("status-revoked-before-missing", "status", invocation(row(facts=_facts(session=False))))
    for op, wr, orders in (("ack", row(status=1, token=1, expires=20), [100, 0, 0]),
                           ("finish", row(kind=1, status=1, token=1, expires=20), [94, 6, 0]),
                           ("compensate", row(kind=1, status=6, token=1, expires=20), [94, 0, 6])):
        old = work_state(wr, orders)
        for publish in (False, True):
            cases.append(final_case(op+"-fresh"+str(publish), op, old, final_request(), publish=publish))
            cases.append(final_case(op+"-expired"+str(publish), op, old, final_request(request=request(token=1, finalNow=20)), publish=publish))
            cases.append(final_case(op+"-revoked"+str(publish), op, old, final_request(facts=_facts(session=False)), publish=publish))
            ident = effect_identity(op, wr)
            historic = work_state(wr, [80, 20, 0], [[ident, [94, 6, 0]]])
            cases.append(final_case(op+"-receipt-replay-terminal-update"+str(publish), op, historic, final_request(), publish=publish))
            conflicting = deepcopy(ident)
            conflicting[4] += 1
            cases.append(final_case(op+"-receipt-identity-conflict"+str(publish), op, work_state(wr, orders, [[conflicting, orders]]), final_request(), publish=publish))
            expired = final_request(request=request(token=1, now=19, finalNow=20))
            unfunded = work_state(wr, {"ack": [0, 0, 100], "finish": [100, 0, 0], "compensate": [100, 0, 0]}[op])
            cases.append(final_case(op+"-effect-error-before-final-expiry"+str(publish),
                                    op, unfunded, expired, publish=publish))
            cases.append(final_case(op+"-identity-conflict-before-final-expiry"+str(publish),
                                    op, work_state(wr, orders, [[conflicting, orders]]), expired, publish=publish))
            cases.append(final_case(op+"-successful-effect-final-expiry-rolls-back"+str(publish),
                                    op, old, expired, publish=publish))
            cases.append(final_case(op+"-successful-replay-final-expiry-rolls-back"+str(publish),
                                    op, historic, expired, publish=publish))
    cases.append(final_case("ack-unaudited", "ack", work_state(), final_request(), audited=False))
    cases.append(final_case("ack-unaudited-publish", "ack", work_state(), final_request(), audited=False, publish=True))
    cases.append(final_case("effect-precondition-no-partial-audit", "ack", work_state(orders=(0, 0, 100)), final_request(), publish=True))
    cases.append(final_case("periodic-finish-origin-reset", "finish", work_state(row(kind=1, status=1, token=1, expires=20, period=60000, origin=3), (94, 6, 0)), final_request(), publish=True))
    periodic = row(kind=1, status=1, token=1, expires=20, period=1, due=MACHINE_MAX)
    combined = final_request(request=request(token=1, now=19, finalNow=20))
    for publish in (False, True):
        cases.append(final_case("periodic-effect-error-before-overflow-and-expiry"+str(publish),
                                "finish", work_state(periodic, [100, 0, 0]), combined, publish=publish))
        cases.append(final_case("periodic-overflow-before-final-expiry"+str(publish),
                                "finish", work_state(periodic, [94, 6, 0]), combined, publish=publish))
        conflict = effect_identity("finish", periodic)
        conflict[4] += 1
        cases.append(final_case("periodic-receipt-conflict-before-overflow"+str(publish), "finish",
                                work_state(periodic, [94, 6, 0], [[conflict, [94, 0, 6]]]), combined, publish=publish))
    return cases


def check_work_lifecycle(root, output, lean, environment, manifest, execute, require):
    root, output = Path(root).resolve(), Path(output).resolve()
    directory = output / "work_lifecycle"
    corpus = directory / "corpus"
    corpus.mkdir(parents=True)
    report = {"sources": {}, "artifacts": {}, "receipts": {}, "programs": [], "cases": [],
              "sequences": [], "completed": False,
              "scope": "new domain library imported lifecycle algorithms and actual Orders effect/inbox/audit/terminal-state local publication; not the old 876 Work cases",
              "premises": ["authentic current complete snapshot and descriptor binding", "injective scalar/UTF-8/JSON adapters",
                           "SQL uniqueness and BEGIN IMMEDIATE serialization", "SQLite rollback/durability and external acknowledgement",
                           "pinned Lean/Lake/C reference compiler and generated Rust/BigUint/Arc/JSON toolchain; finite agreement is not universal native refinement"],
              "production_limits": {"machine_max": MACHINE_MAX, "lease_ms": MAX_DURATION, "cleanup": 128},
              "cost_units": "CEK steps and cumulative logical cells, not physical execution time or memory"}
    manifest["work_lifecycle_clients"] = report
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
        destination = directory / "frozen" / relative
        destination.parent.mkdir(parents=True, exist_ok=True)
        destination.write_bytes(data)
        artifact(destination)
        return data
    cases = fixtures()
    report["fixture_count"] = len(cases)
    report["planned_fixture_budget_cases"] = sum(7 if case.get("publication") else 4 for case in cases)
    compact_save(directory / "fixtures.json", cases)
    checkpoint()
    for relative in ("proofs/work_lifecycle_checks.py", "proofs/work_checks.py", "proofs/domain_checks.py",
                     "proofs/value_checks.py", "proofs/storage_checks.py", "proofs/reference_build.py", "proofs/lean-toolchain",
                     "bootstrap_support/evidence.py", "runtime/src/work.rs", "examples/durable-orders.ral"):
        freeze(relative)
    freeze("proofs/native_build.py")
    (corpus / "rt.rs").write_bytes(freeze("proofs/native_runtime.rs"))
    (corpus / "runtime").mkdir(exist_ok=True)
    for name in ("Cargo.toml", "Cargo.lock", "runtime/Cargo.toml"):
        (corpus / name).write_bytes(freeze("proofs/native/"+name))
    pending, seen = ["Ral.WorkLifecycleRun"], set()
    while pending:
        module = pending.pop()
        if module in seen:
            continue
        seen.add(module)
        data = freeze("proofs/"+module.replace(".", "/")+".lean")
        compiled = output / (module.replace(".", "/")+".lean")
        require(compiled.is_file() and compiled.read_bytes() == data, "work lifecycle compiled source mismatch: "+module)
        for imports in re.findall(r"^import\s+([^\n]+)", data.decode(), re.MULTILINE):
            pending.extend(name for name in imports.split() if name.startswith("Ral."))
    def command(name, argv, timeout=None):
        timeout = command_timeout(manifest, timeout)
        name = "work_lifecycle_"+name
        report["active_command"] = {"name": name, "argv": list(map(str, argv)), "timeout": timeout}
        checkpoint()
        try:
            receipt = execute(name, argv, timeout=timeout)
            report["receipts"][name] = receipt
        except Exception as error:
            report["command_exception"] = {"name": name, "type": type(error).__name__, "message": str(error)}
            raise
        finally:
            for path in sorted((output / "commands" / name).rglob("*")):
                if path.is_file():
                    artifact(path)
            checkpoint()
        require(receipt["returncode"] == 0, "work lifecycle command failed: "+name)
        report.pop("active_command", None)
        return receipt
    def json_command(name, argv):
        command(name, argv)
        actual = "work_lifecycle_"+name
        result_value = json.loads((output / "commands" / actual / "stdout").read_text())
        require(isinstance(result_value, dict), "work lifecycle omitted JSON object: "+actual)
        return result_value
    from proofs.reference_build import compile_reference
    report["reference_build"] = compile_reference(
        root, output, lean, "Ral.WorkLifecycleRun", command, require, artifact)
    runner = report["reference_build"]["argv"]
    checkpoint()
    schemas, modules, dispatch, lengths = {}, [], [], []
    for client in OPERATIONS:
        emitted = json_command("emit_"+client, runner+["--emit", client])
        require(emitted.get("status") == "compiled" and emitted.get("renderer_checked") is True,
                "work lifecycle renderer rejected: "+client)
        schemas[client] = emitted["schema"]
        (corpus / (client+".rs")).write_text(emitted["program"])
        compact_save(corpus / (client+".json"), emitted["schema"])
        artifact(corpus / (client+".rs"))
        lengths.append(len(emitted["program"]))
        report["programs"].append({"client": client, "source_bytes": len(emitted["program"])})
        modules.append((client, client + ".rs"))
        dispatch.append(f'        "{client}" => rt::run_cli_args({client}::entry, include_str!("{client}.json"), &args[1..]),')
    modules = stage_native_modules(
        corpus, modules, command, require, artifact, "work_lifecycle",
        recursion_limit=max(lengths) + 256)
    (corpus / "main.rs").write_text('#![recursion_limit = "'+str(max(lengths)+256)+'"]\nuse ral_native_runtime as rt;\n'+
        '\n'.join(modules)+'\nfn main() {\n    let args: Vec<String> = std::env::args().skip(1).collect();\n'+
        '    if args.len() != 4 { std::process::exit(2); }\n    match args[0].as_str() {\n'+
        '\n'.join(dispatch)+'\n        _ => std::process::exit(2),\n    }\n}\n')
    for filename in ("main.rs", "rt.rs", "Cargo.toml", "Cargo.lock", "runtime/Cargo.toml"):
        artifact(corpus / filename)
    target = corpus / "target"
    command("native_build", ["cargo", "build", "--jobs", "4", "--locked", "--offline", "--manifest-path",
            str(corpus / "Cargo.toml"), "--target-dir", str(target)], timeout=600)
    binary = target / "debug/ral-native"
    require(binary.is_file(), "work lifecycle native executable missing")
    artifact(binary)
    next_case = 0
    def exercise(case):
        nonlocal next_case
        client, fixture, memory = case["client"], case["name"], case["memory"]
        name = str(next_case) + "-" + fixture
        next_case += 1
        schema = schemas[client]
        path = directory / "worlds" / (name+".json")
        path.parent.mkdir(exist_ok=True)
        events = ["unit", "unit"]
        require(len(schema["store"]) == len(memory), "work lifecycle memory shape: "+name)
        compact_save(path, {"memory": list(map(list, zip(schema["store"], memory))), "event": "Unit", "events": events})
        report["active_fixture"] = {"name": name, "client": client, "world": str(path.relative_to(output))}
        checkpoint()
        cost = json_command("cost_"+name, runner+["--cost", client, str(path)])
        steps, cells = cost["steps"], cost["cells"]
        require(type(steps) is int and type(cells) is int and steps > 0 and cells > 0, "invalid lifecycle costs")
        modes = [("exact", steps, cells), ("spare", steps+17, cells+19),
                 ("short_steps", steps-1, cells), ("short_cells", steps, cells-1)]
        if case.get("publication"):
            modes.extend([("before_put", cost["before_put_steps"], cells),
                          ("after_put", cost["after_put_steps"], cells),
                          ("publication_cells", steps, cost["publication_cells"])])
        exact = None
        # Independent executions retain an individual 180-second deadline;
        # batching their combined work would impose a stricter aggregate limit.
        for mode, supplied_steps, supplied_cells in modes:
            label = name+"_"+mode
            native = json_command("native_"+label, [str(binary), client, str(path), str(supplied_steps), str(supplied_cells)])
            model = json_command("reference_"+label, runner+[client, str(path), str(supplied_steps), str(supplied_cells)])
            report["cases"].append({"name": label, "fixture": fixture, "client": client, "budget": [supplied_steps, supplied_cells],
                                    "exact_cost": cost, "native_stdout": "commands/work_lifecycle_native_"+label+"/stdout",
                                    "reference_stdout": "commands/work_lifecycle_reference_"+label+"/stdout"})
            checkpoint()
            require(native == model, "work lifecycle native/reference mismatch: "+label)
            obs = native["observation"]
            require(native["status"] == "executed" and obs["events"] == events, "work lifecycle event/status mismatch: "+label)
            if mode in ("exact", "spare"):
                require(obs == {"kind": "success", "type": schema["result"], "value": case["expected"],
                                "memory": case["expected_memory"], "events": events}, "work lifecycle independent oracle mismatch: "+label)
                require([native["steps_left"], native["cells_left"]] == [supplied_steps-steps, supplied_cells-cells],
                        "work lifecycle credit mismatch: "+label)
                if mode == "exact":
                    exact = obs
            else:
                require(obs["kind"] == "resource" and obs["resource"] ==
                        ("cells" if mode in ("short_cells", "publication_cells") else "steps"), "work lifecycle refusal boundary: "+label)
                before = mode in ("before_put", "publication_cells") or not case.get("publication")
                require(obs["memory"] == (memory if before else case["expected_memory"]), "work lifecycle publication boundary: "+label)
        report.pop("active_fixture", None)
        checkpoint()
        return exact
    for case in cases:
        exercise(case)

    # Source lifecycle: native outbox handoff -> claim -> actual effect+receipt+
    # audit+terminal publication -> status. All subsequent state comes from the
    # exact native observation, never from the independent expected successor.
    seq = {"name": "native-outbox-claim-ack-status", "steps": [], "completed": False}
    report["sequences"].append(seq)
    x = invocation(events=[event()])
    for op in ("from_outbox", "claim"):
        case = life_publication(life_case("chain-"+op, op, x))
        observed = exercise(case)
        x["state"] = decode_state(observed["memory"][0])
        seq["steps"].append({"client": case["client"], "observed_state": x["state"]})
    claimed = next(r for r in x["state"][0] if r["s"]["status"] == 1)
    packed = work_state(claimed)
    req = final_request(request=request(token=claimed["s"]["token"]))
    observed = exercise(final_case("chain-ack", "ack", packed, req, publish=True))
    packed = decode_work_state(observed["memory"][0])
    seq["steps"].append({"client": "ack_publish", "observed_state": packed})
    observed = exercise(final_case("chain-ack-repeat-denied", "ack", packed, req, publish=True))
    packed = decode_work_state(observed["memory"][0])
    x["state"][0] = [packed["row"]]
    observed = exercise(life_publication(life_case("chain-status", "status", x)))
    x["state"] = decode_state(observed["memory"][0])
    seq["steps"].append({"client": "status_publish", "observed_state": x["state"]})
    seq["completed"] = True

    seq = {"name": "native-schedule-finish-compensate", "steps": [], "completed": False}
    report["sequences"].append(seq)
    x = invocation(row(kind=1))
    for op in ("schedule", "claim"):
        observed = exercise(life_publication(life_case("job-chain-"+op, op, x)))
        x["state"] = decode_state(observed["memory"][0])
        seq["steps"].append({"client": op+"_publish", "observed_state": x["state"]})
    packed = work_state(x["state"][0][0], [94, 6, 0])
    req = final_request(request=request(token=packed["row"]["s"]["token"]))
    observed = exercise(final_case("job-chain-finish", "finish", packed, req, publish=True))
    packed = decode_work_state(observed["memory"][0])
    seq["steps"].append({"client": "finish_publish", "observed_state": packed})
    x["state"][0] = [packed["row"]]
    for op in ("request_compensation", "claim"):
        observed = exercise(life_publication(life_case("job-chain-"+op, op, x)))
        x["state"] = decode_state(observed["memory"][0])
        seq["steps"].append({"client": op+"_publish", "observed_state": x["state"]})
    packed["row"] = x["state"][0][0]
    req = final_request(request=request(token=packed["row"]["s"]["token"]))
    observed = exercise(final_case("job-chain-compensate", "compensate", packed, req, publish=True))
    packed = decode_work_state(observed["memory"][0])
    seq["steps"].append({"client": "compensate_publish", "observed_state": packed})
    require(packed["orders"] == [100, 0, 0], "native compensation did not restore conserved Orders")
    require(len(packed["receipts"]) == 2 and len(packed["audits"]) == 2, "native forward/compensation identity collision")
    seq["completed"] = True
    report["completed"] = True
    checkpoint()
