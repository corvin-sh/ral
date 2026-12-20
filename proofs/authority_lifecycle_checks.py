"""Source-derived security.rs oracle and P0/native finite-agreement evidence.

No cryptographic, clock, SQL-isolation or durability theorem is asserted here.
The native successor (never the expected fixture) feeds every continuation.
The accepted identity_smoke.py and foundation contract corpus remain mandatory separate checks.
"""
from __future__ import annotations
from copy import deepcopy
import json
from pathlib import Path
import re

from bootstrap_support.evidence import digest, save, command_timeout
from proofs.native_build import stage_native_modules
from proofs.domain_checks import _bool, _list, _nat, _pair
from proofs.value_checks import _natural
from proofs.work_checks import _decode_natural
from proofs.work_lifecycle_checks import product, parts, sequence, option, unoption, encode_bytes, decode_bytes

MAX = 2**63-1
TABLES = ("epochs", "sessions", "challenges", "capabilities", "credentials")
FIELDS = ("digest", "subject", "tenant", "role", "expires", "epoch", "revoked", "resource", "rowId", "action", "parent", "issuer")
OPERATIONS = ("authorize", "authorize_row", "authorize_named", "create_session", "end_session", "revoke_all",
              "challenge", "consume_challenge", "delegate_row", "delegate_named", "revoke_capability", "rotate_credential",
              "authenticate", "invalidate_after_restore", "derive_authority", "disclose_after_history")


def token(n):
    return list(n.to_bytes(32, "big"))


def text(s):
    return list(s.encode())


def signed(n):
    return _pair(_bool(n < 0), _natural(abs(n)))


def decode_signed(v):
    sign, magnitude = parts(v, 2)
    return (-1 if sign == ["left", "unit"] else 1) * _decode_natural(magnitude)


def entry(**kw):
    return {"digest": token(1), "subject": 1, "tenant": 10, "role": 2, "expires": 10000,
            "epoch": 0, "revoked": 0, "resource": [], "rowId": 0, "action": [], "parent": None, "issuer": None} | kw


def principal(**kw):
    return {"kind": 2, "digest": token(1), "subject": 1, "tenant": 10, "role": 2, "expires": 10000} | kw


def bearer(kind, key):
    return principal(kind=kind, digest=key, subject=0, tenant=0, role=0, expires=None)


def state(**kw):
    return {name: [] for name in TABLES} | kw


def descriptor(**kw):
    return {"resource": text("Inventory"), "owner": 1, "tenant": 10,
            "policies": [[2, text("read"), None], [2, text("write"), None], [1, text("read"), [2, 5]]],
            "roles": [2], "values": [[0, 1], [1, 10], [2, 5]]} | kw


def request(**kw):
    return {"principal": principal(), "preTime": 10, "authTime": 11, "expiryTime": 12, "finalTime": 13,
            "accessTime": 12, "fresh": token(2), "target": token(2), "descriptor": descriptor(),
            "rowId": 1, "action": text("read"), "seconds": 60} | kw


def invocation(s=None, **kw):
    return {"state": state() if s is None else s, "request": request(**kw)}


def encode_entry(r):
    return product(*[encode_bytes(r[f]) if f in ("digest", "resource", "action") else
                     option(r[f], encode_bytes) if f in ("parent", "issuer") else signed(r[f]) for f in FIELDS])


def decode_entry(v):
    return {f: decode_bytes(raw) if f in ("digest", "resource", "action") else
            unoption(raw, decode_bytes) if f in ("parent", "issuer") else decode_signed(raw)
            for f, raw in zip(FIELDS, parts(v, len(FIELDS)))}


def encode_state(s):
    return product(_list([product(*[signed(r[f]) for f in ("subject", "tenant", "epoch", "disabled")]) for r in s["epochs"]]),
                   *[_list(list(map(encode_entry, s[name]))) for name in TABLES[1:]])


def decode_state(v):
    tables = parts(v, 5)
    result = {"epochs": [dict(zip(("subject", "tenant", "epoch", "disabled"), map(decode_signed, parts(r, 4))))
                         for r in sequence(tables[0])]}
    result.update({name: list(map(decode_entry, sequence(raw))) for name, raw in zip(TABLES[1:], tables[1:])})
    return result


def encode_principal(p):
    return product(_nat(p["kind"]), encode_bytes(p["digest"]), signed(p["subject"]), signed(p["tenant"]),
                   signed(p["role"]), option(p["expires"], signed))


def encode_auth(p, s, time):
    return product(encode_principal(p), encode_state(s), _natural(time))


def encode_descriptor(d):
    policies = [product(signed(role), encode_bytes(action), option(attribute, lambda x: _pair(_nat(x[0]), signed(x[1]))))
                for role, action, attribute in d["policies"]]
    return product(encode_bytes(d["resource"]), option(d["owner"], signed), option(d["tenant"], signed),
                   _list(policies), _list(list(map(signed, d["roles"]))),
                   _list([_pair(_nat(index), signed(value)) for index, value in d["values"]]))


def encode_request(q):
    return product(encode_principal(q["principal"]), *[_natural(q[f]) for f in ("preTime", "authTime", "expiryTime", "finalTime", "accessTime")],
                   encode_bytes(q["fresh"]), encode_bytes(q["target"]), encode_descriptor(q["descriptor"]),
                   signed(q["rowId"]), encode_bytes(q["action"]), _natural(q["seconds"]))


def encode_input(x):
    return _pair(encode_state(x["state"]), encode_request(x["request"]))


def encode_result(r):
    return product(_nat(r["code"]), encode_state(r["state"]), option(r["output"], encode_entry))


def decode_result(v):
    code, s, out = parts(v, 3)
    return {"code": code[1], "state": decode_state(s), "output": unoption(out, decode_entry)}


class Denied(Exception):
    def __init__(self, code):
        self.code = code


def need(test, code):
    if not test:
        raise Denied(code)


def lookup(rows, key):
    return next((r for r in rows if r["digest"] == key), None)


def epoch(s, subject, tenant):
    r = next((r for r in s["epochs"] if (r["subject"], r["tenant"]) == (subject, tenant)), None)
    if r is None:
        return 0
    need(r["disabled"] != 1, 401)
    need(r["disabled"] == 0, 500)
    return r["epoch"]


def identity(r, current_epoch, bearer_key=None, capability=None):
    return entry(digest=[], subject=r["subject"], tenant=r["tenant"], role=r["role"], expires=r["expires"],
                 epoch=current_epoch, issuer=bearer_key, parent=capability)


def credential(s, key, now):
    r = lookup(s["credentials"], key)
    if r is None:
        return None
    need(r["revoked"] == 0 and r["expires"] > now, 401)
    return identity(r, epoch(s, r["subject"], r["tenant"]), key)


def issuer_live(s, key, sessions):
    if key is None:
        return True
    return all(r is None or r["revoked"] == 0 for r in
               [lookup(s["credentials"], key)] + ([lookup(s["sessions"], key)] if sessions else []))


def authenticate(p, s, now):
    kind, key = p["kind"], p["digest"]
    if kind == 1:
        r = dict(p, tenant=0, role=0, expires=MAX)
        return identity(r, epoch(s, p["subject"], 0))
    if kind == 2:
        need(p["expires"] is None or p["expires"] > now, 401)
        need(issuer_live(s, key, False), 401)
        return identity(dict(p, expires=MAX if p["expires"] is None else p["expires"]), epoch(s, p["subject"], p["tenant"]), key)
    if kind == 3:
        c = credential(s, key, now)
        if c is not None:
            return c
        r = lookup(s["sessions"], key)
        need(r is not None, 401)
        need(r["revoked"] == 0 and r["expires"] > now, 401)
        need(r["epoch"] == epoch(s, r["subject"], r["tenant"]), 401)
        need(issuer_live(s, r["issuer"], False), 401)
        return identity(r, r["epoch"], key)
    if kind == 4:
        r = lookup(s["capabilities"], key)
        need(r is not None, 401)
        need(r["revoked"] == 0 and r["expires"] > now, 401)
        need(r["epoch"] == epoch(s, r["subject"], r["tenant"]), 401)
        parent = key
        for _ in range(16):
            if parent is None:
                break
            a = lookup(s["capabilities"], parent)
            need(a is not None, 500)
            need(a["revoked"] == 0 and a["expires"] > now and
                 all(a[f] == r[f] for f in ("subject", "tenant", "role", "epoch")), 401)
            need(issuer_live(s, a["issuer"], True), 401)
            parent = a["parent"]
        need(parent is None, 401)
        return identity(r, r["epoch"], capability=key)
    raise Denied(401)


def scope(s, who, resource, row_id, action):
    if who["parent"] is None:
        return
    r = lookup(s["capabilities"], who["parent"])
    need(r is not None, 500)
    need(r["resource"] == resource and r["rowId"] == row_id and
         (r["action"] == action or r["action"] == text("write") and action == text("read")), 403)


def protected(d):
    return d["owner"] is not None or d["tenant"] is not None or bool(d["policies"])


def row_access(s, who, q):
    d = q["descriptor"]
    need(protected(d), 403)
    need(d["owner"] is None or d["owner"] == who["subject"], 403)
    need(d["tenant"] is None or d["tenant"] == who["tenant"], 403)
    need(not d["policies"] or any(role == who["role"] and action == q["action"] and
         (attr is None or attr in d["values"]) for role, action, attr in d["policies"]), 403)
    scope(s, who, d["resource"], q["rowId"], q["action"])


def named_access(s, who, q):
    d = q["descriptor"]
    need(who["role"] in d["roles"], 403)
    scope(s, who, d["resource"], 0, q["action"])


def depth(s, parent):
    for _ in range(15):
        if parent is None:
            return
        a = lookup(s["capabilities"], parent)
        need(a is not None, 500)
        parent = a["parent"]
    need(parent is None, 403)


def invalidate(s):
    if any(r["epoch"] < 0 or r["epoch"] >= MAX for r in s["epochs"]):
        return None
    return state(epochs=[dict(r, epoch=r["epoch"]+1) for r in s["epochs"]])


def oracle(op, x):
    original, q = x["state"], x["request"]
    s, p, out = deepcopy(original), q["principal"], None
    try:
        if op == "authorize_row":
            need(protected(q["descriptor"]), 403)
        if op in ("create_session", "revoke_all", "challenge", "consume_challenge"):
            need(p["kind"] != 4, 403)
        if op == "end_session":
            need(p["kind"] == 3, 403)
        if op == "rotate_credential":
            need(p["kind"] in (2, 3), 403)
        if op in ("create_session", "rotate_credential") and p["kind"] == 3:
            need(credential(s, p["digest"], q["preTime"]) is not None, 403)
        if op == "delegate_named":
            need(1 <= q["seconds"] <= 3600, 403)
        who = authenticate(p, s, q["authTime"])
        if op in ("authorize", "authorize_row", "authorize_named"):
            if op == "authorize_row":
                row_access(s, who, q)
            if op == "authorize_named":
                named_access(s, who, q)
            out = who
        elif op == "end_session":
            r = lookup(s["sessions"], p["digest"])
            need(r is not None, 403)
            r["revoked"] = 1
        elif op == "revoke_all":
            need(who["epoch"] < MAX, 500)
            r = next((r for r in s["epochs"] if (r["subject"], r["tenant"]) == (who["subject"], who["tenant"])), None)
            if r is None:
                s["epochs"].insert(0, {"subject": who["subject"], "tenant": who["tenant"], "epoch": who["epoch"]+1, "disabled": 0})
            else:
                r["epoch"] = who["epoch"]+1
        elif op == "consume_challenge":
            r = lookup(s["challenges"], q["target"])
            need(r is not None and all(r[f] == who[f] for f in ("subject", "tenant", "epoch")) and r["expires"] > q["finalTime"], 403)
            s["challenges"].remove(r)
        elif op == "revoke_capability":
            r = lookup(s["capabilities"], q["target"])
            need(r is not None and all(r[f] == who[f] for f in ("subject", "tenant")), 403)
            need(who["parent"] is None or r["digest"] == who["parent"] or r["parent"] == who["parent"], 403)
            r["revoked"] = 1
        elif op in ("create_session", "challenge", "rotate_credential", "delegate_row", "delegate_named"):
            if op == "delegate_row":
                need(q["descriptor"]["resource"] and q["rowId"] >= 0 and q["action"] in (text("read"), text("write")) and 1 <= q["seconds"] <= 3600, 400)
                need(protected(q["descriptor"]), 403)
                row_access(s, authenticate(p, s, q["accessTime"]), q)
            if op == "delegate_named":
                named_access(s, who, q)
                depth(s, who["parent"])
            duration = {"create_session": 3600, "challenge": 300, "rotate_credential": 86400}.get(op, q["seconds"])
            need(q["expiryTime"]+duration <= MAX, 500)
            expires = min(q["expiryTime"]+duration, who["expires"])
            if op == "create_session":
                need(expires > q["finalTime"], 401)
            if op == "delegate_row":
                depth(s, who["parent"])
            target = {"create_session": "sessions", "challenge": "challenges", "rotate_credential": "credentials"}.get(op, "capabilities")
            if op == "rotate_credential":
                r = lookup(s["credentials"], p["digest"])
                if r is None:
                    r = entry(digest=p["digest"], subject=who["subject"], tenant=who["tenant"], role=who["role"], expires=who["expires"], revoked=1)
                    s["credentials"].insert(0, r)
                else:
                    need(r["revoked"] == 0, 401)
                    r["revoked"] = 1
            need(lookup(s[target], q["fresh"]) is None, 409)
            out = entry(digest=q["fresh"], subject=who["subject"], tenant=who["tenant"],
                        role=0 if op == "challenge" else who["role"], expires=expires,
                        epoch=0 if op == "rotate_credential" else who["epoch"],
                        issuer=None if op in ("challenge", "rotate_credential") else who["issuer"])
            if target == "capabilities":
                out.update(resource=q["descriptor"]["resource"], rowId=0 if op == "delegate_named" else q["rowId"], action=q["action"], parent=who["parent"])
            s[target].insert(0, out)
        else:
            raise ValueError(op)
        return {"code": 0, "state": s, "output": out}
    except Denied as failure:
        return {"code": failure.code, "state": deepcopy(original), "output": None}


def case(name, op, x):
    if op == "invalidate_after_restore":
        return {"name": name, "client": op, "input": encode_state(x), "expected": option(invalidate(x), encode_state)}
    if op == "authenticate":
        p, s, time = x
        try:
            expected = ["right", encode_entry(authenticate(p, s, time))]
        except Denied as failure:
            expected = ["left", _nat(failure.code)]
        return {"name": name, "client": op, "input": encode_auth(p, s, time), "expected": expected}
    if op == "derive_authority":
        expected = _bool(oracle("authorize_row", x)["code"] == 0)
        return {"name": name, "client": op, "input": encode_input(x), "expected": expected}
    if op == "disclose_after_history":
        request_input, old, current = x
        result = oracle("authorize_row", request_input)
        error = result["code"] or (409 if old != current else 0)
        expected = ["left", _nat(error)] if error else ["right", option(result["output"], encode_entry)]
        return {"name": name, "client": op, "input": product(encode_input(request_input), encode_bytes(old), encode_bytes(current)), "expected": expected}
    return {"name": name, "client": op, "input": encode_input(x), "expected": encode_result(oracle(op, x))}


def fixtures():
    rows = []
    def add(name, op, s=None, **q):
        rows.append(case(name, op, invocation(s, **q)))
    for op in OPERATIONS[:12]:
        add("anonymous-"+op, op, principal=principal(kind=0))
        add("scoped-"+op, op)
    add("foreign-tenant", "authorize_row", principal=principal(tenant=20))
    add("foreign-subject", "authorize_row", principal=principal(subject=2))
    add("policy-reader-allowed", "authorize_row", principal=principal(role=1))
    add("policy-attribute-changed", "authorize_row", principal=principal(role=1), descriptor=descriptor(values=[[0, 1], [1, 10], [2, 4]]))
    add("policy-only-table", "authorize_row", descriptor=descriptor(owner=None, tenant=None))
    add("unprotected-before-anonymous", "authorize_row", principal=principal(kind=0), descriptor=descriptor(owner=None, tenant=None, policies=[]))
    add("empty-named-roles", "authorize_named", descriptor=descriptor(roles=[]))
    for value in (0, 1, 2):
        add("disabled-"+str(value), "authorize", state(epochs=[dict(subject=1, tenant=10, epoch=0, disabled=value)]))
    for value in (-1, MAX-1, MAX):
        s = state(epochs=[dict(subject=1, tenant=10, epoch=value, disabled=0)])
        add("revoke-epoch-"+str(value), "revoke_all", s)
        rows.append(case("restore-epoch-"+str(value), "invalidate_after_restore", s))
    for op in ("create_session", "challenge", "rotate_credential", "delegate_row", "delegate_named"):
        add("overflow-"+op, op, expiryTime=MAX)
        add("clamped-"+op, op, principal=principal(expires=14))
    add("final-session-expiry", "create_session", principal=principal(expires=13), finalTime=13)
    add("second-row-auth-expiry", "delegate_row", principal=principal(expires=12), accessTime=12)
    add("scoped-no-expiry-at-max", "authorize", principal=principal(expires=None), authTime=MAX)
    for n in (0, 3600, 3601):
        add("named-duration-"+str(n), "delegate_named", seconds=n)
        add("row-duration-"+str(n), "delegate_row", seconds=n)
    for n in (1, 15, 16, 17):
        caps = [entry(digest=token(100+i), resource=text("Inventory"), rowId=1, action=text("write"), parent=None if i == 0 else token(99+i)) for i in range(n)]
        p = bearer(4, caps[-1]["digest"])
        add("depth-auth-"+str(n), "authorize_row", state(capabilities=caps), principal=p)
        add("depth-delegate-"+str(n), "delegate_row", state(capabilities=caps), principal=p)
    root = entry(digest=token(100), resource=text("Inventory"), rowId=1, action=text("write"), issuer=token(1))
    child = entry(digest=token(101), resource=text("Inventory"), rowId=1, action=text("read"), parent=token(100))
    for field, value in (("revoked", 1), ("expires", 11), ("tenant", 20), ("role", 1), ("epoch", 1)):
        add("ancestor-"+field, "authorize", state(capabilities=[dict(root, **{field: value}), child]), principal=bearer(4, child["digest"]))
    add("ancestor-issuer-revoked", "authorize", state(capabilities=[root, child], credentials=[entry(revoked=1)]), principal=bearer(4, child["digest"]))
    add("missing-parent", "authorize", state(capabilities=[child]), principal=bearer(4, child["digest"]))
    add("cyclic-parent", "authorize", state(capabilities=[dict(root, parent=child["digest"]), child]), principal=bearer(4, child["digest"]))
    add("read-cannot-write", "authorize_row", state(capabilities=[root, child]), principal=bearer(4, child["digest"]), action=text("write"))
    add("foreign-row", "authorize_row", state(capabilities=[root, child]), principal=bearer(4, child["digest"]), rowId=2)
    add("scope-escalation", "delegate_row", state(capabilities=[root, child]), principal=bearer(4, child["digest"]), action=text("write"))
    for target in (root["digest"], child["digest"], token(102)):
        grandchild = dict(child, digest=token(102), parent=child["digest"])
        add("child-revoke-"+str(target[-1]), "revoke_capability", state(capabilities=[root, child, grandchild]), principal=bearer(4, child["digest"]), target=target)
    add("revoke-grandchild-denied", "revoke_capability", state(capabilities=[root, child, dict(child, digest=token(102), parent=child["digest"])]), principal=bearer(4, root["digest"]), target=token(102))
    session = entry(digest=token(2), issuer=token(1))
    for op in ("create_session", "rotate_credential"):
        add("session-cannot-"+op, op, state(sessions=[session]), principal=bearer(3, session["digest"]))
        add("rotated-can-"+op, op, state(credentials=[dict(session, issuer=None)]), principal=bearer(3, session["digest"]), fresh=token(3))
    add("revoked-credential-before-session-fallback", "authorize", state(credentials=[dict(session, revoked=1, issuer=None)], sessions=[session]), principal=bearer(3, session["digest"]))
    add("session-issuer-revocation", "authorize", state(sessions=[session], credentials=[entry(revoked=1)]), principal=bearer(3, session["digest"]))
    add("rotation-collision-rolls-back-original", "rotate_credential", state(credentials=[entry(digest=token(2))]))
    add("rotation-self-collision", "rotate_credential", fresh=token(1))
    for changed in ({"tenant": 20}, {"subject": 2}, {"epoch": 1}, {"expires": 13}):
        add("challenge-mismatch-"+next(iter(changed)), "consume_challenge", state(challenges=[entry(digest=token(2), role=0, **changed)]))
    full = state(epochs=[dict(subject=1, tenant=10, epoch=5, disabled=1)], sessions=[session], challenges=[entry(role=0)], capabilities=[root, child], credentials=[entry()])
    rows.append(case("restore-clears-all-preserves-disabled", "invalidate_after_restore", full))
    rows.append(case("direct-auth", "authenticate", (principal(), state(), 10)))
    for p in (principal(), principal(tenant=20), principal(kind=0)):
        x = invocation(principal=p)
        rows.append(case("derived-"+str(p["kind"])+"-"+str(p["tenant"]), "derive_authority", x))
        rows.append(case("history-order-"+str(p["kind"])+"-"+str(p["tenant"]), "disclose_after_history", (x, text("old"), text("new"))))
    return rows


def check_authority_lifecycle(root, output, lean, environment, manifest, execute, require):
    root, output = Path(root).resolve(), Path(output).resolve()
    directory = output / "authority_lifecycle"
    corpus = directory / "corpus"
    corpus.mkdir(parents=True)
    report = {"sources": {}, "artifacts": {}, "receipts": {}, "programs": [], "cases": [],
              "sequences": [], "completed": False,
              "scope": "security.rs local algorithms; old accepted native identity corpus remains separate and mandatory",
              "premises": ["authentic complete unique-key SQL snapshots", "canonical signed-i64 and digest byte adapters",
                           "source-bound descriptor/role lists and current row values", "clock observations at each indicated call site",
                           "SHA-256 correspondence and RNG token freshness", "SQL isolation, rollback, commit durability",
                           "pinned Lean/C/Rust/native runtime; finite agreement is not universal native refinement"],
              "production_limits": {"i64_max": MAX, "ancestry_links": 16, "delegation_parent_links": 15},
              "cost_units": "P0 steps/cumulative logical cells, not physical time or memory"}
    manifest["authority_lifecycle_clients"] = report

    def checkpoint():
        save(directory / "results.json", report)

    def artifact(path):
        report["artifacts"][str(path.relative_to(output))] = digest(path.read_bytes())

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
    report["planned_fixture_budget_cases"] = 4 * len(cases)
    save(directory / "fixtures.json", cases)
    artifact(directory / "fixtures.json")
    checkpoint()
    for relative in ("proofs/authority_lifecycle_checks.py", "proofs/work_lifecycle_checks.py", "proofs/work_checks.py",
                     "proofs/domain_checks.py", "proofs/value_checks.py", "proofs/reference_build.py", "proofs/native_build.py",
                     "proofs/lean-toolchain", "bootstrap_support/evidence.py", "runtime/src/security.rs", "runtime/src/auth.rs",
                     "runtime/src/lib.rs", "tests/smoke/identity_smoke.py", "verification/verified-programming/G01/migration-inventory.json"):
        freeze(relative)
    (corpus / "rt.rs").write_bytes(freeze("proofs/native_runtime.rs"))
    (corpus / "runtime").mkdir(exist_ok=True)
    for name in ("Cargo.toml", "Cargo.lock", "runtime/Cargo.toml"):
        (corpus / name).write_bytes(freeze("proofs/native/"+name))
    pending, seen = ["Ral.AuthorityLifecycleRun"], set()
    while pending:
        module = pending.pop()
        if module in seen:
            continue
        seen.add(module)
        data = freeze("proofs/"+module.replace(".", "/")+".lean")
        compiled = output / (module.replace(".", "/")+".lean")
        require(compiled.is_file() and compiled.read_bytes() == data, "authority compiled source mismatch: "+module)
        for imports in re.findall(r"^import\s+([^\n]+)", data.decode(), re.MULTILINE):
            pending.extend(name for name in imports.split() if name.startswith("Ral."))

    def command(name, argv, timeout=None):
        timeout = command_timeout(manifest, timeout)
        name = "authority_lifecycle_"+name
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
        require(receipt["returncode"] == 0, "authority lifecycle command failed: "+name)
        report.pop("active_command", None)
        return receipt

    def json_command(name, argv):
        command(name, argv)
        value = json.loads((output / "commands" / ("authority_lifecycle_"+name) / "stdout").read_text())
        require(isinstance(value, dict), "authority omitted JSON object: "+name)
        return value

    from proofs.reference_build import compile_reference
    report["reference_build"] = compile_reference(root, output, lean, "Ral.AuthorityLifecycleRun", command, require, artifact)
    runner = report["reference_build"]["argv"]
    schemas, modules, dispatch, lengths = {}, [], [], []
    for client in OPERATIONS:
        emitted = json_command("emit_"+client, runner+["--emit", client])
        require(emitted.get("status") == "compiled" and emitted.get("renderer_checked") is True, "authority renderer rejected: "+client)
        schemas[client] = emitted["schema"]
        (corpus / (client+".rs")).write_text(emitted["program"])
        save(corpus / (client+".json"), emitted["schema"])
        artifact(corpus / (client+".rs"))
        artifact(corpus / (client+".json"))
        lengths.append(len(emitted["program"]))
        report["programs"].append({"client": client, "source_bytes": lengths[-1]})
        modules.append((client, client+".rs"))
        dispatch.append(f'        "{client}" => rt::run_cli_args({client}::entry, include_str!("{client}.json"), &args[1..]),')
    modules = stage_native_modules(corpus, modules, command, require, artifact, "authority_lifecycle",
                                   recursion_limit=max(lengths)+256)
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
    require(binary.is_file(), "authority lifecycle native executable missing")
    artifact(binary)

    def exercise(test):
        client, name, raw = test["client"], test["name"], test["input"]
        schema = schemas[client]
        path = directory / "worlds" / (name+".json")
        path.parent.mkdir(exist_ok=True)
        memory, events = [raw], ["unit", "unit"]
        require(len(schema["store"]) == 1, "authority schema shape: "+name)
        save(path, {"memory": [[schema["store"][0], raw]], "event": "Unit", "events": events})
        artifact(path)
        report["active_fixture"] = {"name": name, "client": client}
        checkpoint()
        cost = json_command("cost_"+name, runner+["--cost", client, str(path)])
        steps, cells = cost["steps"], cost["cells"]
        require(type(steps) is int and type(cells) is int and steps > 0 and cells > 0, "invalid authority costs")
        modes = [("exact", steps, cells), ("spare", steps+17, cells+19),
                 ("short_steps", steps-1, cells), ("short_cells", steps, cells-1)]
        budgets = directory / "worlds" / (name+"-budgets.json")
        save(budgets, [[s, c] for _, s, c in modes])
        artifact(budgets)
        references = json_command("models_"+name, runner+["--batch", client, str(path), str(budgets)])["observations"]
        require(len(references) == len(modes), "authority budget omission")
        exact = None
        for i, (mode, supplied_steps, supplied_cells) in enumerate(modes):
            label = name+"_"+mode
            native = json_command("native_"+label, [str(binary), client, str(path), str(supplied_steps), str(supplied_cells)])
            report["cases"].append({"name": label, "client": client, "budget": [supplied_steps, supplied_cells],
                                    "exact_cost": cost, "native_stdout": "commands/authority_lifecycle_native_"+label+"/stdout",
                                    "reference_stdout": "commands/authority_lifecycle_models_"+name+"/stdout", "reference_index": i})
            checkpoint()
            require(native == references[i], "authority native/reference mismatch: "+label)
            obs = native["observation"]
            require(native["status"] == "executed" and obs["memory"] == memory and obs["events"] == events,
                    "authority changed world or event history: "+label)
            if mode in ("exact", "spare"):
                require(obs == {"kind": "success", "type": schema["result"], "value": test["expected"],
                                "memory": memory, "events": events}, "authority source oracle mismatch: "+label)
                require([native["steps_left"], native["cells_left"]] == [supplied_steps-steps, supplied_cells-cells],
                        "authority credit mismatch: "+label)
                if mode == "exact":
                    exact = obs["value"]
            else:
                require(obs["kind"] == "resource" and obs["resource"] == ("steps" if mode == "short_steps" else "cells"),
                        "authority exhaustion boundary: "+label)
        report.pop("active_fixture", None)
        checkpoint()
        return exact

    for test in cases:
        exercise(test)

    chain = {"name": "native-challenge-session-delegate-revoke-rotate-restore", "steps": [], "completed": False}
    report["sequences"].append(chain)
    current = state()

    def step(label, op, **q):
        nonlocal current
        result = decode_result(exercise(case("chain-"+label, op, invocation(current, **q))))
        current = result["state"]
        chain["steps"].append({"name": label, "client": op, "observed": result})
        checkpoint()
        return result

    challenge_key = step("challenge", "challenge", fresh=token(10))["output"]["digest"]
    step("consume", "consume_challenge", target=challenge_key)
    step("consume-again", "consume_challenge", target=challenge_key)
    session_key = step("session", "create_session", fresh=token(11))["output"]["digest"]
    session_principal = bearer(3, session_key)
    cap_key = step("delegate", "delegate_row", principal=session_principal, fresh=token(12), action=text("write"))["output"]["digest"]
    child_key = step("attenuate", "delegate_row", principal=bearer(4, cap_key), fresh=token(13))["output"]["digest"]
    step("child-read", "authorize_row", principal=bearer(4, child_key))
    step("child-write-denied", "authorize_row", principal=bearer(4, child_key), action=text("write"))
    step("revoke-parent", "revoke_capability", principal=session_principal, target=cap_key)
    step("revoked-ancestor", "authorize_row", principal=bearer(4, child_key))
    step("revoke-all", "revoke_all")
    step("stale-session-epoch", "authorize", principal=session_principal)
    new_session = step("fresh-session", "create_session", fresh=token(14))["output"]["digest"]
    replacement = step("rotate", "rotate_credential", fresh=token(15))["output"]["digest"]
    step("old-scoped-denied", "authorize")
    step("old-session-issuer-denied", "authorize", principal=bearer(3, new_session))
    replacement_principal = bearer(3, replacement)
    step("replacement-live", "authorize", principal=replacement_principal)
    newer = step("rotate-again", "rotate_credential", principal=replacement_principal, fresh=token(16))["output"]["digest"]
    step("old-rotated-denied", "authorize", principal=replacement_principal)
    restored = exercise(case("chain-restore", "invalidate_after_restore", current))
    current = unoption(restored, decode_state)
    require(current is not None, "valid native restore unexpectedly refused")
    chain["steps"].append({"client": "invalidate_after_restore", "observed_state": current})
    step("post-restore-credential-denied", "authorize", principal=bearer(3, newer))
    # security.rs clears credential tombstones, not external operator config.
    # A static Scoped claim can therefore become valid again; do not silently
    # strengthen restore into revocation of every operator-provisioned secret.
    revived = step("post-restore-static-scoped-remains-accepted", "authorize")
    require(revived["code"] == 0, "source Scoped behavior after tombstone clearing changed")
    chain["completed"] = True

    chain = {"name": "native-named-scope-and-session-end", "steps": [], "completed": False}
    report["sequences"].append(chain)
    current = state()
    named = descriptor(resource=text("client/Payments"), roles=[2])
    parent_key = step("named-root", "delegate_named", descriptor=named, action=text("invoke"), fresh=token(21))["output"]["digest"]
    child_key = step("named-child", "delegate_named", principal=bearer(4, parent_key), descriptor=named, action=text("invoke"), fresh=token(22))["output"]["digest"]
    step("named-child-use", "authorize_named", principal=bearer(4, child_key), descriptor=named, action=text("invoke"))
    step("named-wrong-resource", "authorize_named", principal=bearer(4, child_key), descriptor=descriptor(resource=text("client/Other")), action=text("invoke"))
    step("named-parent-revoke-child", "revoke_capability", principal=bearer(4, parent_key), target=child_key)
    step("named-revoked-child", "authorize_named", principal=bearer(4, child_key), descriptor=named, action=text("invoke"))
    session_key = step("endable-session", "create_session", fresh=token(23))["output"]["digest"]
    step("end-session", "end_session", principal=bearer(3, session_key))
    step("ended-session-denied", "authorize", principal=bearer(3, session_key))
    chain["completed"] = True
    report["completed"] = True
    checkpoint()
