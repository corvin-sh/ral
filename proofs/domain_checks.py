"""Finite native/reference evidence for imported authority and stream decisions."""
from __future__ import annotations

import json
from pathlib import Path
import re

from bootstrap_support.evidence import digest, save, command_timeout
from proofs.native_build import stage_native_modules


def _pair(a, b):
    return ["pair", a, b]


def _nat(n):
    return ["nat", n]


def _bool(value):
    return ["left" if value else "right", "unit"]


def _list(values):
    result = ["roll", ["left", "unit"]]
    for value in reversed(values):
        result = ["roll", ["right", _pair(value, result)]]
    return result


def _row(owner=(1, 2), exists=True, policy=True):
    identity = lambda values: _pair(*map(_nat, values))
    return _pair(_pair(identity((1, 2)), identity(owner)), _pair(_bool(exists), _bool(policy)))


def _facts(session=True, row=None, ancestry=(), sources=()):
    return _pair(_bool(session), _pair(_row() if row is None else row,
                                      _pair(_list(list(map(_bool, ancestry))), _list(sources))))


def _protected(exists=True, history=None, fresh=42):
    entry = ["left", "unit"] if history is None else ["right", _pair(_bool(history[0]), _nat(history[1]))]
    return _pair(_bool(exists), _pair(entry, _nat(fresh)))


def _snapshot(values):
    read, pending, accepted, status = values
    return _pair(_nat(read), _pair(_nat(pending), _pair(_nat(accepted), _nat(status))))


def fixtures():
    rows = []
    def add(name, client, value, expected):
        rows.append({"name": name, "client": client, "value": value, "expected": expected})
    allowed = _facts()
    denied = ["left", "unit"]
    authorized = lambda value: ["right", value]
    fresh = authorized(["right", ["right", ["right", _nat(42)]]])
    replay = authorized(["right", ["right", ["left", _nat(41)]]])
    conflict = authorized(["right", ["left", "unit"]])
    missing = authorized(["left", "unit"])
    for name, facts, decision in (
        ("allow-empty", allowed, True), ("revoked-session", _facts(session=False), False),
        ("owner-mismatch", _facts(row=_row(owner=(9, 2))), False),
        ("tenant-mismatch", _facts(row=_row(owner=(1, 9))), False),
        ("authority-missing", _facts(row=_row(exists=False)), False),
        ("policy-denied", _facts(row=_row(policy=False)), False),
        ("ancestry-16", _facts(ancestry=[True]*16), True),
        ("ancestry-17", _facts(ancestry=[True]*17), False),
        ("ancestor-revoked", _facts(ancestry=[True, False, True]), False),
        ("sources-allow", _facts(sources=[_row(), _row()]), True),
        ("source-missing", _facts(sources=[_row(), _row(exists=False)]), False),
        ("source-revoked", _facts(sources=[_row(policy=False), _row()]), False),
    ):
        add("guard-"+name, "authority", facts, _bool(decision))
        add("protected-"+name, "protected", _pair(facts, _protected(history=(True, 41))),
            replay if decision else denied)
    for name, protected, expected in (
        ("fresh", _protected(), fresh), ("replay", _protected(history=(True, 41)), replay),
        ("conflict", _protected(history=(False, 41)), conflict),
        ("missing-before-replay", _protected(exists=False, history=(True, 41)), missing),
        ("missing-before-conflict", _protected(exists=False, history=(False, 41)), missing),
    ):
        add(name, "protected", _pair(allowed, protected), expected)
        add("denied-"+name, "protected", _pair(_facts(session=False), protected), denied)
    for previous in (False, True):
        add(f"revalidate-revoked-{previous}", "revalidate",
            _pair(_bool(previous), _pair(_facts(session=False), _protected(history=(True, 999)))), denied)
        add(f"revalidate-live-{previous}", "revalidate",
            _pair(_bool(previous), _pair(allowed, _protected())), fresh)

    def advance(name, client, before, amount, after):
        add(name, client, _pair(_snapshot(before), _nat(amount)), ["right", _snapshot(after)])
    def reject(name, client, before, amount, reason):
        add(name, client, _pair(_snapshot(before), _nat(amount)),
            ["left", _pair(_nat(reason), _snapshot(before))])
    advance("acquire-open", "open", (0, 0, 0, 0), 0, (0, 0, 0, 1))
    advance("read-three", "read", (0, 0, 0, 1), 3, (3, 3, 0, 1))
    advance("read-after-drain", "read", (3, 0, 3, 1), 2, (5, 2, 3, 1))
    reject("read-with-pending", "read", (3, 2, 1, 1), 7, 2)
    advance("eof-not-complete", "read", (3, 0, 3, 1), 0, (3, 0, 3, 2))
    advance("partial-accept", "accept", (5, 3, 2, 1), 2, (5, 1, 4, 1))
    advance("full-accept", "accept", (5, 3, 2, 1), 3, (5, 0, 5, 1))
    advance("accept-at-eof", "accept", (5, 2, 3, 2), 2, (5, 0, 5, 2))
    advance("write-zero-fails", "accept", (5, 2, 3, 1), 0, (5, 2, 3, 8))
    reject("over-accept", "accept", (5, 2, 3, 1), 3, 5)
    reject("no-pending", "accept", (5, 0, 5, 1), 1, 4)
    advance("drained-flush", "flush-success", (5, 0, 5, 2), 0, (5, 0, 5, 3))
    advance("failed-flush", "flush-failure", (5, 0, 5, 2), 0, (5, 0, 5, 5))
    reject("flush-before-eof", "flush-success", (5, 0, 5, 1), 0, 6)
    reject("flush-pending", "flush-success", (5, 2, 3, 2), 0, 7)
    for client, status in (("cancel", 4), ("source-failure", 5), ("sink-failure", 5),
                           ("sink-unknown", 6), ("transport-closed", 6), ("close", 7)):
        advance(client+"-preserves-counts", client, (5, 2, 3, 1), 4, (5, 2, 3, status))
    advance("close-acquired", "close", (0, 0, 0, 0), 0, (0, 0, 0, 7))
    for status in (3, 6, 7, 99):
        for client, reason in (("open", 0), ("read", 1), ("accept", 3), ("flush-success", 6),
                ("flush-failure", 6), ("cancel", 8), ("source-failure", 8), ("sink-failure", 8),
                ("sink-unknown", 8), ("transport-closed", 8), ("close", 8)):
            reject(f"consumed-{status}-{client}", client, (5, 2, 3, status), 1, reason)
    rows.extend(saga_fixtures())
    return rows

def saga_fixtures():
    """Manual transition witnesses; do not call the Lean transition as an oracle."""
    rows = []
    def snapshot(s):
        key, payload, generation, token, expires, status, kind = s
        return _pair(_pair(_nat(key), _nat(payload)),
                     _pair(_pair(_nat(generation), _nat(token)),
                           _pair(_nat(expires), _pair(_nat(status), _nat(kind)))))
    def claim(r):
        key, payload, generation, token, now, deadline = r
        return _pair(_pair(_nat(key), _nat(payload)),
                     _pair(_pair(_nat(generation), _nat(token)),
                           _pair(_nat(now), _nat(deadline))))
    def add(name, op, state, request, expected, facts=None):
        rows.append({"name": "saga-"+name, "client": "saga-"+op,
                     "value": _pair(_facts() if facts is None else facts,
                                    _pair(snapshot(state), claim(request))),
                     "expected": expected})
    def prepared(s, emit=False):
        command = (["right", _pair(["right", _pair(_nat(s[0]), _nat(s[1]))], _nat(s[2]))]
                   if emit else ["left", "unit"])
        return ["right", ["right", _pair(snapshot(s), command)]]
    def reject(name, op, state, request, reason):
        add(name, op, state, request, ["right", ["left", _pair(_nat(reason), snapshot(state))]])
    completed = (1, 2, 1, 0, 5, 0, 0)
    pending = (1, 2, 1, 0, 5, 1, 0)
    leased = (1, 2, 1, 1, 4, 2, 0)
    acknowledged = (1, 2, 1, 1, 4, 3, 0)
    uncertain = (1, 2, 1, 1, 4, 4, 0)
    initial = (1, 2, 1, 0, 1, 4)
    current = (1, 2, 1, 1, 3, 4)
    add("begin-command-tag", "begin", completed, initial, prepared(pending, True))
    add("lease-current", "lease", pending, initial, prepared(leased))
    add("ack-before-expiry", "acknowledge", leased, current, prepared(acknowledged))
    add("uncertain-not-ack", "uncertain", leased, current, prepared(uncertain))
    reject("begin-twice", "begin", pending, initial, 3)
    reject("begin-periodic", "begin", (1, 2, 1, 0, 5, 0, 1), initial, 2)
    reject("begin-unknown-kind", "begin", (1, 2, 1, 0, 5, 0, 9), initial, 2)
    reject("lease-completed", "lease", completed, initial, 3)
    reject("lease-stale-token", "lease", pending, (1, 2, 1, 1, 1, 4), 4)
    reject("lease-expired-deadline", "lease", pending, (1, 2, 1, 0, 4, 4), 5)
    add("lease-last-valid-tick", "lease", pending, (1, 2, 1, 0, 3, 4), prepared(leased))
    for op, state, request in (("begin", completed, initial), ("lease", pending, initial),
                                ("acknowledge", leased, current), ("uncertain", leased, current)):
        for field, label, reason in ((0, "wrong-key", 0), (1, "wrong-payload", 0),
                                     (2, "stale-generation", 1)):
            bad = list(request)
            bad[field] += 1
            reject(op+"-"+label, op, state, tuple(bad), reason)
        add(op+"-revoked-before-identity", op, state, (9, 9, 9, 9, 9, 9),
            ["left", "unit"], _facts(session=False))
        add(op+"-revoked-source", op, state, request,
            ["left", "unit"], _facts(sources=[_row(), _row(policy=False)]))
    for op in ("acknowledge", "uncertain"):
        reject(op+"-stale-token", op, leased, (1, 2, 1, 0, 3, 4), 4)
        reject(op+"-at-expiry", op, leased, (1, 2, 1, 1, 4, 4), 5)
        reject(op+"-already-acknowledged", op, acknowledged, current, 3)
        reject(op+"-uncertain-not-reusable", op, uncertain, current, 3)
        reject(op+"-unknown-status", op, (1, 2, 1, 1, 4, 9, 0), current, 3)
    return rows



def check_domains(root, output, lean, environment, manifest, execute, require):
    root, output = Path(root).resolve(), Path(output).resolve()
    directory = output / "domains"
    corpus = directory / "corpus"
    corpus.mkdir(parents=True)
    target, report = corpus / "target", {"sources": {}, "artifacts": {}, "receipts": {}, "cases": []}
    manifest["domain_clients"] = report
    report["scope"] = "pure authority and stream accounting decisions, not DB/OS authentication or refinement"
    def artifact(path):
        report["artifacts"][str(path.relative_to(output))] = digest(path.read_bytes())
    def freeze(relative):
        data = (root / relative).read_bytes()
        report["sources"][relative] = digest(data)
        path = directory / "frozen" / relative
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
        artifact(path)
        return data
    for relative in ("proofs/domain_checks.py", "proofs/native_build.py", "bootstrap_support/evidence.py"):
        freeze(relative)
    (corpus / "rt.rs").write_bytes(freeze("proofs/native_runtime.rs"))
    for name in ("Cargo.toml", "Cargo.lock"):
        (corpus / name).write_bytes(freeze("proofs/native/"+name))
    (corpus / "runtime").mkdir()
    (corpus / "runtime/Cargo.toml").write_bytes(freeze("proofs/native/runtime/Cargo.toml"))
    pending, seen = ["Ral.DomainRun"], set()
    while pending:
        module = pending.pop()
        if module in seen:
            continue
        seen.add(module)
        data = freeze("proofs/"+module.replace(".", "/")+".lean")
        require((output/(module.replace(".", "/")+".lean")).read_bytes() == data,
                "domain compiled source mismatch: "+module)
        for imports in re.findall(r"^import\s+([^\n]+)", data.decode(), re.MULTILINE):
            pending.extend(name for name in imports.split() if name.startswith("Ral."))
    def command(name, argv, timeout=None):
        timeout = command_timeout(manifest, timeout)
        receipt = execute(name, argv, timeout=timeout)
        report["receipts"][name] = receipt
        require(receipt["returncode"] == 0, "domain command failed: "+name)
        for path in sorted((output/"commands"/name).rglob("*")):
            if path.is_file():
                artifact(path)
        return receipt
    def json_command(name, argv):
        command(name, argv)
        return json.loads((output/"commands"/name/"stdout").read_text())
    runner = [lean, "--run", str(output/"Ral/DomainRun.lean")]
    rows, schemas, modules, dispatch, lengths = fixtures(), {}, [], [], []
    for client in sorted({row["client"] for row in rows}):
        name = client.replace("-", "_")
        emitted = json_command("domain_emit_"+name, runner+["--emit", client])
        require(emitted.get("status") == "compiled" and emitted.get("renderer_checked") is True,
                "domain renderer rejected "+client)
        schemas[client] = emitted["schema"]
        (corpus/(name+".rs")).write_text(emitted["program"])
        save(corpus/(name+".json"), emitted["schema"])
        artifact(corpus/(name+".rs")); artifact(corpus/(name+".json"))
        lengths.append(len(emitted["program"]))
        modules.append((name, name + ".rs"))
        dispatch.append(f'        "{client}" => rt::run_cli_args({name}::entry, include_str!("{name}.json"), &args[1..]),')
    modules = stage_native_modules(corpus, modules, command, require, artifact,
                                   "domain_native", recursion_limit=max(lengths) + 256)
    (corpus/"main.rs").write_text('#![recursion_limit = "'+str(max(lengths)+256)+'"]\nuse ral_native_runtime as rt;\n'+
        '\n'.join(modules)+'\nfn main() {\n    let args: Vec<String> = std::env::args().skip(1).collect();\n'+
        '    if args.len() != 4 { std::process::exit(2); }\n    match args[0].as_str() {\n'+
        '\n'.join(dispatch)+'\n        _ => std::process::exit(2),\n    }\n}\n')
    for name in ("main.rs", "rt.rs", "Cargo.toml", "Cargo.lock", "runtime/Cargo.toml"):
        artifact(corpus/name)
    command("domain_native_build", ["cargo", "build", "--locked", "--offline", "--jobs", "4", "--manifest-path",
            str(corpus/"Cargo.toml"), "--target-dir", str(target)], timeout=600)
    binary = target/"debug/ral-native"
    artifact(binary)
    for row in rows:
        client, name, value = row["client"], row["name"], row["value"]
        schema = schemas[client]
        path = directory/"worlds"/(name+".json")
        path.parent.mkdir(exist_ok=True)
        save(path, {"memory": [[schema["store"][0], value]], "event": "Unit", "events": ["unit"]})
        artifact(path)
        cost = json_command("domain_cost_"+name, runner+["--cost", client, str(path)])
        steps, cells = cost["steps"], cost["cells"]
        for mode, supplied_steps, supplied_cells in (("exact", steps, cells),
                ("short_steps", steps-1, cells), ("short_cells", steps, cells-1)):
            label, budgets = name+"_"+mode, [str(supplied_steps), str(supplied_cells)]
            native = json_command("domain_native_"+label, [str(binary), client, str(path)]+budgets)
            model = json_command("domain_model_"+label, runner+[client, str(path)]+budgets)
            require(native == model, "domain native/reference mismatch: "+label)
            observation = native["observation"]
            require(observation["memory"] == [value] and observation["events"] == ["unit"],
                    "pure domain client changed world: "+label)
            if mode == "exact":
                require(observation == {"kind": "success", "type": schema["result"], "value": row["expected"],
                        "memory": [value], "events": ["unit"]}, "domain independent result mismatch: "+label)
                require(native["steps_left"] == 0 and native["cells_left"] == 0,
                        "domain exact credit mismatch: "+label)
            else:
                require(observation["kind"] == "resource" and observation["resource"] ==
                        ("steps" if mode == "short_steps" else "cells"), "domain budget boundary: "+label)
            report["cases"].append({"name": label, "cost": cost, "native": native, "reference": model})
    save(directory/"results.json", report)
