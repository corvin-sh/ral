"""Binary resource authority, independently released loans, and publication oracle.

This adds evidence; it does not replace the foundation contract stream/core regression corpus.
Native *memory* supplies every successor in traces. Python expectations are
independent algorithms. One authentic serialized authority slot per resource,
complete active-role accounting and faithful I/O observations remain premises.
No claim about absence of host/kernel copying or source all-path enforcement.
"""
from __future__ import annotations

from copy import deepcopy
import json
from pathlib import Path
import re

from bootstrap_support.evidence import digest, save, command_timeout
from proofs.native_build import stage_native_modules
from proofs.reference_build import compile_reference
from proofs.domain_checks import _nat, _pair, _list
from proofs.value_checks import _natural
from proofs.work_checks import _decode_natural
from proofs.work_lifecycle_checks import product, parts, sequence

OPERATIONS = ("move", "shared", "mutable", "release", "inspect", "open", "read", "accept",
              "flush_success", "flush_failure", "cancel", "source_failure", "sink_failure",
              "sink_unknown", "transport_closed", "close")
MAX_BUFFER = 64 * 1024 * 1024
FIELDS = ("owner", "epoch", "loans", "mode", "capacity", "read", "pending", "accepted", "status")


def initial(capacity=8, **changes):
    return dict(owner=0, epoch=0, loans=[], mode=0, capacity=capacity,
                read=0, pending=0, accepted=0, status=0) | changes


def encode_state(s):
    return product(*[_list([_natural(t) for t in s[key]]) if key == "loans" else
                     _nat(s[key]) if key in ("mode", "status") else _natural(s[key]) for key in FIELDS])


def decode_state(value):
    result = {}
    for key, raw in zip(FIELDS, parts(value, len(FIELDS))):
        result[key] = ([_decode_natural(t) for t in sequence(raw)] if key == "loans" else
                       raw[1] if key in ("mode", "status") else _decode_natural(raw))
    return result


def oracle(op, before, token, amount):
    s = deepcopy(before)
    if s["status"] >= 3:
        return 23, s
    owned = token == s["owner"] and s["mode"] == 0
    borrowed = token in s["loans"] and s["mode"] in (1, 2)
    fresh = s["epoch"] + 1
    if op == "move":
        if not owned:
            return 20, s
        s.update(owner=fresh, epoch=fresh)
    elif op == "shared":
        if token != s["owner"] or s["mode"] not in (0, 1):
            return 20, s
        s.update(epoch=fresh, loans=[fresh]+s["loans"], mode=1)
    elif op == "mutable":
        if not owned:
            return 20, s
        s.update(epoch=fresh, loans=[fresh], mode=2)
    elif op == "release":
        if not borrowed:
            return 20, s
        s["loans"] = [t for t in s["loans"] if t != token]
        if not s["loans"]:
            s.update(owner=fresh, epoch=fresh, mode=0)
    elif op == "inspect":
        if not (borrowed or token == s["owner"] and s["mode"] in (0, 1)):
            return 20, s
    else:
        if not (owned or token in s["loans"] and s["mode"] == 2 and op in
                ("read", "accept", "cancel", "source_failure", "sink_failure", "sink_unknown", "transport_closed")):
            return 20, s
        if op == "read" and amount > s["capacity"]:
            return 22, s
        status = s["status"]
        active = status in (1, 2)
        if op == "open":
            if status != 0:
                return 1, s
            s["status"] = 1
        elif op == "read":
            if status != 1:
                return 2, s
            if s["pending"]:
                return 3, s
            if not amount:
                s["status"] = 2
            else:
                s["read"] += amount
                s["pending"] += amount
        elif op == "accept":
            if not active:
                return 4, s
            if not s["pending"]:
                return 5, s
            if not amount:
                s["status"] = 8
            elif amount > s["pending"]:
                return 6, s
            else:
                s["pending"] -= amount
                s["accepted"] += amount
        elif op in ("flush_success", "flush_failure"):
            if status != 2:
                return 7, s
            if s["pending"]:
                return 8, s
            s["status"] = 3 if op == "flush_success" else 5
        elif op == "close":
            if status not in (0, 1, 2):
                return 9, s
            s["status"] = 7
        else:
            if not active:
                return 9, s
            s["status"] = {"cancel": 4, "source_failure": 5, "sink_failure": 5,
                           "sink_unknown": 6, "transport_closed": 6}[op]
    return 0, s


def fixtures():
    rows = []
    def add(name, op, s, token=0, amount=0):
        rows.append(dict(name=name, client=op, state=s, token=token, amount=amount))
    for op in OPERATIONS:
        add("initial-"+op, op, initial())
        add("terminal-"+op, op, initial(status=7))
        add("unknown-tag-"+op, op, initial(status=91))
        add("stale-"+op, op, initial(owner=10, epoch=12, loans=[11, 12], mode=1, status=1), 9)
    for cap in (0, 1, 8, 65536, MAX_BUFFER):
        for amount in sorted({0, max(0, cap-1), cap, cap+1}):
            add(f"capacity-{cap}-{amount}", "read", initial(capacity=cap, status=1), amount=amount)
    for n in (0, 1, 3, 8, 9):
        add("accept-"+str(n), "accept", initial(status=1, read=8, pending=8), amount=n)
    for op in ("flush_success", "flush_failure", "cancel", "source_failure", "sink_failure",
               "sink_unknown", "transport_closed", "close"):
        add("eof-"+op, op, initial(status=2, read=8, accepted=8))
        add("pending-"+op, op, initial(status=1, read=8, pending=5, accepted=3))
    shared = initial(owner=10, epoch=12, loans=[12, 11], mode=1, status=1)
    add("release-first-of-two", "release", shared, 11)
    add("release-second-of-two", "release", shared, 12)
    for op in ("move", "mutable", "read", "accept", "close"):
        add("shared-owner-refusal-"+op, op, shared, 10, 1)
        add("shared-borrower-refusal-"+op, op, shared, 11, 1)
    mutable = initial(owner=10, epoch=11, loans=[11], mode=2, status=1)
    for op in ("inspect", "read", "move", "shared", "mutable", "close", "release"):
        add("mutable-borrower-"+op, op, mutable, 11, 1)
        add("suspended-owner-"+op, op, mutable, 10, 1)
    add("release-last", "release", mutable, 11)
    add("huge-binary-token-move", "move", initial(owner=2**130, epoch=2**130), 2**130)
    add("huge-binary-counter", "read", initial(status=1, read=2**130, accepted=2**130), amount=8)
    return rows


def check_resource_ownership(root, output, lean, environment, manifest, execute, require):
    root, output = Path(root).resolve(), Path(output).resolve()
    directory = output / "resource_ownership"
    corpus = directory / "corpus"
    corpus.mkdir(parents=True)
    report = {"sources": {}, "artifacts": {}, "receipts": {}, "programs": [], "cases": [],
              "sequences": [], "completed": False,
              "scope": "P0 binary ownership accounting, independent loan release and actual state and effects authority-slot publication",
              "premises": ["authentic initial authority with bounded capacity", "one serialized authority history per address",
                           "complete active-role set; no raw reset/authority-slot writes by clients",
                           "faithful read/accepted-prefix/EOF/flush/fault observations from I/O adapter",
                           "pinned Lean/C reference compiler and generated Rust runtime; finite agreement is not universal refinement"],
              "limitations": ["source all-path construction enforcement belongs to production compiler migration", "not absence of host/kernel copying",
                              "not external delivery, durability, eventual completion or crash rollback"],
              "cost_units": "CEK steps and cumulative logical cells"}
    manifest["resource_ownership_clients"] = report
    def checkpoint():
        save(directory / "results.json", report)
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
    for relative in ("proofs/resource_ownership_checks.py", "proofs/work_lifecycle_checks.py",
                     "proofs/work_checks.py", "proofs/domain_checks.py", "proofs/value_checks.py",
                     "proofs/native_build.py", "proofs/reference_build.py", "proofs/lean-toolchain",
                     "bootstrap_support/evidence.py", "src/core/backend.rs", "src/core/host.rs",
                     "src/verify.rs", "src/codegen.rs", "runtime/src/stream.rs"):
        freeze(relative)
    (corpus / "rt.rs").write_bytes(freeze("proofs/native_runtime.rs"))
    (corpus / "runtime").mkdir(exist_ok=True)
    for name in ("Cargo.toml", "Cargo.lock", "runtime/Cargo.toml"):
        (corpus / name).write_bytes(freeze("proofs/native/"+name))
    pending, seen = ["Ral.ResourceOwnershipRun"], set()
    while pending:
        module = pending.pop()
        if module in seen:
            continue
        seen.add(module)
        data = freeze("proofs/"+module.replace(".", "/")+".lean")
        compiled = output / (module.replace(".", "/")+".lean")
        require(compiled.is_file() and compiled.read_bytes() == data, "resource compiled source mismatch: "+module)
        for imports in re.findall(r"^import\s+([^\n]+)", data.decode(), re.MULTILINE):
            pending.extend(name for name in imports.split() if name.startswith("Ral."))
    def command(name, argv, timeout=None):
        timeout = command_timeout(manifest, timeout)
        name = "resource_ownership_"+name
        report["active_command"] = dict(name=name, argv=list(map(str, argv)), timeout=timeout)
        checkpoint()
        try:
            receipt = execute(name, argv, timeout=timeout)
            report["receipts"][name] = receipt
        except Exception as error:
            report["command_exception"] = dict(name=name, type=type(error).__name__, message=str(error))
            raise
        finally:
            for path in sorted((output / "commands" / name).rglob("*")):
                if path.is_file():
                    artifact(path)
            checkpoint()
        require(receipt["returncode"] == 0, "resource command failed: "+name)
        report.pop("active_command", None)
        return receipt
    def json_command(name, argv):
        command(name, argv)
        value = json.loads((output / "commands" / ("resource_ownership_"+name) / "stdout").read_text())
        require(isinstance(value, dict), "resource omitted JSON object: "+name)
        return value
    report["reference_build"] = compile_reference(root, output, lean, "Ral.ResourceOwnershipRun", command, require, artifact)
    runner = report["reference_build"]["argv"]
    schemas, modules, dispatch, lengths = {}, [], [], []
    for index, op in enumerate(OPERATIONS):
        emitted = json_command("emit_"+op, runner+["--emit", op])
        require(emitted.get("status") == "compiled" and emitted.get("renderer_checked") is True,
                "resource renderer rejected: "+op)
        schemas[op] = emitted["schema"]
        (corpus / (op+".rs")).write_text(emitted["program"])
        save(corpus / (op+".json"), emitted["schema"])
        artifact(corpus / (op+".rs")); artifact(corpus / (op+".json"))
        lengths.append(len(emitted["program"]))
        report["programs"].append(dict(client=op, source_bytes=len(emitted["program"])))
        alias = f"program_{index}"
        modules.append((alias, op+".rs"))
        dispatch.append(f'        "{op}" => rt::run_cli_args({alias}::entry, include_str!("{op}.json"), &args[1..]),')
    modules = stage_native_modules(corpus, modules, command, require, artifact, "resource_ownership",
                                   recursion_limit=max(lengths)+256)
    (corpus / "main.rs").write_text('#![recursion_limit = "'+str(max(lengths)+256)+'"]\nuse ral_native_runtime as rt;\n'+
        '\n'.join(modules)+'\nfn main() {\n    let args: Vec<String> = std::env::args().skip(1).collect();\n'+
        '    if args.len() != 4 { std::process::exit(2); }\n    match args[0].as_str() {\n'+
        '\n'.join(dispatch)+'\n        _ => std::process::exit(2),\n    }\n}\n')
    for name in ("main.rs", "rt.rs", "Cargo.toml", "Cargo.lock", "runtime/Cargo.toml"):
        artifact(corpus / name)
    target = corpus / "target"
    command("native_build", ["cargo", "build", "--jobs", "4", "--locked", "--offline", "--manifest-path",
                              str(corpus / "Cargo.toml"), "--target-dir", str(target)], timeout=600)
    binary = target / "debug/ral-native"
    require(binary.is_file(), "resource native executable missing")
    artifact(binary)
    def exercise(case):
        op, name, before = case["client"], case["name"], case["state"]
        token, amount = case["token"], case["amount"]
        reason, after = oracle(op, before, token, amount)
        request = _pair(_natural(token), _natural(amount))
        memory = [encode_state(before), request]
        expected_memory = [encode_state(after), request]
        events = ["unit", "unit"]
        schema = schemas[op]
        path = directory / "worlds" / (name+".json")
        path.parent.mkdir(exist_ok=True)
        save(path, dict(memory=list(map(list, zip(schema["store"], memory))), event="Unit", events=events))
        artifact(path)
        cost = json_command("cost_"+name, runner+["--cost", op, str(path)])
        steps, cells = cost["steps"], cost["cells"]
        modes = [("exact", steps, cells), ("spare", steps+17, cells+19),
                 ("short_steps", steps-1, cells), ("short_cells", steps, cells-1),
                 ("before_put", cost["before_put_steps"], cells),
                 ("after_put", cost["after_put_steps"], cells),
                 ("publication_cells", steps, cost["publication_cells"])]
        budgets = path.with_name(name+"-budgets.json")
        save(budgets, [[s, c] for _, s, c in modes]); artifact(budgets)
        models = json_command("models_"+name, runner+["--batch", op, str(path), str(budgets)])["observations"]
        require(len(models) == len(modes), "resource budget case omitted")
        exact = None
        for i, (mode, supplied_steps, supplied_cells) in enumerate(modes):
            label = name+"_"+mode
            native = json_command("native_"+label, [str(binary), op, str(path), str(supplied_steps), str(supplied_cells)])
            report["cases"].append(dict(name=label, client=op, budget=[supplied_steps, supplied_cells], exact_cost=cost,
                native_stdout="commands/resource_ownership_native_"+label+"/stdout",
                reference_stdout="commands/resource_ownership_models_"+name+"/stdout", reference_index=i))
            checkpoint()
            require(native == models[i], "resource native/reference mismatch: "+label)
            obs = native["observation"]
            require(native["status"] == "executed" and obs["events"] == events, "resource event/status mismatch: "+label)
            if mode in ("exact", "spare"):
                require(obs == dict(kind="success", type=schema["result"], value=_nat(reason),
                                    memory=expected_memory, events=events), "resource independent oracle mismatch: "+label)
                require([native["steps_left"], native["cells_left"]] == [supplied_steps-steps, supplied_cells-cells],
                        "resource credit mismatch: "+label)
                if mode == "exact":
                    exact = obs
            else:
                require(obs["kind"] == "resource" and obs["resource"] ==
                        ("cells" if mode in ("short_cells", "publication_cells") else "steps"),
                        "resource refusal mismatch: "+label)
                require(obs["memory"] == (memory if mode in ("before_put", "publication_cells") else expected_memory),
                        "resource publication boundary mismatch: "+label)
        return exact
    cases = fixtures()
    save(directory / "fixtures.json", cases); artifact(directory / "fixtures.json")
    report["fixture_count"] = len(cases)
    for case in cases:
        exercise(case)
    def trace(name, commands, capacity=8):
        s = initial(capacity)
        row = dict(name=name, steps=[], completed=False)
        report["sequences"].append(row)
        for index, (op, token, amount) in enumerate(commands):
            token = s["owner"] if token == "owner" else s["loans"][0] if token == "loan" else token
            observed = exercise(dict(name=f"trace-{name}-{index}-{op}", client=op,
                                     state=s, token=token, amount=amount))
            s = decode_state(observed["memory"][0])
            require(s["pending"] <= s["capacity"] and s["read"] == s["pending"]+s["accepted"],
                    "resource native trace broke accounting: "+name)
            row["steps"].append(dict(client=op, token=token, amount=amount,
                                     reason=observed["value"][1], observed_state=deepcopy(s)))
            checkpoint()
        row["completed"] = True
        return s
    trace("overlapping-shared", [("open", "owner", 0), ("shared", "owner", 0),
        ("shared", "owner", 0), ("inspect", 1, 0), ("inspect", 2, 0),
        ("release", 1, 0), ("inspect", 1, 0), ("inspect", 2, 0),
        ("read", "owner", 1), ("move", "owner", 0), ("close", "owner", 0),
        ("release", 2, 0), ("inspect", 2, 0), ("inspect", 0, 0),
        ("read", "owner", 8), ("accept", "owner", 3), ("accept", "owner", 5),
        ("read", "owner", 0), ("flush_success", "owner", 0), ("close", "owner", 0)])
    trace("mutable-move-alias", [("open", "owner", 0), ("mutable", "owner", 0),
        ("inspect", "owner", 0), ("read", "loan", 8), ("accept", "loan", 3),
        ("close", "loan", 0), ("move", "loan", 0), ("release", "loan", 0),
        ("accept", 1, 5), ("accept", "owner", 5), ("move", "owner", 0),
        ("close", 2, 0), ("close", "owner", 0), ("close", "owner", 0)])
    for fault in ("cancel", "source_failure", "sink_failure", "sink_unknown", "transport_closed"):
        trace(fault, [("open", "owner", 0), ("read", "owner", 8), ("accept", "owner", 3),
                      (fault, "owner", 0), ("accept", "owner", 5), ("open", "owner", 0)])
        trace("mutable-"+fault, [("open", "owner", 0), ("mutable", "owner", 0),
            ("read", "loan", 8), ("accept", "loan", 3), (fault, "loan", 0),
            ("release", "loan", 0), ("close", "owner", 0)])
    trace("write-zero", [("open", "owner", 0), ("read", "owner", 8),
                         ("accept", "owner", 0), ("close", "owner", 0)])
    trace("flush-failure", [("open", "owner", 0), ("read", "owner", 0),
                            ("flush_failure", "owner", 0), ("open", "owner", 0)])
    report["completed"] = True
    checkpoint()
