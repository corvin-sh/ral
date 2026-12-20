"""Finite history/native publication evidence, not SQLite or remote atomicity.

Entry point follows check_domains:
    check_history(root, output, lean, environment, manifest, execute, require)
The parent compiles the source closure into output before calling this helper.
Lean command interface (CLIENT is history or packed):
    lean --run OUTPUT/Ral/HistoryRun.lean --emit CLIENT
    lean --run OUTPUT/Ral/HistoryRun.lean --cost CLIENT WORLD
    lean --run OUTPUT/Ral/HistoryRun.lean CLIENT WORLD STEPS CELLS
The emitted Rust corpus has interface: ral-native CLIENT WORLD STEPS CELLS.

22 semantic fixtures, each with 3 pure and 4 packed budget modes: 154 cases.
Source closure is resolved from actual imports, includes original proofs/Keyed.lean,
and is listed explicitly in the evidence report. No substitute Keyed model is used.
"""
from __future__ import annotations

import json
from pathlib import Path
import re

from bootstrap_support.evidence import digest, save, command_timeout
from proofs.native_build import stage_native_modules


def _pair(a, b):
    return ["pair", a, b]


def _nat(value):
    return ["nat", value]


def _list(values):
    result = ["roll", ["left", "unit"]]
    for value in reversed(values):
        result = ["roll", ["right", _pair(value, result)]]
    return result


def _receipt(value):
    return _pair(_nat(value[0]), _nat(value[1]))


def _durable(value):
    balance, history = value
    return _pair(_nat(balance), _list([
        _pair(_nat(key), _pair(_nat(identity), _receipt(receipt)))
        for key, identity, receipt in history
    ]))


def _outcome(kind, receipt=None):
    if kind in ("fresh", "replay"):
        return ["left", ["left" if kind == "fresh" else "right", _receipt(receipt)]]
    return ["right", ["left" if kind == "conflict" else "right", "unit"]]


def expected_transition(before, key, amount):
    """Independent arithmetic/ledger oracle; never consumes a Lean result.

    This client's *complete* request is the Nat amount, not a lossy request hash.
    Keys are distinct from identities. Raw duplicate-key inputs obey first-match
    lookup; no uniqueness theorem is claimed for those two boundary fixtures.
    """
    balance, entries = before
    for recorded_key, identity, receipt in entries:
        if recorded_key == key:
            return before, _outcome("replay", receipt) if identity == amount else _outcome("conflict")
    if amount > balance:
        return before, _outcome("rejected")
    remaining = balance - amount
    receipt = (amount, remaining)
    return (remaining, [(key, amount, receipt)] + list(entries)), _outcome("fresh", receipt)


def fixtures():
    rows = []

    def add(name, before, key, amount, source=None, events=("unit",)):
        after, outcome = expected_transition(before, key, amount)
        rows.append({"name": name, "before": before, "key": key, "amount": amount,
                     "after": after, "outcome": outcome, "source": source, "events": list(events)})
        return after

    initial = (20, [])
    first = add("first-withdrawal", initial, 1, 7)
    # These use the *observed native* memory at the named boundary, after checking
    # it against the independently computed fixture. They are actual retry runs.
    add("retry-lost-response", first, 1, 7, ("first-withdrawal", "after_put"))
    add("retry-before-publication", initial, 1, 7, ("first-withdrawal", "before_put"))
    add("retry-publication-refusal", initial, 1, 7, ("first-withdrawal", "publication_cells"))
    changed = (40, first[1])
    add("permanent-receipt-after-balance-change", changed, 1, 7, events=("unit", "unit", "unit"))
    add("key-collision-different-identity", changed, 1, 8)
    add("business-rejection-no-record", changed, 2, 41)
    second = add("reuse-rejected-key", changed, 2, 3, ("business-rejection-no-record", "exact"))
    third = add("same-identity-distinct-key", second, 3, 3)
    zero = add("zero-key-zero-amount", third, 0, 0)
    drained = add("withdraw-exact-balance", zero, 4, 34)
    add("overdraft-after-drain", drained, 5, 1)
    add("old-receipt-after-drain", drained, 1, 7)
    add("zero-identity-conflict", drained, 0, 1)
    add("head-key-replay", drained, 4, 34)
    add("empty-zero-withdrawal", (0, []), 0, 0, events=())
    add("empty-balance-rejection", (0, []), 0, 1, events=())
    add("request-numerically-equals-key", (12, []), 5, 5)
    existing = (12, [(5, 5, (5, 7))])
    add("adjacent-identity-conflict", existing, 5, 6)
    add("adjacent-key-is-fresh", existing, 6, 5)
    duplicate = (12, [(5, 5, (5, 7)), (5, 6, (6, 6))])
    add("duplicate-key-first-match", duplicate, 5, 5)
    add("duplicate-key-later-match-not-used", duplicate, 5, 6)
    return rows


def check_history(root, output, lean, environment, manifest, execute, require):
    root, output = Path(root).resolve(), Path(output).resolve()
    directory = output / "history"
    corpus = directory / "corpus"
    corpus.mkdir(parents=True)
    target = corpus / "target"
    report = {"sources": {}, "source_closure": [], "artifacts": {}, "receipts": {}, "cases": []}
    manifest["history_clients"] = report
    report["scope"] = (
        "finite imported P0 history plus sequential local packed publication; native host refinement "
        "is conditional; no SQLite durability, concurrent/remote atomicity, or lossy identity guarantee"
    )
    report["interface"] = {
        "lean": "--emit CLIENT | --cost CLIENT WORLD | CLIENT WORLD STEPS CELLS",
        "native": "CLIENT WORLD STEPS CELLS", "clients": ["history", "packed"],
        "request_identity": "complete Nat withdrawal amount, not a request hash",
        "business": "withdraw amount <= balance; save (amount, remaining balance); reject overdraft",
    }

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

    for relative in ("proofs/history_checks.py", "proofs/native_build.py", "bootstrap_support/evidence.py"):
        freeze(relative)
    (corpus / "rt.rs").write_bytes(freeze("proofs/native_runtime.rs"))
    for name in ("Cargo.toml", "Cargo.lock"):
        (corpus / name).write_bytes(freeze("proofs/native/" + name))
    (corpus / "runtime").mkdir()
    (corpus / "runtime/Cargo.toml").write_bytes(freeze("proofs/native/runtime/Cargo.toml"))
    pending, seen = ["Ral.HistoryRun"], set()
    while pending:
        module = pending.pop()
        if module in seen:
            continue
        seen.add(module)
        relative = "proofs/" + module.replace(".", "/") + ".lean"
        data = freeze(relative)
        require((output / (module.replace(".", "/") + ".lean")).read_bytes() == data,
                "history compiled source mismatch: " + module)
        for imports in re.findall(r"^import\s+([^\n]+)", data.decode(), re.MULTILINE):
            pending.extend(name for name in imports.split() if name.startswith("Ral.") or name == "Keyed")
    require("Keyed" in seen, "history must import the original Keyed source")
    report["source_closure"] = sorted("proofs/" + module.replace(".", "/") + ".lean" for module in seen)
    report["original_keyed_source"] = report["sources"]["proofs/Keyed.lean"]
    save(directory / "results.json", report)

    def command(name, argv, timeout=None):
        timeout = command_timeout(manifest, timeout)
        receipt = execute(name, argv, timeout=timeout)
        report["receipts"][name] = receipt
        # Retain stdout/stderr and the receipt even when a command fails.
        for path in sorted((output / "commands" / name).rglob("*")):
            if path.is_file():
                artifact(path)
        save(directory / "results.json", report)
        require(receipt["returncode"] == 0, "history command failed: " + name)
        return receipt

    def json_command(name, argv):
        command(name, argv)
        return json.loads((output / "commands" / name / "stdout").read_text())

    runner = [lean, "--run", str(output / "Ral/HistoryRun.lean")]
    rows, schemas, modules, dispatch, lengths = fixtures(), {}, [], [], []
    require(len(rows) == 22, "history semantic fixture count changed")
    report["fixture_count"] = len(rows)
    report["expected_case_count"] = len(rows) * 7
    report["modes"] = {"history": ["exact", "short_steps", "short_cells"],
                       "packed": ["exact", "before_put", "after_put", "publication_cells"]}
    for client in ("history", "packed"):
        emitted = json_command("history_emit_" + client, runner + ["--emit", client])
        require(emitted.get("status") == "compiled" and emitted.get("renderer_checked") is True,
                "history renderer rejected " + client)
        schemas[client] = emitted["schema"]
        require(len(emitted["schema"]["store"]) == (1 if client == "history" else 2),
                "history store arity mismatch: " + client)
        (corpus / (client + ".rs")).write_text(emitted["program"])
        save(corpus / (client + ".json"), emitted["schema"])
        artifact(corpus / (client + ".rs"))
        artifact(corpus / (client + ".json"))
        lengths.append(len(emitted["program"]))
        modules.append((client, client + ".rs"))
        dispatch.append(f'        "{client}" => rt::run_cli_args({client}::entry, include_str!("{client}.json"), &args[1..]),')
    modules = stage_native_modules(corpus, modules, command, require, artifact,
                                   "history_native", recursion_limit=max(lengths) + 256)
    (corpus / "main.rs").write_text('#![recursion_limit = "' + str(max(lengths) + 256) + '"]\nuse ral_native_runtime as rt;\n' +
        '\n'.join(modules) + '\nfn main() {\n    let args: Vec<String> = std::env::args().skip(1).collect();\n' +
        '    if args.len() != 4 { std::process::exit(2); }\n    match args[0].as_str() {\n' +
        '\n'.join(dispatch) + '\n        _ => std::process::exit(2),\n    }\n}\n')
    for name in ("main.rs", "rt.rs", "Cargo.toml", "Cargo.lock", "runtime/Cargo.toml"):
        artifact(corpus / name)
    command("history_native_build", ["cargo", "build", "--locked", "--offline", "--jobs", "4", "--manifest-path",
            str(corpus / "Cargo.toml"), "--target-dir", str(target)], timeout=600)
    binary = target / "debug/ral-native"
    artifact(binary)
    observed_packed = {}
    for row in rows:
        name = row["name"]
        before, after = _durable(row["before"]), _durable(row["after"])
        request = _pair(_nat(row["key"]), _nat(row["amount"]))
        if row["source"] is not None:
            source = observed_packed[tuple(row["source"])]
            require(source["observation"]["memory"][0] == before,
                    "history retry source differs from independent state: " + name)
            # Use real execution output, not a prefilled successor, for the retry.
            before = source["observation"]["memory"][0]
        for client in ("history", "packed"):
            schema = schemas[client]
            memory = [_pair(before, request)] if client == "history" else [before, request]
            path = directory / "worlds" / (name + "_" + client + ".json")
            path.parent.mkdir(exist_ok=True)
            save(path, {"memory": list(map(list, zip(schema["store"], memory))),
                        "event": "Unit", "events": row["events"]})
            artifact(path)
            cost = json_command("history_cost_" + name + "_" + client,
                                runner + ["--cost", client, str(path)])
            steps, cells = cost["steps"], cost["cells"]
            if client == "history":
                modes = [("exact", steps, cells), ("short_steps", steps - 1, cells),
                         ("short_cells", steps, cells - 1)]
            else:
                require(cost["before_put_steps"] == steps - 5 and
                        cost["after_put_steps"] == steps - 4 and
                        cost["publication_cells"] == cells - 3,
                        "history publication cost boundary mismatch: " + name)
                modes = [("exact", steps, cells), ("before_put", cost["before_put_steps"], cells),
                         ("after_put", cost["after_put_steps"], cells),
                         ("publication_cells", steps, cost["publication_cells"])]
            for mode, supplied_steps, supplied_cells in modes:
                label = name + "_" + client + "_" + mode
                budgets = [str(supplied_steps), str(supplied_cells)]
                native = json_command("history_native_" + label, [str(binary), client, str(path)] + budgets)
                reference = json_command("history_model_" + label, runner + [client, str(path)] + budgets)
                # Record both observations before any comparison can reject them.
                report["cases"].append({"name": label, "cost": cost,
                    "budgets": {"steps": supplied_steps, "cells": supplied_cells},
                    "source": row["source"], "native": native, "reference": reference})
                save(directory / "results.json", report)
                require(native == reference, "history native/reference mismatch: " + label)
                observation = native["observation"]
                expected_memory = memory
                if client == "packed" and mode in ("exact", "after_put"):
                    expected_memory = [after, request]
                require(observation["memory"] == expected_memory and observation["events"] == row["events"],
                        "history independent state/history/request/events mismatch: " + label)
                if mode == "exact":
                    value = _pair(after, row["outcome"]) if client == "history" else row["outcome"]
                    require(observation == {"kind": "success", "type": schema["result"], "value": value,
                            "memory": expected_memory, "events": row["events"]},
                            "history independent result mismatch: " + label)
                    require(native["steps_left"] == 0 and native["cells_left"] == 0,
                            "history exact credit mismatch: " + label)
                else:
                    resource = "cells" if mode in ("short_cells", "publication_cells") else "steps"
                    require(observation == {"kind": "resource", "resource": resource,
                            "memory": expected_memory, "events": row["events"]},
                            "history exhaustion boundary mismatch: " + label)
                    if client == "packed":
                        remaining = {"before_put": (0, 4), "after_put": (0, 2), "publication_cells": (4, 1)}[mode]
                        require((native["steps_left"], native["cells_left"]) == remaining,
                                "history publication remaining credits mismatch: " + label)
                if client == "packed":
                    observed_packed[(name, mode)] = native
    require(len(report["cases"]) == report["expected_case_count"], "history case count mismatch")
    report["case_count"] = len(report["cases"])
    save(directory / "results.json", report)
