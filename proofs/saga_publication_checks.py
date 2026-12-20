"""Native packed state/command/audit publication and observed-state continuation."""
from __future__ import annotations

import json
from pathlib import Path
import re

from bootstrap_support.evidence import digest, save, command_timeout
from proofs.native_build import stage_native_modules
from proofs.domain_checks import saga_fixtures


def pair(a, b):
    return ["pair", a, b]


def nat(n):
    return ["nat", n]


def cons(head, tail):
    return ["roll", ["right", pair(head, tail)]]


def nil():
    return ["roll", ["left", "unit"]]


def successor(old, expected):
    """Build the packed expectation from manual domain witnesses, never Lean output."""
    if expected[0] != "right" or expected[1][0] != "right":
        return old
    next_snapshot, command = expected[1][1][1:]
    commands, audits = old[2][1:]
    if command[0] == "right":
        commands = cons(command[1], commands)
    # All manual saga fixtures authenticate requester (1,2); denial never audits.
    audit = pair(pair(nat(1), nat(2)), pair(old[1], next_snapshot))
    return pair(next_snapshot, pair(commands, cons(audit, audits)))


def check_saga_publication(root, output, lean, environment, manifest, execute, require):
    root, output = Path(root).resolve(), Path(output).resolve()
    directory = output / "saga_publication"
    corpus = directory / "corpus"
    corpus.mkdir(parents=True)
    report = {"sources": {}, "artifacts": {}, "receipts": {}, "cases": [],
              "scope": "local packed state/command/audit; no SQLite, filesystem or remote delivery refinement"}
    manifest["saga_publication"] = report

    def artifact(path):
        report["artifacts"][str(path.relative_to(output))] = digest(path.read_bytes())

    def checkpoint():
        save(directory / "results.json", report)

    def freeze(relative):
        data = (root / relative).read_bytes()
        report["sources"][relative] = digest(data)
        path = directory / "frozen" / relative
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
        artifact(path)
        return data

    for relative in ("proofs/saga_publication_checks.py", "proofs/domain_checks.py", "bootstrap_support/evidence.py"):
        freeze(relative)
    freeze("proofs/native_build.py")
    (corpus / "rt.rs").write_bytes(freeze("proofs/native_runtime.rs"))
    (corpus / "runtime").mkdir(exist_ok=True)
    for name in ("Cargo.toml", "Cargo.lock", "runtime/Cargo.toml"):
        (corpus / name).write_bytes(freeze("proofs/native/" + name))
    pending, seen = ["Ral.SagaPublicationRun"], set()
    while pending:
        module = pending.pop()
        if module in seen:
            continue
        seen.add(module)
        data = freeze("proofs/" + module.replace(".", "/") + ".lean")
        require((output / (module.replace(".", "/") + ".lean")).read_bytes() == data,
                "saga publication compiled source mismatch: " + module)
        for imports in re.findall(r"^import\s+([^\n]+)", data.decode(), re.MULTILINE):
            pending.extend(name for name in imports.split() if name.startswith("Ral."))

    def command(name, argv, timeout=None):
        timeout = command_timeout(manifest, timeout)
        receipt = execute(name, argv, timeout=timeout)
        report["receipts"][name] = receipt
        for path in sorted((output / "commands" / name).rglob("*")):
            if path.is_file():
                artifact(path)
        checkpoint()
        require(receipt["returncode"] == 0, "saga publication command failed: " + name)
        return receipt

    def json_command(name, argv):
        command(name, argv)
        return json.loads((output / "commands" / name / "stdout").read_text())

    runner = [lean, "--run", str(output / "Ral/SagaPublicationRun.lean")]
    rows = saga_fixtures()
    modules, dispatch, lengths, schemas = [], [], [], {}
    for op in ("begin", "lease", "acknowledge", "uncertain"):
        emitted = json_command("saga_pub_emit_" + op, runner + ["--emit", op])
        require(emitted.get("status") == "compiled" and emitted.get("renderer_checked") is True,
                "saga publication renderer rejected " + op)
        schemas[op] = emitted["schema"]
        (corpus / (op + ".rs")).write_text(emitted["program"])
        save(corpus / (op + ".json"), emitted["schema"])
        artifact(corpus / (op + ".rs")); artifact(corpus / (op + ".json"))
        lengths.append(len(emitted["program"]))
        modules.append((op, op + ".rs"))
        dispatch.append(f'        "{op}" => rt::run_cli_args({op}::entry, include_str!("{op}.json"), &args[1..]),')
    modules = stage_native_modules(
        corpus, modules, command, require, artifact, "saga_pub",
        recursion_limit=max(lengths) + 256)
    (corpus / "main.rs").write_text('#![recursion_limit = "' + str(max(lengths) + 256) + '"]\nuse ral_native_runtime as rt;\n' +
        '\n'.join(modules) + '\nfn main() {\n    let args: Vec<String> = std::env::args().skip(1).collect();\n' +
        '    if args.len() != 4 { std::process::exit(2); }\n    match args[0].as_str() {\n' +
        '\n'.join(dispatch) + '\n        _ => std::process::exit(2),\n    }\n}\n')
    for name in ("main.rs", "rt.rs", "Cargo.toml", "Cargo.lock", "runtime/Cargo.toml"):
        artifact(corpus / name)
    target = corpus / "target"
    command("saga_pub_native_build", ["cargo", "build", "--jobs", "4", "--locked", "--offline", "--manifest-path",
            str(corpus / "Cargo.toml"), "--target-dir", str(target)], timeout=600)
    binary = target / "debug/ral-native"
    artifact(binary)

    def run_case(row, old=None, suffix=""):
        name, op = row["name"] + suffix, row["client"].removeprefix("saga-")
        facts, core = row["value"][1:]
        snapshot, claim = core[1:]
        if old is None:
            forward = pair(["left", pair(nat(7), nat(8))], nat(3))
            previous_audit = pair(pair(nat(9), nat(9)), pair(snapshot, snapshot))
            old = pair(snapshot, pair(cons(forward, nil()), cons(previous_audit, nil())))
        request = pair(facts, claim)
        expected = successor(old, row["expected"])
        schema = schemas[op]
        path = directory / "worlds" / (name + ".json")
        path.parent.mkdir(exist_ok=True)
        save(path, {"memory": [[schema["store"][0], old], [schema["store"][1], request]],
                    "event": "Unit", "events": ["unit", "unit"]})
        artifact(path)
        cost = json_command("saga_pub_cost_" + name, runner + ["--cost", op, str(path)])
        steps, cells = cost["steps"], cost["cells"]
        modes = (("exact", steps, cells, expected, "success", 0, 0),
                 ("spare", steps+7, cells+11, expected, "success", 7, 11),
                 ("before_put", cost["before_put_steps"], cells, old, "steps", 0, 4),
                 ("after_put", cost["after_put_steps"], cells, expected, "steps", 0, 2),
                 ("publication_cells", steps, cost["publication_cells"], old, "cells", 4, 1))
        observed = {}
        for mode, supplied_steps, supplied_cells, next_state, kind, steps_left, cells_left in modes:
            label = name + "_" + mode
            args = [op, str(path), str(supplied_steps), str(supplied_cells)]
            native = json_command("saga_pub_native_" + label, [str(binary)] + args)
            reference = json_command("saga_pub_model_" + label, runner + args)
            report["cases"].append({"name": label, "cost": cost, "native": native, "reference": reference})
            checkpoint()
            require(native == reference, "saga publication native/reference mismatch: " + label)
            observation = native["observation"]
            require(observation["memory"] == [next_state, request] and observation["events"] == ["unit", "unit"],
                    "saga packed publication/frame mismatch: " + label)
            require((native["steps_left"], native["cells_left"]) == (steps_left, cells_left),
                    "saga publication cutpoint credits mismatch: " + label)
            if kind == "success":
                require(observation == {"kind": "success", "type": schema["result"], "value": row["expected"],
                        "memory": [next_state, request], "events": ["unit", "unit"]},
                        "saga public result mismatch: " + label)
            else:
                require(observation["kind"] == "resource" and observation["resource"] == kind,
                        "saga publication exhaustion classification: " + label)
            observed[mode] = native
        return observed

    observations = {}
    for row in rows:
        observations[row["name"]] = run_case(row)
    by_name = {row["name"]: row for row in rows}
    # These continuations use the actual state after a resource error, not a fresh
    # model-derived substitute. Already-checked prior observations prevent masking.
    committed = observations["saga-begin-command-tag"]["after_put"]["observation"]["memory"][0]
    run_case(by_name["saga-begin-twice"], committed, "_after_lost_response")
    leased = run_case(by_name["saga-lease-current"], committed, "_after_observed_begin")
    lease_state = leased["exact"]["observation"]["memory"][0]
    run_case(by_name["saga-ack-before-expiry"], lease_state, "_after_observed_lease")
    run_case(by_name["saga-uncertain-not-ack"], lease_state, "_after_observed_lease")
    report["completed"] = True
    checkpoint()
