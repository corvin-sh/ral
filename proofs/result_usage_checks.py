"""Checked P0 Result-use construction evidence, not production source admission.

The Python oracle walks complete semantic values with an explicit stack and uses
sets of complete producer identities for coverage. It never consults Lean output
or equates obligation counts with provenance. The production compiler migration retains the original mandatory
Result worklist allowance (262144); these finite fixtures do not replace it.
"""
from __future__ import annotations

import json
from pathlib import Path
import re

from bootstrap_support.evidence import digest, save, command_timeout
from proofs.native_build import stage_native_modules
from proofs.reference_build import compile_reference
from proofs.value_checks import _natural, _sequence, _pair
from proofs.storage_checks import _compact

MODES = ("exact", "spare", "short_steps", "short_cells")
NUMBER = "number"
UNIT = "unit"
OUTCOME = ("result", NUMBER, NUMBER)
NESTED = ("result", OUTCOME, OUTCOME)
OPTIONAL = ("variant", UNIT, NESTED)
RECORD = ("record", OUTCOME, OUTCOME)


def producer(*path):
    return tuple(path)


def outcome(identity, tag, payload):
    return (tuple(identity), tag, payload)


def encode_origin(identity):
    return _sequence([_natural(n) for n in identity])


def encode(shape, value):
    if shape == UNIT:
        return "unit"
    if shape == NUMBER:
        return _natural(value)
    kind, left, right = shape
    if kind == "record":
        return _pair(encode(left, value[0]), encode(right, value[1]))
    if kind == "variant":
        tag, payload = value
        return [tag, encode(left if tag == "left" else right, payload)]
    identity, tag, payload = value
    return _pair(encode_origin(identity),
                 [tag, encode(left if tag == "left" else right, payload)])


def occurrences(shape, value):
    pending, found = [(shape, value, ())], []
    while pending:
        schema, current, path = pending.pop()
        if schema in (UNIT, NUMBER):
            continue
        kind, left, right = schema
        if kind == "record":
            pending.append((right, current[1], path + (1,)))
            pending.append((left, current[0], path + (0,)))
        elif kind == "variant":
            tag, payload = current
            pending.append((left if tag == "left" else right, payload,
                            path + ((2 if tag == "left" else 3),)))
        else:
            identity, tag, payload = current
            found.append((identity, path))
            pending.append((left if tag == "left" else right, payload,
                            path + ((4 if tag == "left" else 5),)))
    return found


def encode_items(items):
    return _sequence([_pair(encode_origin(identity),
                           _sequence([["nat", n] for n in path]))
                      for identity, path in items])


def covered(required, done, retained):
    available = set(done) | {identity for identity, _ in retained}
    return all(identity in available for identity, _ in required)


def oracle(client, shape, value):
    active = occurrences(shape, value)
    registry = list(active)
    handled = []
    current, current_shape = value, shape

    def match_result():
        nonlocal current, current_shape
        identity, tag, payload = current
        handled.insert(0, identity)
        current = payload
        current_shape = current_shape[1 if tag == "left" else 2]
        return tag

    if client in ("forward", "call"):
        pass
    elif client == "discard":
        current, current_shape = None, UNIT
    elif client == "inspect":
        match_result()
        current, current_shape = None, UNIT
    elif client in ("nested", "partial", "branch"):
        tag = match_result()
        if client == "nested" or (client == "branch" and tag == "left"):
            match_result()
        current, current_shape = None, UNIT
    elif client == "optional":
        tag, current = current
        current_shape = shape[1 if tag == "left" else 2]
        if tag == "right":
            match_result()
            match_result()
        current, current_shape = None, UNIT
    elif client == "project":
        current, current_shape = current[0], shape[1]
    elif client == "record":
        left, right = current
        local = occurrences(shape[1], left)
        active.extend((identity, (0,) + path) for identity, path in local)
        current, current_shape = left, shape[1]
        match_result()
        current, current_shape = right, shape[2]
        match_result()
        current, current_shape = None, UNIT
    elif client == "duplicate":
        current, current_shape = (current, current), ("record", shape, shape)
    elif client == "wrap":
        current, current_shape = ("right", current), ("variant", UNIT, shape)
    elif client in ("construct", "construct-error", "constructed-discard",
                    "constructed-match", "constructed-error-match"):
        identity = producer(900)
        if identity in handled or identity in {p for p, _ in registry}:
            return ["left", "unit"]
        active.insert(0, (identity, ()))
        registry.insert(0, (identity, ()))
        side = "right" if client in ("construct-error", "constructed-error-match") else "left"
        current, current_shape = outcome(identity, side, current), ("result", shape, shape)
        if client in ("constructed-match", "constructed-error-match"):
            match_result()
            match_result()
        if client not in ("construct", "construct-error"):
            current, current_shape = None, UNIT
    elif client in ("recreate", "recreate-error", "recreate-discard"):
        match_result()
        identity = producer(900)
        if identity in handled or identity in {p for p, _ in registry}:
            return ["left", "unit"]
        active.insert(0, (identity, ()))
        registry.insert(0, (identity, ()))
        side = "right" if client == "recreate-error" else "left"
        current, current_shape = outcome(identity, side, None), ("result", UNIT, UNIT)
        if client == "recreate-discard":
            current, current_shape = None, UNIT
    elif client == "framed-construction":
        identity = producer(900)
        if identity in handled or identity in {p for p, _ in registry}:
            return ["left", "unit"]
        left, right = current
        local = [(identity, ())] + occurrences(shape[1], left)
        registry.insert(0, (identity, ()))
        active.extend((origin, (0,) + path) for origin, path in local)
        current = (outcome(identity, "left", left), right)
        current_shape = ("record", ("result", shape[1], shape[1]), shape[2])
    else:
        raise ValueError(client)
    if not covered(active, handled, occurrences(current_shape, current)):
        return ["left", "unit"]
    ledger = _pair(encode_items(active),
                   _pair(_sequence([encode_origin(p) for p in handled]), encode_items(registry)))
    return ["right", _pair(ledger, encode(current_shape, current))]


def fixtures():
    rows = []

    def add(client, name, shape, value, accepted):
        expected = oracle(client, shape, value)
        if (expected[0] == "right") != accepted:
            raise AssertionError("independent manual acceptance mismatch: " + name)
        rows.append(dict(client=client, name=name, value=encode(shape, value),
                         expected=expected, accepted=accepted))

    for outer in ("left", "right"):
        for inner in ("left", "right"):
            nested = outcome(producer(10), outer,
                             outcome(producer(10, 20), inner, (1 << 130) + 7))
            suffix = outer + "_" + inner
            for client, accepted in (("forward", True), ("call", True), ("discard", False),
                                     ("nested", True), ("partial", False),
                                     ("branch", outer == "left")):
                add(client, client + "_" + suffix, NESTED, nested, accepted)
            add("optional", "optional_some_" + suffix, OPTIONAL, ("right", nested), True)
            add("wrap", "wrap_" + suffix, NESTED, nested, True)
    add("optional", "optional_none", OPTIONAL, ("left", None), True)
    for tag in ("left", "right"):
        scalar = outcome(producer(77, 1 << 100), tag, 0)
        for client, accepted in (("inspect", True), ("duplicate", True), ("construct", True),
                                 ("construct-error", True), ("constructed-error-match", True),
                                 ("constructed-discard", False), ("constructed-match", True)):
            add(client, client + "_" + tag, OUTCOME, scalar, accepted)
        add("project", "project_alias_" + tag, RECORD, (scalar, scalar), True)
        other = outcome(producer(77, (1 << 100) + 1), tag, 0)
        add("project", "project_distinct_equal_payload_" + tag, RECORD, (scalar, other), False)
        add("record", "record_distinct_" + tag, RECORD, (scalar, other), True)
        add("record", "record_alias_" + tag, RECORD, (scalar, scalar), True)
        # A handled old identity cannot name a new Result, on either payload arm.
        unit_outcome = ("result", UNIT, UNIT)
        for client in ("recreate", "recreate-error", "recreate-discard"):
            add(client, client + "_reused_" + tag, unit_outcome,
                outcome(producer(900), tag, None), False)
            add(client, client + "_fresh_" + tag, unit_outcome,
                outcome(producer(901), tag, None), client != "recreate-discard")
        add("framed-construction", "framed_sibling_collision_" + tag, RECORD,
            (scalar, outcome(producer(900), tag, 0)), False)
        add("framed-construction", "framed_fresh_" + tag, RECORD, (scalar, other), True)
        reused = outcome(producer(900), tag, 0)
        add("construct", "construction_existing_payload_" + tag, OUTCOME, reused, False)
        # This raw input violates InitialProvenance for the independently stated
        # distinct outer/inner production events. Computational coverage can pass;
        # the public non-dropping theorem must NOT be claimed for this input.
        invalid = outcome(producer(33), tag, outcome(producer(33), "right", 0))
        add("partial", "invalid_initial_nested_duplicate_" + tag, NESTED, invalid, True)
        rows[-1].update(initial_provenance=False, source_production_events=[0, 1],
                        diagnostic_only=True, scope="invalid-initial-premise-computational-only")
    # Same cardinality and payload, different full origin path: must not be
    # accepted by a count-only or prefix-only checker. Late failures must survive.
    for n in (0, 1, 257):
        required = [(producer(i, 0), (0, i)) for i in range(n)]
        done = [producer(i, 0) for i in range(n)]
        for late_missing in (False, True):
            if not n and late_missing:
                continue
            actual_done = done[:-1] + [producer(n - 1, 1)] if late_missing else done
            value = _pair(_pair(_sequence([encode_origin(p) for p in actual_done]),
                                encode_items([])), encode_items(required))
            accepted = not late_missing
            rows.append(dict(client="coverage", name=f"worklist_{n}_{late_missing}", value=value,
                             expected=["left" if accepted else "right", "unit"], accepted=accepted,
                             diagnostic_only=True))
    return rows


def check_result_usage(root, output, lean, environment, manifest, execute, require):
    root, output = Path(root), Path(output)
    directory = output / "result_usage"
    corpus, target = directory / "native", directory / "target"
    corpus.mkdir(parents=True, exist_ok=True)
    rows = fixtures()
    report = {"completed": False, "sources": {}, "artifacts": {}, "receipts": {}, "cases": [],
              "fixture_count": len(rows), "budget_modes": list(MODES),
              "fixtures": [{key: val for key, val in row.items() if key not in ("value", "expected")}
                           for row in rows],
              "scope": "P0 checked fresh construction; non-dropping assumes InitialProvenance for external inputs",
              "remaining_premises": ["faithful nominal source usage descriptions and producer/alias identities",
                                     "production compiler migration all-path source checker migration and original bound262144 corpus",
                                     "native renderer/runtime correspondence beyond finite evidence"],
              "original_corpus": "preserved, not replaced or declared executed by this helper"}
    manifest["result_usage"] = report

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

    def command(name, argv, timeout=None):
        timeout = command_timeout(manifest, timeout)
        report["active_command"] = name
        checkpoint()
        receipt = execute(name, argv, timeout=timeout)
        report["receipts"][name] = receipt
        for path in sorted((output / "commands" / name).rglob("*")):
            if path.is_file():
                artifact(path)
        checkpoint()
        require(receipt["returncode"] == 0, "result usage command failed: " + name)
        return receipt

    def json_command(name, argv):
        command(name, argv)
        return json.loads((output / "commands" / name / "stdout").read_text())

    for relative in ("proofs/result_usage_checks.py", "proofs/value_checks.py",
                     "proofs/storage_checks.py",
                     "proofs/native_build.py", "proofs/reference_build.py", "proofs/lean-toolchain",
                     "bootstrap_support/evidence.py", "tests/smoke/nested_result_smoke.py", "compiler/verify.ral",
                     "src/verify.rs", "verification/verified-programming/G01/migration-inventory.json"):
        freeze(relative)
    (corpus / "rt.rs").write_bytes(freeze("proofs/native_runtime.rs"))
    (corpus / "runtime").mkdir(exist_ok=True)
    for name in ("Cargo.toml", "Cargo.lock", "runtime/Cargo.toml"):
        (corpus / name).write_bytes(freeze("proofs/native/" + name))
    pending, seen = ["Ral.ResultUsageRun"], set()
    while pending:
        module = pending.pop()
        if module in seen:
            continue
        seen.add(module)
        data = freeze("proofs/" + module.replace(".", "/") + ".lean")
        compiled = output / (module.replace(".", "/") + ".lean")
        require(compiled.is_file() and compiled.read_bytes() == data,
                "result usage compiled source mismatch: " + module)
        for imports in re.findall(r"^import\s+([^\n]+)", data.decode(), re.MULTILINE):
            pending.extend(name for name in imports.split() if name.startswith("Ral."))
    report["reference_build"] = compile_reference(
        root, output, lean, "Ral.ResultUsageRun", command, require, artifact)
    runner = report["reference_build"]["argv"]
    schemas, modules, dispatch = {}, [], []
    for client in sorted({row["client"] for row in rows}):
        alias = client.replace("-", "_")
        emitted = json_command("result_usage_emit_" + alias, runner + ["--emit", client])
        require(emitted.get("status") == "compiled" and emitted.get("renderer_checked") is True,
                "result usage renderer rejected " + client)
        schemas[client] = emitted["schema"]
        (corpus / (alias + ".rs")).write_text(emitted["program"])
        save(corpus / (alias + ".json"), emitted["schema"])
        artifact(corpus / (alias + ".rs")); artifact(corpus / (alias + ".json"))
        modules.append((alias, alias + ".rs"))
        dispatch.append(f'"{client}" => rt::run_cli_args({alias}::entry, include_str!("{alias}.json"), &args[1..]),')
    imports = stage_native_modules(corpus, modules, command, require, artifact, "result_usage")
    (corpus / "main.rs").write_text("use ral_native_runtime as rt;\n" + "\n".join(imports) +
        '\nfn main() { let args: Vec<String> = std::env::args().skip(1).collect();' +
        'if args.len() != 4 { std::process::exit(2); } match args[0].as_str() {\n' +
        "\n".join(dispatch) + '\n_ => std::process::exit(2), }}\n')
    for name in ("main.rs", "rt.rs", "Cargo.toml", "Cargo.lock", "runtime/Cargo.toml"):
        artifact(corpus / name)
    command("result_usage_native_build", ["cargo", "build", "--jobs", "4", "--locked", "--offline",
            "--manifest-path", str(corpus / "Cargo.toml"), "--target-dir", str(target)], timeout=600)
    binary = target / "debug/ral-native"
    artifact(binary)
    for index, row in enumerate(rows):
        client, name, value = row["client"], row["name"], row["value"]
        schema = schemas[client]
        world = directory / "worlds" / (name + ".json")
        world.parent.mkdir(exist_ok=True)
        events = ["unit"] * (1 + index % 3)
        world.write_text(_compact({"memory": [[schema["store"][0], value]], "event": "Unit", "events": events}) + "\n")
        artifact(world)
        cost = json_command("result_usage_cost_" + name, runner + ["--cost", client, str(world)])
        steps, cells = cost["steps"], cost["cells"]
        require(steps > 0 and cells > 0, "result usage nonpositive costs: " + name)
        budgets = ((steps, cells), (steps + 7, cells + 11), (steps - 1, cells), (steps, cells - 1))
        budget_path = world.with_name(name + "-budgets.json")
        save(budget_path, [list(budget) for budget in budgets]); artifact(budget_path)
        reference = json_command("result_usage_models_" + name,
                                 runner + ["--batch", client, str(world), str(budget_path)])
        models = reference.get("observations")
        require(isinstance(models, list) and len(models) == 4, "result usage incomplete budgets: " + name)
        for mode, (supplied_steps, supplied_cells), model in zip(MODES, budgets, models):
            label = name + "_" + mode
            native = json_command("result_usage_native_" + label,
                                  [str(binary), client, str(world), str(supplied_steps), str(supplied_cells)])
            report["cases"].append({"name": label, "client": client, "mode": mode,
                                    "diagnostic_only": row.get("diagnostic_only", False),
                                    "initial_provenance": row.get("initial_provenance", "external-premise"),
                                    "cost": cost, "native_stdout": "commands/result_usage_native_" + label + "/stdout",
                                    "reference_stdout": "commands/result_usage_models_" + name + "/stdout",
                                    "reference_index": MODES.index(mode)})
            checkpoint()
            require(native == model, "result usage full native/reference mismatch: " + label)
            observed = native["observation"]
            require(observed["memory"] == [value] and observed["events"] == events,
                    "result usage world frame changed: " + label)
            if mode in ("exact", "spare"):
                expected = {"kind": "success", "type": schema["result"], "value": row["expected"],
                            "memory": [value], "events": events}
                require(observed == expected, "result usage independent oracle mismatch: " + label)
                require((native["steps_left"], native["cells_left"]) ==
                        (supplied_steps - steps, supplied_cells - cells), "result usage credits: " + label)
            else:
                require(observed["kind"] == "resource" and observed["resource"] ==
                        ("steps" if mode == "short_steps" else "cells"), "result usage exhaustion: " + label)
    report.pop("active_command", None)
    report["completed"] = True
    checkpoint()
