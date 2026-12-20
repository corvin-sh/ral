"""Finite production snapshot evidence; external adapter premises stay explicit."""
from __future__ import annotations

import json
from pathlib import Path
import re
import sys

from bootstrap_support.evidence import digest, command_timeout
from proofs.native_build import stage_native_modules


BUDGET_MODES = ("exact", "spare", "short_steps", "short_cells")
BYTE_CAP = 8 * 1024 * 1024
LIFETIME = 86400


def _pair(a, b):
    return ["pair", a, b]


def _nat(n):
    return ["nat", n]


def _bool(value):
    return ["left" if value else "right", "unit"]


def _scalar(value):
    if type(value) is not int or not 0 <= value < 1 << 64:
        raise ValueError("snapshot scalar must fit unsigned 64 bits")
    result = "unit"
    for position in range(64):
        result = _pair(_bool(bool((value >> position) & 1)), result)
    return result


def _list(values):
    result = ["roll", ["left", "unit"]]
    for value in reversed(values):
        result = ["roll", ["right", _pair(value, result)]]
    return result


def _binding(query=(1, 2), authority=(3, 4), history=(5,)):
    return _pair(_list(list(map(_nat, query))),
                 _pair(_list(list(map(_nat, authority))), _list(list(map(_nat, history)))))


def _row(policy=True, owner=(1, 2), exists=True):
    identity = lambda values: _pair(*map(_nat, values))
    return _pair(_pair(identity((1, 2)), identity(owner)), _pair(_bool(exists), _bool(policy)))


def _current(now=5, binding=None, keys=(1, 2, 3), sources=None, session=True):
    facts = _pair(_bool(session), _pair(_row(), _pair(_list([]),
                  _list([_row(), _row(), _row()] if sources is None else sources))))
    return _pair(_scalar(now), _pair(_binding() if binding is None else binding,
                                   _pair(_list(list(map(_nat, keys))), facts)))


def _content(rows, aggregate=77):
    return _pair(_binding(), _pair(_list(list(map(_nat, rows))),
                                  _pair(_list(list(map(_nat, (1, 2, 3)))), _nat(aggregate))))


def _page(rows, offset, limit, aggregate=77):
    """Python slicing/counting oracle; aggregate is opaque, never recomputed."""
    following = (["right", _nat(offset + limit)]
                 if offset + limit < len(rows) else ["left", "unit"])
    return _pair(_list(list(map(_nat, rows[offset:offset + limit]))),
                 _pair(_nat(len(rows)), _pair(_nat(aggregate), following)))


def fixtures():
    """Expected admission decisions are manual, not read from Lean/cost output.

    Serialized byte lengths are asserted external adapter measurements, NOT sizes
    of these JSON encodings. Complete keys/facts include all protected sources,
    including rows outside the visible page and aggregate dependencies.
    """
    cases = []
    base = [11, 22, 33]
    denied = ["left", "unit"]

    def add(name, client, value, expected, **facts):
        cases.append({"name": name, "client": client, "value": value,
                      "expected": expected, **facts})

    def create(name, rows=base, limit=1, size=128, active=0, allowed=True, current=None, now=5):
        content = _content(rows)
        value = _pair(_current(now=now) if current is None else current,
                      _pair(_scalar(size), _pair(_nat(active), _pair(_nat(limit), content))))
        expected = (["right", _pair(_pair(_scalar(now + LIFETIME), content), _page(rows, 0, limit))]
                    if allowed else denied)
        add(name, "create", value, expected, serialized_bytes_adapter_input=size,
            materialized_row_count=len(rows), admission_expected=allowed)

    # Put positive production creation first, so the continuation must consume its
    # observed retained state. No reduced byte cap, lifetime, or policy is used.
    create("create-frozen-origin")
    for now in ((1 << 63) - 1, (1 << 64) - 1 - LIFETIME,
                (1 << 64) - LIFETIME, (1 << 64) - 1):
        create(f"create-clock-{now}", now=now, allowed=now + LIFETIME < 1 << 64)
    for count in (0, 1, 1000, 1001):
        create(f"create-rows-{count}", rows=list(range(count)), limit=100, allowed=count <= 1000)
    for limit in (0, 1, 100, 101):
        create(f"create-pagebound-{limit}", limit=limit, allowed=1 <= limit <= 100)
    for size in (BYTE_CAP - 1, BYTE_CAP, BYTE_CAP + 1):
        create(f"create-bytecap-{size}", size=size, allowed=size <= BYTE_CAP)
    for active in (99, 100, 101):
        create(f"create-active-{active}", active=active, allowed=active < 100)
    create("create-ephemeral-no-slot", rows=[11], active=101)
    for field, binding in (("query", _binding(query=(1, 9))),
                           ("authority", _binding(authority=(3, 9))),
                           ("history", _binding(history=(9,)))):
        create("create-mismatch-" + field, current=_current(binding=binding), allowed=False)
    create("create-revoked-outside-page", current=_current(sources=[_row(), _row(), _row(False)]),
           allowed=False)
    create("create-incomplete-source-facts", current=_current(sources=[_row(), _row()]), allowed=False)
    create("create-source-key-mismatch", current=_current(keys=(1, 2, 4)), allowed=False)
    create("create-revoked-session", current=_current(session=False), allowed=False)

    def continuation(name, offset=1, limit=1, quotient=1, now=6, allowed=True,
                     current=None, rows=base, origin="create-frozen-origin"):
        saved = _pair(_scalar(5 + LIFETIME), _content(rows))
        value = _pair(_current(now=now) if current is None else current,
                      _pair(saved, _pair(_nat(offset), _pair(_nat(limit), _nat(quotient)))))
        expected = (["right", _pair(saved, _page(rows, offset, limit))] if allowed else denied)
        add(name, "continue", value, expected, snapshot_from=origin,
            materialized_row_count=len(rows), admission_expected=allowed)

    for limit in (0, 1, 100, 101):
        continuation(f"continue-pagebound-{limit}", offset=0, limit=limit, quotient=0,
                     allowed=1 <= limit <= 100)
    for now in (86404, 86405, 86406, (1 << 63) - 1, (1 << 64) - 1):
        continuation(f"continue-expiry-{now}", now=now, allowed=now < 86405)
    for offset in (0, 1, 2, 3, 4):
        continuation(f"continue-offset-{offset}", offset=offset, quotient=offset, allowed=offset < 3)
    continuation("continue-misaligned", offset=1, limit=2, quotient=0, allowed=False)
    continuation("continue-wrong-alignment-witness", offset=2, limit=1, quotient=1, allowed=False)
    for field, binding in (("query", _binding(query=(1, 9))),
                           ("authority", _binding(authority=(3, 9))),
                           ("history", _binding(history=(9,)))):
        continuation("continue-mismatch-" + field, current=_current(now=6, binding=binding), allowed=False)
    # Page at offset 1 contains only row 22. Source 3 is still checked before any
    # count/aggregate disclosure: denial has no Page component at all.
    continuation("continue-revoked-outside-page", current=_current(now=6,
                 sources=[_row(), _row(), _row(False)]), allowed=False)
    continuation("continue-incomplete-source-facts", current=_current(now=6, sources=[_row(), _row()]),
                 allowed=False)
    continuation("continue-source-key-mismatch", current=_current(now=6, keys=(1, 2, 4)), allowed=False)
    continuation("continue-revoked-session", current=_current(now=6, session=False), allowed=False)
    continuation("continue-refreshed-facts-frozen-payload", current=_current(now=7))
    continuation("continue-production-final-page", rows=list(range(1000)), offset=900, limit=100,
                 quotient=9, origin="create-rows-1000")

    # Pure page is deliberately not an admission API: zero/101 limits and 1001
    # rows are valid slicing inputs but do not bypass the production guard.
    for count in (0, 1, 1000, 1001):
        rows = list(range(count))
        for limit in (0, 1, 100, 101):
            add(f"page-rows-{count}-limit-{limit}", "page",
                _pair(_content(rows), _pair(_nat(0), _nat(limit))), _page(rows, 0, limit))
    for offset in (2, 3, 4):
        add(f"page-offset-{offset}", "page", _pair(_content(base), _pair(_nat(offset), _nat(1))),
            _page(base, offset, 1))
    return cases


def check_snapshots(root, output, lean, environment, manifest, execute, require):
    """Keep deep 1001-row fixtures, restoring the caller's Python stack setting.

    The supplied execute owns the environment and command stdout/stderr receipts,
    just as in check_domains/check_values. No commands run when this is imported.
    """
    previous = sys.getrecursionlimit()
    try:
        sys.setrecursionlimit(max(previous, 20000))
        return _check_snapshots(root, output, lean, environment, manifest, execute, require)
    finally:
        sys.setrecursionlimit(previous)


def _check_snapshots(root, output, lean, environment, manifest, execute, require):
    root, output = Path(root).resolve(), Path(output).resolve()
    directory = output / "snapshots"
    corpus = directory / "corpus"
    corpus.mkdir(parents=True)
    target = corpus / "target"
    rows = fixtures()
    report = {
        "sources": {}, "artifacts": {}, "receipts": {}, "programs": [], "cases": [], "failures": [],
        "fixture_count": len(rows), "planned_case_count": len(rows) * len(BUDGET_MODES),
        "scope": "productionClient Nat Nat with structural u64 clock/byte fields, checked expiry, and pure page; finite native/reference evidence",
        "policy": {"rows": 1000, "bytes": BYTE_CAP, "active": 100, "lifetime": LIFETIME, "page": 100},
        "premises": [
            "Byte count is a correct external serialized-size measurement, not this fixture JSON size.",
            "Materialization is complete, selected/projected/joined/ordered correctly; aggregates are opaque inputs.",
            "Source keys injectively identify table+row and enumerate EVERY protected dependency, including aggregates.",
            "Fresh source facts correspond in order to the complete keys, not only the visible page.",
            "Query/authority/history bindings are full injective canonical representations, not hashes.",
            "Clock, active nonexpired snapshot count after collection, lookup authenticity and durable publication are adapter duties.",
            "Only Page is public; the returned Snapshot is retained internal state, not disclosure.",
        ],
        "cost_units": "CEK steps and cumulative logical cells, not physical allocations/time/stack",
        "physical_cost_risks": [
            "Clock, expiry, and serialized byte count use 64 Bool fields; production bounds are unchanged.",
            "Nat-fold row counts/indices and structural slicing of 1000/1001 rows can still cause large costs, stack use or timeouts.",
            "Deep recursive JSON/Lean/Rust values and destruction require physical stack; Python limit is raised only locally.",
            "Generated Rust checking, toolchain, BigUint/Arc/JSON and physical resources remain native refinement premises.",
        ],
    }
    manifest["snapshot_clients"] = report
    pending = {row["name"] + "_" + mode for row in rows for mode in BUDGET_MODES}

    def save(path, value):
        # Indenting nested list encodings grows quadratically with row count.
        path.write_text(json.dumps(value, separators=(",", ":"), sort_keys=True) + "\n", encoding="utf-8")

    def checkpoint():
        report["unexecuted_cases"] = sorted(pending)
        report["unexecuted_case_count"] = len(pending)
        report["completed_case_count"] = len(report["cases"])
        save(directory / "results.json", report)

    def artifact(path):
        report["artifacts"][str(path.relative_to(output))] = digest(path.read_bytes())

    def failure(stage, reason):
        report["failures"].append({"stage": stage, "reason": reason})
        checkpoint()

    def freeze(relative):
        data = (root / relative).read_bytes()
        report["sources"][relative] = digest(data)
        path = directory / "frozen" / relative
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
        artifact(path)
        return data

    save(directory / "fixtures.json", rows)
    artifact(directory / "fixtures.json")
    checkpoint()
    for relative in ("proofs/snapshot_checks.py", "proofs/native_build.py", "bootstrap_support/evidence.py"):
        freeze(relative)
    (corpus / "rt.rs").write_bytes(freeze("proofs/native_runtime.rs"))
    for name in ("Cargo.toml", "Cargo.lock"):
        (corpus / name).write_bytes(freeze("proofs/native/" + name))
    (corpus / "runtime").mkdir()
    (corpus / "runtime/Cargo.toml").write_bytes(freeze("proofs/native/runtime/Cargo.toml"))
    modules_pending, seen = ["Ral.SnapshotRun"], set()
    while modules_pending:
        module = modules_pending.pop()
        if module in seen:
            continue
        seen.add(module)
        data = freeze("proofs/" + module.replace(".", "/") + ".lean")
        source = output / (module.replace(".", "/") + ".lean")
        checkpoint()
        require(source.is_file() and source.read_bytes() == data,
                "snapshot compiled source mismatch: " + module)
        for imports in re.findall(r"^import\s+([^\n]+)", data.decode(), re.MULTILINE):
            modules_pending.extend(name for name in imports.split() if name.startswith("Ral."))

    def command(name, argv, timeout=None):
        timeout = command_timeout(manifest, timeout)
        receipt = execute(name, argv, timeout=timeout)
        report["receipts"][name] = receipt
        for path in sorted((output / "commands" / name).rglob("*")):
            if path.is_file():
                artifact(path)
        checkpoint()
        if receipt.get("returncode") != 0:
            failure(name, "command failed; original receipt/stdout/stderr retained")
            return False
        return True

    def module_command(name, argv, timeout=None):
        timeout = command_timeout(manifest, timeout)
        command(name, argv, timeout=timeout)
        return report["receipts"][name]

    def json_command(name, argv):
        if not command(name, argv):
            return None
        try:
            value = json.loads((output / "commands" / name / "stdout").read_text())
        except (ValueError, OSError, RecursionError) as error:
            failure(name, str(error))
            return None
        if not isinstance(value, dict):
            failure(name, "command omitted JSON object")
            return None
        return value

    runner = [lean, "--run", str(output / "Ral/SnapshotRun.lean")]
    schemas, modules, dispatch, lengths = {}, [], [], []
    for client in ("create", "continue", "page"):
        emitted = json_command("snapshot_emit_" + client, runner + ["--emit", client])
        if emitted is None:
            continue
        if emitted.get("status") != "compiled" or emitted.get("renderer_checked") is not True:
            failure("emit_" + client, "independent renderer checker rejected client")
            continue
        schemas[client] = emitted["schema"]
        name = "snapshot_" + client
        (corpus / (name + ".rs")).write_text(emitted["program"])
        save(corpus / (name + ".json"), emitted["schema"])
        artifact(corpus / (name + ".rs")); artifact(corpus / (name + ".json"))
        lengths.append(len(emitted["program"]))
        report["programs"].append({"client": client, "renderer_checked": True,
                                  "source_bytes": (corpus / (name + ".rs")).stat().st_size})
        modules.append((name, name + ".rs"))
        dispatch.append(f'        "{client}" => rt::run_cli_args({name}::entry, include_str!("{name}.json"), &args[1..]),')
    modules = stage_native_modules(corpus, modules, module_command, require, artifact,
                                   "snapshot_native", recursion_limit=max(lengths, default=0) + 256)
    (corpus / "main.rs").write_text('#![recursion_limit = "' + str(max(lengths, default=0) + 256) + '"]\nuse ral_native_runtime as rt;\n' +
        '\n'.join(modules) + '\nfn main() {\n    let args: Vec<String> = std::env::args().skip(1).collect();\n' +
        '    if args.len() != 4 { std::process::exit(2); }\n    match args[0].as_str() {\n' +
        '\n'.join(dispatch) + '\n        _ => std::process::exit(2),\n    }\n}\n')
    for name in ("main.rs", "rt.rs", "Cargo.toml", "Cargo.lock", "runtime/Cargo.toml"):
        artifact(corpus / name)
    built = command("snapshot_native_build", ["cargo", "build", "--locked", "--offline", "--jobs", "4", "--manifest-path",
                    str(corpus / "Cargo.toml"), "--target-dir", str(target)], timeout=600)
    binary = target / "debug/ral-native"
    built = built and binary.is_file()
    if built:
        artifact(binary)
    else:
        failure("native_build", "native executable unavailable; no native passes claimed")

    observed = {}
    for index, row in enumerate(rows):
        client, name, value = row["client"], row["name"], row["value"]
        if client not in schemas:
            failure(name, "client emission unavailable")
            continue
        if "snapshot_from" in row:
            origin = row["snapshot_from"]
            if origin not in observed:
                failure(name, "observed successful creation unavailable: " + origin)
                continue
            # Replace only retained state, never expected values, using the actual
            # successful native output already matched against the independent oracle.
            value = _pair(value[1], _pair(observed[origin], value[2][2]))
        schema = schemas[client]
        path = directory / "worlds" / (name + ".json")
        path.parent.mkdir(exist_ok=True)
        events = ["unit"] * (1 + index % 3)
        save(path, {"memory": [[schema["store"][0], value]], "event": "Unit", "events": events})
        artifact(path)
        cost = json_command("snapshot_cost_" + name, runner + ["--cost", client, str(path)])
        if cost is None:
            # Preserve the full pending corpus; a failed prerequisite is not a pass.
            # Do not repeat an unusable cost computation for every later fixture.
            break
        steps, cells = cost.get("steps"), cost.get("cells")
        if type(steps) is not int or type(cells) is not int or steps <= 0 or cells <= 0:
            failure(name, "cost did not contain positive integer steps/cells")
            continue
        report.setdefault("costs", {})[name] = cost
        checkpoint()
        if not built:
            continue
        budgets = (("exact", steps, cells), ("spare", steps + 17, cells + 19),
                   ("short_steps", steps - 1, cells), ("short_cells", steps, cells - 1))
        budget_path = directory / "worlds" / (name + "-budgets.json")
        save(budget_path, [[step_budget, cell_budget] for _, step_budget, cell_budget in budgets])
        artifact(budget_path)
        reference_name = "snapshot_models_" + name
        batch = json_command(reference_name,
                             runner + ["--batch", client, str(path), str(budget_path)])
        models = None if batch is None else batch.get("observations")
        if batch is not None and (not isinstance(models, list) or len(models) != len(budgets)):
            failure(reference_name, "reference batch omitted budget observations")
            models = None
        for mode_index, (mode, supplied_steps, supplied_cells) in enumerate(budgets):
            label = name + "_" + mode
            arguments = [client, str(path), str(supplied_steps), str(supplied_cells)]
            native = json_command("snapshot_native_" + label, [str(binary)] + arguments)
            if native is None or models is None:
                continue
            reference = models[mode_index]
            observation = native.get("observation", {})
            errors = []
            if native != reference:
                errors.append("native/reference mismatch")
            if observation.get("memory") != [value] or observation.get("events") != events:
                errors.append("pure client changed world")
            if native.get("status") != "executed":
                errors.append("missing executed status")
            if mode in ("exact", "spare"):
                expected = {"kind": "success", "type": schema["result"], "value": row["expected"],
                            "memory": [value], "events": events}
                if observation != expected:
                    errors.append("independent frozen-page/admission oracle mismatch")
                if (native.get("steps_left"), native.get("cells_left")) != (
                        supplied_steps - steps, supplied_cells - cells):
                    errors.append("exact/spare budget credit mismatch")
            elif (observation.get("kind"), observation.get("resource")) != (
                    "resource", "steps" if mode == "short_steps" else "cells"):
                errors.append("exhausted budget boundary mismatch")
            report["cases"].append({"name": label, "cost": cost, "passed": not errors,
                                    "native_stdout": str((output / "commands" /
                                        ("snapshot_native_" + label) / "stdout").relative_to(output)),
                                    "reference_stdout": str((output / "commands" /
                                        reference_name / "stdout").relative_to(output)),
                                    "reference_index": mode_index})
            pending.discard(label)
            if errors:
                failure(label, "; ".join(errors))
            elif mode == "exact" and client == "create" and row["admission_expected"]:
                observed[name] = observation["value"][1][1]
            checkpoint()
    checkpoint()
    require(not report["failures"] and not pending,
            "snapshot acceptance incomplete/failed; see snapshots/results.json and original command receipts")
