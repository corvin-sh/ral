"""Finite imported signed-word/ordered-map/set evidence, not universal host refinement."""
from __future__ import annotations

import json
from pathlib import Path
import re

from bootstrap_support.evidence import digest, save, command_timeout
from proofs.native_build import stage_native_modules


WIDTHS = (1, 4, 64)
BUDGET_MODES = ("exact", "spare", "short_steps", "short_cells")


def _pair(left, right):
    return ["pair", left, right]


def _nat(value):
    return ["nat", value]


def _natural(value):
    """Canonical unbounded binary natural; the positive terminal denotes one."""
    if type(value) is not int or value < 0:
        raise ValueError("binary natural requires a nonnegative integer")
    if value == 0:
        return ["left", "unit"]
    positive = ["roll", ["left", "unit"]]
    for position in reversed(range(value.bit_length() - 1)):
        digit = ["left" if (value >> position) & 1 else "right", "unit"]
        positive = ["roll", ["right", _pair(digit, positive)]]
    return ["right", positive]


def _sequence(values):
    result = ["roll", ["left", "unit"]]
    for value in reversed(values):
        result = ["roll", ["right", _pair(value, result)]]
    return result


def _bits(width, value):
    return [digit == "1" for digit in f"{value % (1 << width):0{width}b}"]


def _word(bits):
    return _sequence([["left" if bit else "right", "unit"] for bit in bits])


def _signed_expected(width, left, right):
    # Decode two's complement, add unbounded Python integers, and range-check.
    # This does not reproduce the library's ripple carry or overflow truth table.
    if len(left) != width or len(right) != width:
        return ["left", "unit"]
    def integer(bits):
        unsigned = int("".join("1" if bit else "0" for bit in bits), 2)
        return unsigned - (1 << width) if bits[0] else unsigned
    total = integer(left) + integer(right)
    bound = 1 << (width - 1)
    if not -bound <= total < bound:
        return ["left", "unit"]
    return ["right", _word(_bits(width, total))]


def _entries(entries, unit=False):
    return _sequence([_pair(_nat(key), "unit" if unit else _nat(value))
                      for key, value in entries])


def _collection_expected(operation, key, entries, value=None, unit=False):
    # Put/insert fixtures are canonical only: a Python dictionary followed by
    # numeric key sorting is independent of the provider's structural fold.
    if operation in ("put", "insert", "insert-twice"):
        mapping = dict(entries)
        mapping[key] = value
        return _entries(sorted(mapping.items()), unit)
    if operation == "lookup":
        # Raw-list contract explicitly says first match wins (not dict last-wins).
        for old_key, old_value in entries:
            if old_key == key:
                return ["right", "unit" if unit else _nat(old_value)]
        return ["left", "unit"]
    # Raw-list erase explicitly removes every match without sorting the survivors.
    return _entries([(old_key, old_value) for old_key, old_value in entries
                     if old_key != key], unit)


def fixtures():
    """108 distinct inputs/client fixtures; four budgets each yield 432 cases."""
    rows = []
    def add(name, client, value, expected, **facts):
        rows.append({"name": name, "client": client, "value": value,
                     "expected": expected, **facts})
    for width in WIDTHS:
        bound = 1 << (width - 1)
        pairs = (("zero", 0, 0), ("minimum-zero", -1, 0),
                 ("zero-minimum", 0, -1), ("negative-overflow", -1, -1)) if width == 1 else (
            ("zero", 0, 0), ("minimum-zero", -bound, 0), ("maximum-zero", bound-1, 0),
            ("negative-overflow", -bound, -1), ("positive-overflow-no-carry", bound-1, 1),
            ("minimum-plus-minimum", -bound, -bound), ("maximum-plus-maximum", bound-1, bound-1),
            ("opposite-extrema", -bound, bound-1), ("carry-without-overflow", -1, 1),
            ("negative-carry-without-overflow", -1, -1), ("positive-in-range", 1, 1),
            ("maximum-minus-one", bound-1, -1))
        inputs = [(name, _bits(width, left), _bits(width, right)) for name, left, right in pairs]
        zero = [False] * width
        inputs.extend((("empty-left", [], zero), ("empty-right", zero, []),
                       ("empty-both", [], []), ("long-left", zero + [False], zero),
                       ("long-right", zero, zero + [False])))
        if width > 1:
            inputs.extend((("short-left", zero[:-1], zero), ("short-right", zero, zero[:-1])))
        client = f"signed-add-{width}"
        for label, left, right in inputs:
            add(client+"-"+label, client, _pair(_word(left), _word(right)),
                _signed_expected(width, left, right), width=width,
                left_bits=left, right_bits=right)

    base = [(2, 20), (4, 40), (6, 60)]
    canonical = [("empty", 4, [])] + [(label, key, base) for label, key in (
        ("front", 1), ("middle", 3), ("end", 7),
        ("present-front", 2), ("present-middle", 4), ("present-end", 6))]
    raw = [(4, 40), (1, 10), (4, 41), (2, 20)]
    noncanonical = [("raw-"+label, key, raw) for label, key in (
        ("duplicate", 4), ("present", 1), ("absent", 3))]
    for unit in (False, True):
        family = "set" if unit else "map"
        operations = ("insert", "insert-twice", "lookup", "erase") if unit else ("put", "lookup", "erase")
        for operation in operations:
            client = family+"-"+operation
            inputs = canonical + (noncanonical if operation in ("lookup", "erase") else [])
            for label, key, entries in inputs:
                payload = None if unit else 99
                argument = _pair(_nat(key), _nat(payload)) if operation == "put" else _nat(key)
                add(client+"-"+label, client, _pair(argument, _entries(entries, unit)),
                    _collection_expected(operation, key, entries, payload, unit),
                    canonical=not label.startswith("raw-"), key=key,
                    entries=[[old_key, None if unit else old_value] for old_key, old_value in entries])
    return rows


def check_values(root, output, lean, environment, manifest, execute, require):
    """Use the caller's evidence executor/environment, as check_domains does."""
    root, output = Path(root).resolve(), Path(output).resolve()
    directory = output / "values"
    corpus = directory / "corpus"
    corpus.mkdir(parents=True)
    target = corpus / "target"
    report = {"sources": {}, "artifacts": {}, "receipts": {}, "programs": [], "cases": [],
              "scope": "finite imported signed addition and Nat-key Nat/Unit collection executions; "
                       "not production scalar/key/capacity/ownership or universal native refinement",
              "cost_units": "exact CEK steps and cumulative logical cells, not physical allocations",
              "native_refinement": "conditional Rust/BigUint/Arc/JSON/toolchain boundary",
              "noncanonical_scope": "lookup first match and erase all matches only; no normalization claimed"}
    manifest["value_clients"] = report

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

    for relative in ("proofs/value_checks.py", "proofs/native_build.py", "bootstrap_support/evidence.py"):
        freeze(relative)
    (corpus / "rt.rs").write_bytes(freeze("proofs/native_runtime.rs"))
    for name in ("Cargo.toml", "Cargo.lock"):
        (corpus / name).write_bytes(freeze("proofs/native/"+name))
    (corpus / "runtime").mkdir()
    (corpus / "runtime/Cargo.toml").write_bytes(freeze("proofs/native/runtime/Cargo.toml"))
    pending, seen = ["Ral.ValueRun"], set()
    while pending:
        module = pending.pop()
        if module in seen:
            continue
        seen.add(module)
        data = freeze("proofs/"+module.replace(".", "/")+".lean")
        source = output / (module.replace(".", "/")+".lean")
        checkpoint()
        require(source.is_file() and source.read_bytes() == data,
                "value compiled source mismatch: "+module)
        for imports in re.findall(r"^import\s+([^\n]+)", data.decode(), re.MULTILINE):
            pending.extend(name for name in imports.split() if name.startswith("Ral."))

    def command(name, argv, timeout=None):
        timeout = command_timeout(manifest, timeout)
        receipt = execute(name, argv, timeout=timeout)
        report["receipts"][name] = receipt
        for path in sorted((output / "commands" / name).rglob("*")):
            if path.is_file():
                artifact(path)
        # Preserve the receipt, stdout/stderr hashes, and prior results even on failure.
        checkpoint()
        require(receipt["returncode"] == 0, "value command failed: "+name)
        return receipt

    def json_command(name, argv):
        command(name, argv)
        value = json.loads((output / "commands" / name / "stdout").read_text())
        require(isinstance(value, dict), "value command omitted object: "+name)
        return value

    runner = [lean, "--run", str(output / "Ral/ValueRun.lean")]
    rows, schemas, modules, dispatch, lengths = fixtures(), {}, [], [], []
    report["fixture_count"] = len(rows)
    report["planned_case_count"] = len(rows) * len(BUDGET_MODES)
    save(directory / "fixtures.json", rows)
    artifact(directory / "fixtures.json")
    for client in sorted({row["client"] for row in rows}):
        name = client.replace("-", "_")
        emitted = json_command("value_emit_"+name, runner+["--emit", client])
        require(emitted.get("status") == "compiled" and emitted.get("renderer_checked") is True,
                "value renderer rejected "+client)
        schemas[client] = emitted["schema"]
        (corpus / (name+".rs")).write_text(emitted["program"])
        save(corpus / (name+".json"), emitted["schema"])
        artifact(corpus / (name+".rs"))
        artifact(corpus / (name+".json"))
        lengths.append(len(emitted["program"]))
        report["programs"].append({"client": client, "source_bytes": (corpus / (name+".rs")).stat().st_size})
        modules.append((name, name + ".rs"))
        dispatch.append(f'        "{client}" => rt::run_cli_args({name}::entry, include_str!("{name}.json"), &args[1..]),')
    modules = stage_native_modules(corpus, modules, command, require, artifact,
                                   "value_native", recursion_limit=max(lengths) + 256)
    (corpus / "main.rs").write_text('#![recursion_limit = "'+str(max(lengths)+256)+'"]\nuse ral_native_runtime as rt;\n'+
        '\n'.join(modules)+'\nfn main() {\n    let args: Vec<String> = std::env::args().skip(1).collect();\n'+
        '    if args.len() != 4 { std::process::exit(2); }\n    match args[0].as_str() {\n'+
        '\n'.join(dispatch)+'\n        _ => std::process::exit(2),\n    }\n}\n')
    for name in ("main.rs", "rt.rs", "Cargo.toml", "Cargo.lock", "runtime/Cargo.toml"):
        artifact(corpus / name)
    command("value_native_build", ["cargo", "build", "--locked", "--offline", "--jobs", "4", "--manifest-path",
            str(corpus / "Cargo.toml"), "--target-dir", str(target)], timeout=600)
    binary = target / "debug/ral-native"
    require(binary.is_file(), "value native executable missing")
    artifact(binary)
    for index, row in enumerate(rows):
        client, name, value = row["client"], row["name"], row["value"]
        schema = schemas[client]
        path = directory / "worlds" / (name+".json")
        path.parent.mkdir(exist_ok=True)
        events = ["unit"] * (1 + index % 3)
        save(path, {"memory": [[schema["store"][0], value]], "event": "Unit", "events": events})
        artifact(path)
        cost = json_command("value_cost_"+name, runner+["--cost", client, str(path)])
        steps, cells = cost["steps"], cost["cells"]
        require(isinstance(steps, int) and isinstance(cells, int) and steps > 0 and cells > 0,
                "value invalid positive costs: "+name)
        budgets = (("exact", steps, cells), ("spare", steps+17, cells+19),
                   ("short_steps", steps-1, cells), ("short_cells", steps, cells-1))
        for mode, supplied_steps, supplied_cells in budgets:
            label = name+"_"+mode
            arguments = [client, str(path), str(supplied_steps), str(supplied_cells)]
            native = json_command("value_native_"+label, [str(binary)]+arguments)
            model = json_command("value_model_"+label, runner+arguments)
            report["cases"].append({"name": label, "steps": supplied_steps, "cells": supplied_cells,
                                    "exact_cost": cost, "native": native, "reference": model})
            checkpoint()
            require(native == model, "value native/reference mismatch: "+label)
            observation = native["observation"]
            require(observation["memory"] == [value] and observation["events"] == events,
                    "pure value client changed world: "+label)
            if mode in ("exact", "spare"):
                require(native.get("status") == "executed" and observation == {
                        "kind": "success", "type": schema["result"], "value": row["expected"],
                        "memory": [value], "events": events}, "value independent result mismatch: "+label)
                require((native["steps_left"], native["cells_left"]) ==
                        (supplied_steps-steps, supplied_cells-cells), "value exact credit mismatch: "+label)
            else:
                require(observation["kind"] == "resource" and observation["resource"] ==
                        ("steps" if mode == "short_steps" else "cells"), "value budget boundary: "+label)
    report["completed"] = True
    checkpoint()
