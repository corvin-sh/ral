"""Finite execution evidence for certified binary operators; not native refinement."""
from __future__ import annotations

import json
from pathlib import Path
import re

from bootstrap_support.evidence import digest, save, command_timeout
from proofs.native_build import stage_native_modules


OPERATORS = ("zip", "add", "compare")
WIDTHS = (0, 4, 64)
OBSERVABLES = ("status", "observation", "steps_left", "cells_left")


def _bits(width, value):
    return [] if width == 0 else [digit == "1" for digit in f"{value:0{width}b}"]


def _boolean(value):
    return ["left" if value else "right", "unit"]


def _sequence(values):
    result = ["roll", ["left", "unit"]]
    for value in reversed(values):
        result = ["roll", ["right", ["pair", value, result]]]
    return result


def _word(bits):
    return _sequence([_boolean(bit) for bit in bits])


def _expected(operator, width, lhs, rhs):
    # Independent Python integer arithmetic, not a replay of addModel/compareModel.
    if len(lhs) != width or len(rhs) != width:
        return ["left", "unit"]
    left = int("".join("1" if bit else "0" for bit in lhs) or "0", 2)
    right = int("".join("1" if bit else "0" for bit in rhs) or "0", 2)
    if operator == "zip":
        result = _sequence([["pair", _boolean(a), _boolean(b)] for a, b in zip(lhs, rhs)])
    elif operator == "add":
        total = left + right
        result = ["pair", _boolean(total >= 2**width), _word(_bits(width, total % 2**width))]
    else:
        result = (["left", "unit"] if left < right else
                  ["right", ["left" if left == right else "right", "unit"]])
    return ["right", result]


def _inputs(width):
    pairs = {0: [(0, 0)], 4: [(0, 0), (15, 1), (7, 8), (3, 3), (15, 15)],
             64: [(2**64 - 1, 1), (2**63, 2**63 - 1), (0, 2**64 - 1)]}[width]
    rows = [(f"pair-{i}", _bits(width, a), _bits(width, b)) for i, (a, b) in enumerate(pairs)]
    rows.extend([("left-wrong-width", [False] * (width - 1 if width else 1), [False] * width),
                 ("right-long", [False] * width, [False] * (width + 1))])
    return rows


def check_binary(root, output, lean, environment, manifest, execute, require):
    root, output = Path(root).resolve(), Path(output).resolve()
    directory = output / "binary"
    corpus = directory / "corpus"
    corpus.mkdir(parents=True)
    target = corpus / "target"
    binary = target / "debug/ral-native"
    report = {"sources": {}, "artifacts": {}, "receipts": {}, "programs": [], "cases": [],
              "scope": "finite native/reference executions; universal code laws checked separately",
              "cost_units": "exact CEK steps and cumulative logical cells, not physical allocations",
              "native_refinement": "conditional Rust/BigUint/Arc/JSON/toolchain boundary"}
    manifest["binary_libraries"] = report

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

    for relative in ("proofs/binary_checks.py", "proofs/native_build.py", "bootstrap_support/evidence.py"):
        freeze(relative)
    (corpus / "rt.rs").write_bytes(freeze("proofs/native_runtime.rs"))
    for name in ("Cargo.toml", "Cargo.lock"):
        (corpus / name).write_bytes(freeze("proofs/native/" + name))
    (corpus / "runtime").mkdir()
    (corpus / "runtime/Cargo.toml").write_bytes(freeze("proofs/native/runtime/Cargo.toml"))
    pending, seen = ["Ral.BinaryRun"], set()
    while pending:
        module = pending.pop()
        if module in seen:
            continue
        seen.add(module)
        relative = "proofs/" + module.replace(".", "/") + ".lean"
        data = freeze(relative)
        source = output / (module.replace(".", "/") + ".lean")
        require(source.is_file() and source.read_bytes() == data,
                "binary compiled source mismatch: " + module)
        for imports in re.findall(r"^import\s+([^\n]+)", data.decode(), re.MULTILINE):
            pending.extend(name for name in imports.split() if name.startswith("Ral."))

    def command(name, argv, expected=0, timeout=None):
        timeout = command_timeout(manifest, timeout)
        receipt = execute(name, argv, timeout=timeout)
        require(receipt["returncode"] == expected, "binary command exit mismatch: " + name)
        report["receipts"][name] = receipt
        path = output / "commands" / name
        for item in sorted(path.rglob("*")):
            if item.is_file():
                artifact(item)
        return receipt

    def json_command(name, argv):
        command(name, argv)
        value = json.loads((output / "commands" / name / "stdout").read_text())
        require(isinstance(value, dict), "binary command omitted object: " + name)
        return value

    runner = [lean, "--run", str(output / "Ral/BinaryRun.lean")]
    modules, dispatch, schemas, lengths = [], [], {}, []
    for operator in OPERATORS:
        for width in WIDTHS:
            name = f"{operator}_{width}"
            emitted = json_command("binary_emit_" + name, runner + ["--emit", operator, str(width)])
            require(emitted.get("status") == "compiled" and emitted.get("renderer_checked") is True,
                    "binary renderer rejected " + name)
            program, schema = corpus / (name + ".rs"), corpus / (name + ".json")
            program.write_text(emitted["program"])
            save(schema, emitted["schema"])
            schemas[name] = emitted["schema"]
            lengths.append(len(emitted["program"]))
            artifact(program)
            artifact(schema)
            report["programs"].append({"operator": operator, "width": width,
                                       "source_bytes": program.stat().st_size})
            modules.append((name, name + ".rs"))
            dispatch.append(f'        "{name}" => rt::run_cli_args({name}::entry, '
                            f'include_str!("{name}.json"), &args[1..]),')
    modules = stage_native_modules(corpus, modules, command, require, artifact,
                                   "binary_native", recursion_limit=max(lengths) + 256)
    main = ('#![recursion_limit = "' + str(max(lengths) + 256) + '"]\nuse ral_native_runtime as rt;\n' +
            "\n".join(modules) + '\nfn main() {\n'
            '    let args: Vec<String> = std::env::args().skip(1).collect();\n'
            '    if args.len() != 4 { std::process::exit(2); }\n'
            '    match args[0].as_str() {\n' + "\n".join(dispatch) +
            '\n        _ => std::process::exit(2),\n    }\n}\n')
    (corpus / "main.rs").write_text(main)
    for name in ("main.rs", "rt.rs", "Cargo.toml", "Cargo.lock", "runtime/Cargo.toml"):
        artifact(corpus / name)
    build = command("binary_native_build", ["cargo", "build", "--locked", "--offline", "--jobs", "4",
                    "--manifest-path", str(corpus / "Cargo.toml"), "--target-dir", str(target)], timeout=600)
    require(build["returncode"] == 0 and binary.is_file(), "binary native executable missing")
    artifact(binary)
    for operator in OPERATORS:
        for width in WIDTHS:
            client = f"{operator}_{width}"
            schema = schemas[client]
            for label, lhs, rhs in _inputs(width):
                case = f"{client}_{label}"
                pair = ["pair", _word(lhs), _word(rhs)]
                world = {"memory": [[schema["store"][0], pair]], "event": "Unit", "events": ["unit"]}
                path = directory / "worlds" / (case + ".json")
                path.parent.mkdir(exist_ok=True)
                save(path, world)
                artifact(path)
                bits = lambda values: "".join("1" if bit else "0" for bit in values)
                cost = json_command("binary_cost_" + case,
                                    runner + ["--cost", operator, str(width), bits(lhs), bits(rhs)])
                steps, cells = cost["steps"], cost["cells"]
                for mode, supplied_steps, supplied_cells in (("exact", steps, cells),
                        ("spare", steps + 17, cells + 19),
                        ("short_steps", steps - 1, cells), ("short_cells", steps, cells - 1)):
                    name = case + "_" + mode
                    budgets = [str(supplied_steps), str(supplied_cells)]
                    native = json_command("binary_native_" + name, [str(binary), client, str(path)] + budgets)
                    model = json_command("binary_model_" + name,
                                         runner + [operator, str(width), str(path)] + budgets)
                    require({key: native.get(key) for key in OBSERVABLES} == model,
                            "binary native/reference mismatch: " + name)
                    observation = native["observation"]
                    require(observation["memory"] == [pair] and observation["events"] == ["unit"],
                            "binary operator changed world: " + name)
                    if mode in ("exact", "spare"):
                        require(observation == {"kind": "success", "type": schema["result"],
                                "value": _expected(operator, width, lhs, rhs),
                                "memory": [pair], "events": ["unit"]},
                                "binary independent arithmetic/width result mismatch: " + name)
                        require((native["steps_left"], native["cells_left"]) ==
                                (supplied_steps - steps, supplied_cells - cells),
                                "binary exact cost mismatch: " + name)
                    else:
                        require(observation["kind"] == "resource" and
                                observation["resource"] == ("steps" if mode == "short_steps" else "cells"),
                                "binary resource boundary mismatch: " + name)
                    report["cases"].append({"name": name, "steps": supplied_steps, "cells": supplied_cells,
                                            "exact_cost": cost, "native": native, "reference": model})
    save(directory / "results.json", report)
