"""Execute constructed and manual modules; generic construction proofs are checked separately."""
from __future__ import annotations

from collections import Counter
import json
from pathlib import Path
import re

from bootstrap_support.evidence import command_timeout, digest, save
from proofs.native_build import stage_native_modules
from proofs.value_checks import _natural

CLIENTS = (
    "sort-first-ascending", "sort-second-descending", "sort-first-manual",
    "pipeline-plus-two", "pipeline-buffer",
)
OBSERVABLES = ("status", "observation", "steps_left", "cells_left")


def _sequence(values):
    result = ["roll", ["left", "unit"]]
    for value in reversed(values):
        result = ["roll", ["right", ["pair", value, result]]]
    return result


def _rows(value):
    rows = []
    while value != ["roll", ["left", "unit"]]:
        if not (isinstance(value, list) and len(value) == 2 and value[0] == "roll"
                and isinstance(value[1], list) and len(value[1]) == 2 and value[1][0] == "right"):
            raise ValueError("malformed returned sequence")
        cons = value[1][1]
        if not (isinstance(cons, list) and len(cons) == 3 and cons[0] == "pair"):
            raise ValueError("malformed returned sequence cell")
        row = cons[1]
        if not (isinstance(row, list) and len(row) == 3 and row[0] == "pair"
                and all(isinstance(field, list) and len(field) == 2 and field[0] == "nat"
                        and type(field[1]) is int and field[1] >= 0 for field in row[1:])):
            raise ValueError("malformed returned record")
        rows.append((row[1][1], row[2][1]))
        value = cons[2]
    return rows


def _fixtures(client):
    if client.startswith("sort-"):
        return [
            ("empty", []),
            ("singleton", [(0, 7)]),
            ("different-keys", [(1, 9), (2, 3), (0, 5)]),
            ("equal-keys-and-duplicates", [(2, 7), (1, 9), (2, 3), (2, 7)]),
            ("reverse-order", [(4, 0), (3, 1), (2, 2), (1, 3), (0, 4)]),
        ]
    return [("zero", 0), ("one", 1), ("several", 4), ("larger", 17)]


def _input(client, value):
    if client.startswith("sort-"):
        return _sequence([["pair", ["nat", first], ["nat", second]] for first, second in value])
    return _natural(value) if client == "pipeline-buffer" else ["nat", value]


def _check_value(client, original, observed):
    if client.startswith("sort-"):
        rows = _rows(observed)
        if Counter(rows) != Counter(original):
            return False
        field = 1 if client == "sort-second-descending" else 0
        keys = [row[field] for row in rows]
        # The contract does not promise tie stability: do not add that requirement here.
        return keys == sorted(keys, reverse=client == "sort-second-descending")
    if client == "pipeline-plus-two":
        return observed == ["nat", original + 2]
    return observed == ["right", ["pair", _natural(original + 1), _sequence([["nat", 7]])]]


def check_constructive_runtime(root, output, lean, environment, manifest, execute, require):
    root, output = Path(root).resolve(), Path(output).resolve()
    directory = output / "constructive"
    corpus = directory / "corpus"
    corpus.mkdir(parents=True)
    target = corpus / "target"
    binary = target / "debug/ral-native"
    report = {
        "completed": False, "sources": {}, "artifacts": {}, "receipts": {},
        "programs": [], "cases": [],
        "scope": "actual generated/manual module execution; finite native/reference/oracle agreement, not universal native refinement",
        "cost_units": "exact logical CEK steps/cells, not native time or allocations",
    }
    manifest["constructive_runtime"] = report

    def artifact(path):
        report["artifacts"][str(path.relative_to(output))] = digest(path.read_bytes())

    def freeze(relative):
        data = (root / relative).read_bytes()
        report["sources"][relative] = digest(data)
        frozen = directory / "frozen" / relative
        frozen.parent.mkdir(parents=True, exist_ok=True)
        frozen.write_bytes(data)
        artifact(frozen)
        return data

    def command(name, argv, timeout=None):
        receipt = execute(name, argv, timeout=command_timeout(manifest, timeout))
        report["receipts"][name] = receipt
        for filename in ("command.json", "stdout", "stderr"):
            artifact(output / "commands" / name / filename)
        ok = receipt["status"] == "exited" and receipt["returncode"] == 0
        require(ok, "constructive command failed: " + name)
        if not ok:
            raise RuntimeError("constructive command failed: " + name)
        return receipt

    def json_command(name, argv):
        command(name, argv)
        value = json.loads((output / "commands" / name / "stdout").read_text())
        if not isinstance(value, dict):
            raise ValueError("constructive command did not return an object: " + name)
        return value

    try:
        for relative in ("proofs/constructive_checks.py", "proofs/value_checks.py",
                         "proofs/native_build.py", "bootstrap_support/evidence.py"):
            freeze(relative)
        (corpus / "rt.rs").write_bytes(freeze("proofs/native_runtime.rs"))
        for name in ("Cargo.toml", "Cargo.lock"):
            (corpus / name).write_bytes(freeze("proofs/native/" + name))
        (corpus / "runtime").mkdir()
        (corpus / "runtime/Cargo.toml").write_bytes(freeze("proofs/native/runtime/Cargo.toml"))
        pending, seen = ["Ral.ConstructiveRun"], set()
        while pending:
            module = pending.pop()
            if module in seen:
                continue
            seen.add(module)
            relative = "proofs/" + module.replace(".", "/") + ".lean"
            data = freeze(relative)
            compiled_source = output / (module.replace(".", "/") + ".lean")
            if compiled_source.read_bytes() != data:
                raise RuntimeError("constructive compiled-source mismatch: " + module)
            for imports in re.findall(r"^import\s+([^\n]+)", data.decode(), re.MULTILINE):
                pending.extend(name for name in imports.split() if name.startswith("Ral."))

        runner = [lean, "--run", str(output / "Ral/ConstructiveRun.lean")]
        modules, dispatch, schemas, lengths = [], [], {}, []
        for index, client in enumerate(CLIENTS):
            emitted = json_command("constructive_emit_" + client, runner + ["--emit", client])
            require(emitted.get("status") == "compiled" and emitted.get("renderer_checked") is True,
                    "constructive renderer rejected: " + client)
            program, schema = corpus / f"program-{index}.rs", corpus / f"schema-{index}.json"
            program.write_text(emitted["program"])
            save(schema, emitted["schema"])
            schemas[client] = emitted["schema"]
            lengths.append(len(emitted["program"]))
            artifact(program)
            artifact(schema)
            alias = f"program_{index}"
            modules.append((alias, program.name))
            dispatch.append(f'        "{client}" => rt::run_cli_args({alias}::entry, include_str!("{schema.name}"), &args[1..]),')
            report["programs"].append({"client": client, "source_bytes": program.stat().st_size})
        imports = stage_native_modules(corpus, modules, command, require, artifact,
                                       "constructive_native", recursion_limit=max(lengths) + 256)
        main = ('#![recursion_limit = "' + str(max(lengths) + 256) + '"]\nuse ral_native_runtime as rt;\n'
                + "\n".join(imports) + '\nfn main() {\n'
                '    let args: Vec<String> = std::env::args().skip(1).collect();\n'
                '    if args.len() != 4 { std::process::exit(2); }\n'
                '    match args[0].as_str() {\n' + "\n".join(dispatch)
                + '\n        _ => std::process::exit(2),\n    }\n}\n')
        (corpus / "main.rs").write_text(main)
        for name in ("main.rs", "rt.rs", "Cargo.toml", "Cargo.lock", "runtime/Cargo.toml"):
            artifact(corpus / name)
        command("constructive_native_build", ["cargo", "build", "--locked", "--offline", "--jobs", "4",
                "--manifest-path", str(corpus / "Cargo.toml"), "--target-dir", str(target)], timeout=600)
        artifact(binary)
        for client in CLIENTS:
            schema = schemas[client]
            for label, value in _fixtures(client):
                fixture = client + "_" + label
                raw = _input(client, value)
                world = {"memory": [[schema["store"][0], raw]], "event": "Unit", "events": ["unit"]}
                world_path = directory / "worlds" / (fixture + ".json")
                world_path.parent.mkdir(exist_ok=True)
                save(world_path, world)
                artifact(world_path)
                cost = json_command("constructive_cost_" + fixture, runner + ["--cost", client, str(world_path)])
                steps, cells = cost["steps"], cost["cells"]
                modes = [("exact", steps, cells), ("spare", steps + 17, cells + 19),
                         ("short_steps", steps - 1, cells), ("short_cells", steps, cells - 1)]
                models = json_command("constructive_reference_" + fixture,
                    runner + ["--batch", client, str(world_path), json.dumps([[s, c] for _, s, c in modes])])["observations"]
                if len(models) != len(modes):
                    raise RuntimeError("constructive reference omitted budget results: " + fixture)
                for (mode, supplied_steps, supplied_cells), model in zip(modes, models):
                    name = fixture + "_" + mode
                    native = json_command("constructive_native_" + name,
                        [str(binary), client, str(world_path), str(supplied_steps), str(supplied_cells)])
                    require({key: native.get(key) for key in OBSERVABLES} == model,
                            "constructive native/reference mismatch: " + name)
                    observation = native["observation"]
                    require(observation["memory"] == [raw] and observation["events"] == ["unit"],
                            "constructive pure module changed world: " + name)
                    if mode in ("exact", "spare"):
                        require(observation["kind"] == "success" and observation["type"] == schema["result"]
                                and _check_value(client, value, observation["value"]),
                                "constructive independent task oracle failed: " + name)
                        require((native["steps_left"], native["cells_left"]) ==
                                (supplied_steps - steps, supplied_cells - cells),
                                "constructive exact-cost mismatch: " + name)
                    else:
                        require(observation["kind"] == "resource" and observation["resource"] ==
                                ("steps" if mode == "short_steps" else "cells"),
                                "constructive resource boundary failed: " + name)
                    report["cases"].append({"name": name, "client": client, "exact_cost": cost,
                                            "budget": [supplied_steps, supplied_cells],
                                            "native": native, "reference": model})
        report["completed"] = True
    finally:
        save(directory / "results.json", report)
