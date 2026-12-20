"""Execute frozen all-P0 compiler output, retaining independent observations.

This is finite native evidence, not a proof of the Rust runtime or toolchain.
The source evaluator is invoked only as a separately receipted cost oracle.
"""
from __future__ import annotations

import json
from pathlib import Path
import re

from bootstrap_support.evidence import digest, save, command_timeout
from proofs.native_build import stage_native_modules
from proofs.surface_checks import cases, node, number, success, var


def native_cases():
    """Extra programs and runs; each program is compiled once for all its worlds."""
    nat = lambda n: ["nat", n]
    pair = lambda a, b: ["pair", a, b]
    roll = lambda a: ["roll", a]
    seq = lambda a, b: node("seq", [], [a, b])
    get = node("get", [0])
    emit = lambda a: node("emit", [], [a])
    world = lambda n: {"memory": [["Nat", nat(n)]], "event": "Nat", "events": [nat(41)]}
    resource = lambda kind, n, events: {"kind": "resource", "resource": kind,
                                      "memory": [nat(n)], "events": events}
    big_steps, big_cells, code = 2**130 + 17, 2**131 + 19, 2**192 + 77
    programs = []

    def program(name, source, runs):
        programs.append({"name": name, "source": source, "world": runs[0]["world"],
                         "exit": 0, "runs": runs})

    def run(name, input_, expected, steps=10000, cells=10000, remaining=None):
        return dict(name=name, world=input_, expected=expected, steps=steps,
                    cells=cells, remaining=remaining)

    dynamic = seq(node("put", [0], [node("successor", [], [get])]), seq(emit(get), get))
    program("dynamic-success", dynamic, [
        run("dynamic-" + label, world(n), success("Nat", nat(n + 1), [nat(n + 1)],
            [nat(41), nat(n + 1)]), big_steps, big_cells)
        for label, n in (("zero", 0), ("160-bit", 2**160 + 9), ("200-bit", 2**200 + 11))
    ])

    # Sharing an entry point must not cache its result, suppress its effects,
    # or charge an immutable literal only on its first invocation.
    repeated = seq(node("put", [0], [node("successor", [], [get])]),
                   seq(emit(get), number(7)))
    program("shared-static-effects", node("pair", [], [repeated, repeated]), [
        run("shared-effects-" + label, world(n),
            success(["Pair", "Nat", "Nat"], pair(nat(7), nat(7)), [nat(n + 2)],
                    [nat(41), nat(n + 1), nat(n + 2)]), big_steps, big_cells,
            (big_steps - 29, big_cells - 29))
        for label, n in (("zero", 0), ("200-bit", 2**200 + 11))
    ])
    repeated_literal = emit(number(7))
    program("shared-literal-charges", node("pair", [], [repeated_literal, repeated_literal]), [
        run("shared-literal-publications", world(0),
            success(["Pair", "Unit", "Unit"], pair("unit", "unit"), [nat(0)],
                    [nat(41), nat(7), nat(7)]), big_steps, big_cells,
            (big_steps - 9, big_cells - 11))
    ])

    addressed = node("get", [1])
    suffix = node("pair", [], [node("get", [2]), node("get", [3])])
    readback = node("pair", [], [node("get", [0]), node("pair", [], [addressed, suffix])])
    store_source = seq(node("put", [1], [node("successor", [], [addressed])]),
                       seq(emit(addressed), readback))
    program("nonzero-store-frame", store_source, [
        run("store-frame-" + label,
            {"memory": [["Unit", "unit"], ["Nat", nat(n)], ["Unit", "unit"], ["Nat", nat(23)]],
             "event": "Nat", "events": [nat(41)]},
            success(["Pair", "Unit", ["Pair", "Nat", ["Pair", "Unit", "Nat"]]],
                pair("unit", pair(nat(n + 1), pair("unit", nat(23)))),
                ["unit", nat(n + 1), "unit", nat(23)], [nat(41), nat(n + 1)]),
            big_steps, big_cells)
        for label, n in (("zero", 0), ("200-bit", 2**200 + 29))
    ])

    # A static function cannot see either caller binder. Its argument emits first,
    # and the caller's environment must be restored after the function returns.
    body = node("let", ["temporary"], [number(13), seq(emit(var("parameter")),
        node("pair", [], [var("parameter"), var("temporary")]))])
    call = node("call", ["Nat", "parameter"], [body, seq(emit(get), get)])
    static = node("let", ["parameter"], [number(999), node("let", ["saved"], [number(888),
        node("pair", [], [call, node("pair", [], [var("parameter"), var("saved")])])])])
    program("static-fresh-environment", static, [
        run("static-order-" + label, world(n), success(
            ["Pair", ["Pair", "Nat", "Nat"], ["Pair", "Nat", "Nat"]],
            pair(pair(nat(n), nat(13)), pair(nat(999), nat(888))),
            [nat(n)], [nat(41), nat(n), nat(n)]), big_steps, big_cells)
        for label, n in (("small", 7), ("200-bit", 2**200 + 31))
    ])

    # Six transitions, five cells: bind, emit, get, publish, bind-return, fail.
    # Refusal at publication consumes its attempted step but changes no world.
    n = 2**160 + 27
    initial, published = [nat(41)], [nat(41), nat(n)]
    failure = {"kind": "failure", "code": code, "memory": [nat(n)], "events": published}
    program("publication-failure", seq(emit(get), node("fail", ["Nat", code])), [
        run("failure-unbounded", world(n), failure, big_steps, big_cells,
            (big_steps - 6, big_cells - 5)),
        run("failure-exact", world(n), failure, 6, 5, (0, 0)),
        run("failure-step-one-short", world(n), resource("steps", n, published), 5, 5, (0, 0)),
        run("failure-cell-one-short", world(n), resource("cells", n, published), 6, 4, (1, 0)),
        run("publication-step-before", world(n), resource("steps", n, initial), 3, 5, (0, 3)),
        run("publication-step-after", world(n), resource("steps", n, published), 4, 5, (0, 1)),
        run("publication-cell-before", world(n), resource("cells", n, initial), 6, 3, (2, 1)),
        run("failure-zero-steps", world(n), resource("steps", n, initial), 0, 5, (0, 5)),
        run("failure-zero-cells", world(n), resource("cells", n, initial), 6, 0, (5, 0)),
    ])

    # Not List/Tree sugar: two recursive children plus a closed mu constant.
    # Folding a Constant as Rec would add events or destroy the unroll input.
    constant = ["Mu", ["Const", "Nat"]]
    desc = ["Sum", ["Const", constant],
            ["Pair", ["Const", constant], ["Pair", "Rec", "Rec"]]]
    ty = ["Mu", desc]
    leaf = lambda n: roll(["left", roll(nat(n))])
    branch = lambda n, a, b: roll(["right", pair(roll(nat(n)), pair(a, b))])
    label = lambda value: node("unroll", [], [value])
    report = lambda value: node("let", ["label"], [label(value),
        seq(emit(var("label")), var("label"))])
    fold = node("fold", ["Nat", "layer"], [get,
        node("match", ["leaf", "branch"], [var("layer"), report(var("leaf")),
            report(node("first", [], [var("branch")]))])])
    trees = [("two-branches", branch(33, leaf(11), leaf(22)), [11, 22, 33]),
             ("nested-branches", branch(8, branch(6, leaf(4), leaf(5)), leaf(7)), [4, 5, 6, 7, 8])]
    program("custom-positive-layout", fold, [
        run("custom-" + name, {"memory": [[ty, tree]], "event": "Nat", "events": [nat(91)]},
            success("Nat", nat(labels[-1]), [tree], [nat(91)] + [nat(x) for x in labels]))
        for name, tree, labels in trees
    ])
    return programs


def check_native(root, output, lean, environment, manifest, execute, require):
    root, output = Path(root).resolve(), Path(output).resolve()
    directory = output / "native"
    directory.mkdir()
    frozen = directory / "frozen"
    corpus = directory / "corpus"
    corpus.mkdir()
    report = {"compilations": [], "runs": [], "adapter_controls": [], "renderer_controls": [],
              "artifacts": {}, "environment": {key: environment[key] for key in
                  ("ELAN_TOOLCHAIN", "LEAN_PATH", "CARGO_NET_OFFLINE", "RUSTUP_TOOLCHAIN") if key in environment}}
    manifest["native"] = report

    def freeze(relative):
        data = (root / relative).read_bytes()
        manifest["sources"][relative] = digest(data)
        destination = frozen / relative
        destination.parent.mkdir(parents=True, exist_ok=True)
        destination.write_bytes(data)
        return data

    for relative in ("proofs/native_checks.py", "proofs/native_build.py", "proofs/surface_checks.py",
                     "bootstrap_support/evidence.py"):
        freeze(relative)
    runtime = freeze("proofs/native_runtime.rs")
    (corpus / "rt.rs").write_bytes(runtime)
    for name in ("Cargo.toml", "Cargo.lock"):
        (corpus / name).write_bytes(freeze("proofs/native/" + name))
    (corpus / "runtime").mkdir()
    (corpus / "runtime/Cargo.toml").write_bytes(freeze("proofs/native/runtime/Cargo.toml"))
    for name in ("NativeCode", "NativeGraph", "Native", "NativeRender", "NativeRun",
                 "SurfaceRun", "SurfaceCli", "SurfaceText", "SurfaceData"):
        relative = "proofs/Ral/" + name + ".lean"
        data = freeze(relative)
        # Parent freezes and builds the complete Lean import graph. Never silently
        # replace a compiled source with different live bytes.
        actual = output / "Ral" / (name + ".lean")
        require(actual.is_file() and actual.read_bytes() == data,
                "native frozen Lean source differs: " + name)

    def artifact(path):
        report["artifacts"][str(path.relative_to(output))] = digest(path.read_bytes())

    def module_command(name, argv, timeout=None):
        timeout = command_timeout(manifest, timeout)
        receipt = execute(name, argv, timeout=timeout)
        for path in sorted((output / "commands" / name).rglob("*")):
            if path.is_file():
                artifact(path)
        return receipt

    def json_command(name, argv, expected_exit):
        record = execute(name, argv)
        require(record["status"] == "exited" and record["returncode"] == expected_exit,
                "native command exit mismatch: " + name)
        text = (output / "commands" / name / "stdout").read_text()
        try:
            value = json.loads(text)
        except (ValueError, TypeError) as error:
            require(False, "native command did not return JSON: " + name)
            return {"receipt_error": str(error)}
        if not isinstance(value, dict):
            require(False, "native command did not return an object: " + name)
            return {"receipt_value": value}
        return value

    for name, argv in (("native_rustc_version", ["rustc", "-Vv"]),
                       ("native_cargo_version", ["cargo", "--version"])):
        record = execute(name, argv)
        require(record["status"] == "exited" and record["returncode"] == 0,
                "native tool identity unavailable: " + name)
        report[name] = (output / "commands" / name / "stdout").read_text()

    surface = cases()
    extras = native_cases()
    report["surface_case_counts"] = {"total": len(surface),
        "accepted": sum(row["exit"] == 0 for row in surface),
        "rejected": sum(row["exit"] != 0 for row in surface)}
    report["extra_programs"] = len(extras)
    report["extra_runs"] = sum(len(row["runs"]) for row in extras)
    default_world = {"memory": [["Nat", ["nat", 3]]], "event": "Nat", "events": []}
    compiled = {}
    modules, dispatch = [], []
    for index, row in enumerate(surface + extras):
        name = row["name"]
        case_dir = directory / name
        case_dir.mkdir()
        source, world, generated = case_dir / "source.json", case_dir / "world.json", case_dir / "generated"
        if isinstance(row["source"], str):
            source.write_text(row["source"])
        else:
            save(source, row["source"])
        save(world, row["world"] if row["world"] is not None else default_world)
        artifact(source)
        artifact(world)
        actual = json_command("native_compile_" + name,
            [lean, "--run", str(output / "Ral/NativeRun.lean"), str(source), str(world), str(generated)], row["exit"])
        record = {"name": name, "expected_exit": row["exit"], "actual": actual,
                  "source": str(source.relative_to(output)), "world": str(world.relative_to(output))}
        report["compilations"].append(record)
        if row["exit"] != 0:
            require(actual.get("status") == "rejected" and not generated.exists(),
                    "invalid source emitted native artifacts: " + name)
            continue
        ready = (actual.get("status") == "compiled" and actual.get("renderer_checked") is True
                 and all((generated / file).is_file() for file in ("program.rs", "schema.json", "main.rs")))
        require(ready, "native compiler omitted checked artifacts: " + name)
        if not ready:
            continue
        for file in ("program.rs", "schema.json", "main.rs"):
            artifact(generated / file)
        module = "case" + str(index)
        program = corpus / (module + ".rs")
        program.write_bytes((generated / "program.rs").read_bytes())
        artifact(program)
        modules.append((module, program.name))
        dispatch.append("Some(" + json.dumps(name) + ") => rt::run_cli_args(" + module + "::entry, include_str!(" +
                        json.dumps(str(generated / "schema.json")) + "), &args[1..]),")
        compiled[name] = (row, source, world, generated)

    # One real Cargo build, not one build per fixture. The generated driver main
    # remains frozen above; only this corpus dispatcher is authored by the helper.
    recursion_limit = max((len(item[3].joinpath("program.rs").read_text()) + 256
                           for item in compiled.values()), default=256)
    modules = stage_native_modules(corpus, modules, module_command, require, artifact,
                                   "native_corpus", recursion_limit=recursion_limit)
    main = ('#![recursion_limit = "' + str(recursion_limit) + '"]\nuse ral_native_runtime as rt;\n' + "\n".join(modules) +
        '\nfn main() {\n let args: Vec<String> = std::env::args().skip(1).collect();\n' +
        ' match args.first().map(String::as_str) {\n' +
        "\n".join(dispatch) +
        '\n _ => { eprintln!("unknown corpus case"); std::process::exit(2); }\n }\n}\n')
    (corpus / "main.rs").write_text(main)
    for file in ("main.rs", "rt.rs", "Cargo.toml", "Cargo.lock", "runtime/Cargo.toml"):
        artifact(corpus / file)
    target = corpus / "target"
    build = execute("native_corpus_build", ["cargo", "build", "--locked", "--offline", "--jobs", "4", "--manifest-path",
        str(corpus / "Cargo.toml"), "--target-dir", str(target)], timeout=300)
    binary = target / "debug/ral-native"
    built = build["status"] == "exited" and build["returncode"] == 0 and binary.is_file()
    require(built, "native corpus executable did not build")
    if built:
        artifact(binary)

    def compare(name, program_name, source, world, row):
        reference = json_command("native_reference_" + name,
            [lean, "--run", str(output / "Ral/SurfaceRun.lean"), str(source), str(world),
             str(row["steps"]), str(row["cells"])], 0)
        require(reference.get("status") == "executed" and reference.get("observation") == row["expected"],
                "native independent fixture disagrees with source: " + name)
        remaining = row.get("remaining")
        if remaining is not None:
            require((reference.get("steps_left"), reference.get("cells_left")) == tuple(remaining),
                    "native reference exact budget mismatch: " + name)
        actual = None
        if built:
            actual = json_command("native_run_" + name,
                [str(binary), program_name, str(world), str(row["steps"]), str(row["cells"])], 0)
            require(actual.get("status") == "executed" and actual.get("observation") == row["expected"],
                    "native independent semantics mismatch: " + name)
            require(all(key in reference and key in actual and reference[key] == actual[key]
                        for key in ("observation", "steps_left", "cells_left")),
                    "native/source exact execution mismatch: " + name)
            if remaining is not None:
                require((actual.get("steps_left"), actual.get("cells_left")) == tuple(remaining),
                        "native explicit exact budget mismatch: " + name)
        report["runs"].append({"name": name, "program": program_name,
            "world": str(world.relative_to(output)), "steps": row["steps"], "cells": row["cells"],
            "expected": row["expected"], "remaining": remaining, "reference": reference, "actual": actual})

    for name, (row, source, world, generated) in compiled.items():
        if "runs" not in row:
            compare(name, name, source, world, row)
        else:
            for run in row["runs"]:
                input_path = generated.parent / (run["name"] + "-world.json")
                save(input_path, run["world"])
                artifact(input_path)
                compare(run["name"], name, source, input_path, run)

    # Compile the actual emitted standalone wrapper, not the corpus dispatcher.
    if "nonzero-store-frame" in compiled:
        row, _, _, generated = compiled["nonzero-store-frame"]
        (generated / "rt.rs").write_bytes(runtime)
        for name in ("Cargo.toml", "Cargo.lock"):
            (generated / name).write_bytes((frozen / "proofs/native" / name).read_bytes())
        (generated / "runtime").mkdir()
        (generated / "runtime/Cargo.toml").write_bytes((corpus / "runtime/Cargo.toml").read_bytes())
        standalone_target = directory / "standalone-target"
        standalone_build = execute("native_standalone_build",
            ["cargo", "build", "--locked", "--offline", "--manifest-path", str(generated / "Cargo.toml"),
             "--target-dir", str(standalone_target)], timeout=300)
        standalone_binary = standalone_target / "debug/ral-native"
        standalone_built = (standalone_build["status"] == "exited" and
                            standalone_build["returncode"] == 0 and standalone_binary.is_file())
        require(standalone_built, "emitted standalone executable did not build")
        for name in ("rt.rs", "Cargo.toml", "Cargo.lock", "runtime/Cargo.toml"):
            artifact(generated / name)
        if standalone_built:
            artifact(standalone_binary)
            run = row["runs"][1]
            world = generated.parent / (run["name"] + "-world.json")
            actual = json_command("native_standalone_run",
                [str(standalone_binary), str(world), str(run["steps"]), str(run["cells"])], 0)
            reference = next(item["reference"] for item in report["runs"] if item["name"] == run["name"])
            require(actual.get("status") == "executed" and actual.get("observation") == run["expected"],
                    "emitted standalone execution changed observations")
            require(all(key in actual and actual[key] == reference[key]
                        for key in ("observation", "steps_left", "cells_left")),
                    "emitted standalone execution changed exact budgets")
            report["standalone"] = {"program": "nonzero-store-frame", "run": run["name"],
                "world": str(world.relative_to(output)), "actual": actual, "reference": reference}

    # The same compiled schema must reject ill-typed dynamic input, distinctly
    # from language Failure/Resource. No dependency on diagnostic prose.
    invalid_worlds = {
        "memory-schema-length": {**default_world, "memory": []},
        "memory-schema-type": {**default_world, "memory": [["Unit", "unit"]]},
        "memory-value-type": {**default_world, "memory": [["Nat", "unit"]]},
        "event-schema-type": {**default_world, "event": "Unit"},
        "event-value-type": {**default_world, "events": ["unit"]},
        "negative-natural": {**default_world, "memory": [["Nat", ["nat", -1]]]},
        "malformed-world": "[not json",
        "trailing-json": json.dumps(default_world) + " {}",
    }
    if built and "dynamic-success" in compiled:
        invalid_inputs = [(name, "dynamic-success", value) for name, value in invalid_worlds.items()]
        if "custom-positive-layout" in compiled:
            custom = compiled["custom-positive-layout"][0]["runs"][0]["world"]
            ty = custom["memory"][0][0]
            valid_leaf = ["roll", ["left", ["roll", ["nat", 22]]]]
            invalid_branch = ["roll", ["right", ["pair", ["roll", ["nat", 33]],
                                                       ["pair", ["nat", 11], valid_leaf]]]]
            invalid_inputs.extend([
                ("closed-mu-constant", "custom-positive-layout",
                 {**custom, "memory": [[ty, ["roll", ["left", ["nat", 11]]]]]}),
                ("recursive-child", "custom-positive-layout",
                 {**custom, "memory": [[ty, invalid_branch]]}),
                ("positive-description", "custom-positive-layout",
                 {**custom, "memory": [[["Mu", ["Pair", "Rec"]], custom["memory"][0][1]]]}),
            ])
        for name, program_name, value in invalid_inputs:
            path = directory / ("invalid-" + name + ".json")
            if isinstance(value, str):
                path.write_text(value)
            else:
                save(path, value)
            artifact(path)
            actual = json_command("native_adapter_" + name,
                [str(binary), program_name, str(path), "100", "100"], 1)
            require(actual.get("status") == "adapter_error" and "observation" not in actual,
                    "native invalid input entered language execution: " + name)
            report["adapter_controls"].append({"name": name, "program": program_name, "actual": actual})
        for name, steps, cells in (("negative-steps", "-1", "100"), ("fractional-cells", "100", "1.5")):
            world = compiled["dynamic-success"][2]
            actual = json_command("native_adapter_" + name,
                [str(binary), "dynamic-success", str(world), steps, cells], 1)
            require(actual.get("status") == "adapter_error" and "observation" not in actual,
                    "native invalid budget entered language execution: " + name)
            report["adapter_controls"].append({"name": name, "actual": actual})

    # Function bodies now contain one shallow literal-initializer block.
    function_declaration = r"\bfn\s+n_[0-9]+\s*\([^{}]*\)\s*\{(?:[^{}]|\{[^{}]*\})*\}\s*"
    literal_statement = r"\blet\s+n_[0-9]+\s*=\s*Value\s*::\s*[a-z]+\s*\([^()]*\)\s*;\s*"
    mutations = [
        ("method", "unbounded-successor", r"vm\s*\.\s*successor", "vm.first"),
        ("child-pointer", "unbounded-successor",
         r"(vm\s*\.\s*successor\s*\(\s*)n_[0-9]+", r"\g<1>n_0"),
        ("child-order", "lexical-outer",
         r"(\bn_[0-9]+)(\s*,\s*)(n_[0-9]+\b)", r"\g<3>\g<2>\g<1>"),
        ("shared-child", "lexical-outer",
         r"(\bn_[0-9]+)(\s*,\s*)(n_[0-9]+\b)", r"\g<1>\g<2>\g<1>"),
        ("root-pointer", "zero",
         r"(pub\s+fn\s+entry\s*\([^{}]*\)\s*\{\s*)n_[0-9]+", r"\g<1>n_0"),
        ("node-binding", "zero", r"(\bfn\s+)n_[0-9]+", r"\g<1>n_0"),
        ("self-cycle", "unbounded-successor",
         r"(\bfn\s+)(n_[0-9]+)(\s*\([^{}]*\)\s*\{\s*vm\s*\.\s*successor\s*\(\s*)n_[0-9]+",
         r"\g<1>\g<2>\g<3>\g<2>"),
        ("duplicate-node-binding", "unbounded-successor",
         r"(\bfn\s+)n_[0-9]+(\s*\([^{}]*\)\s*\{\s*vm\s*\.\s*successor\s*\(\s*)(n_[0-9]+)",
         r"\g<1>\g<3>\g<2>\g<3>"),
        ("missing-declaration", "zero", function_declaration + "$", ""),
        ("declaration-order", "unbounded-successor",
         "(" + function_declaration + ")(" + function_declaration + ")", r"\g<2>\g<1>"),
        ("unused-declaration", "zero", r"}\s*$",
         '}\nfn n_0(vm: &mut Vm) { vm.fail(nat("1")); }\n'),
        ("malformed-node-name", "zero", r"(\bfn\s+n_[0-9]+)", r"\g<1>suffix"),
        ("noncanonical-node-reference", "zero",
         r"(pub\s+fn\s+entry\s*\([^{}]*\)\s*\{\s*n_)([0-9]+)", r"\g<1>0\g<2>"),
        ("literal", "zero", r'(Value\s*::\s*nat\s*\(\s*)"0"', r'\g<1>"1"'),
        ("literal-binding", "zero", r"(\blet\s+)n_[0-9]+", r"\g<1>n_0"),
        ("literal-root", "zero", r"(;\s*)n_[0-9]+(\s*})", r"\g<1>n_0\g<2>"),
        ("literal-alias", "generic-list-fold",
         r"(Value\s*::\s*pair\s*\(\s*)(n_[0-9]+)(\s*,\s*)n_[0-9]+",
         r"\g<1>\g<2>\g<3>\g<2>"),
        ("literal-child-order", "generic-list-fold",
         r"(Value\s*::\s*pair\s*\(\s*)(n_[0-9]+)(\s*,\s*)(n_[0-9]+)",
         r"\g<1>\g<4>\g<3>\g<2>"),
        ("literal-self-cycle", "generic-list-fold",
         r"(\blet\s+)(n_[0-9]+)(\s*=\s*Value\s*::\s*(?:left|right|roll)\s*\(\s*)n_[0-9]+",
         r"\g<1>\g<2>\g<3>\g<2>"),
        ("literal-missing-statement", "generic-list-fold", literal_statement, ""),
        ("literal-statement-order", "generic-list-fold",
         "(" + literal_statement + ")(" + literal_statement + ")", r"\g<2>\g<1>"),
        ("literal-unused-value", "zero", r"(;\s*)n_[0-9]+(\s*})",
         r"\g<1>let n_2 = Value::unit(); n_2\g<2>"),
        ("index", "dynamic-success", r'(Index\s*::\s*decimal\s*\(\s*)"0"', r'\g<1>"1"'),
        ("failure-code", "publication-failure", r'(\bnat\s*\(\s*)"[0-9]+"', r'\g<1>"77"'),
        ("cache-type", "zero", r"(OnceLock\s*<\s*)Val\b", r"\g<1>Index"),
        ("cache-reference", "zero", r"\bV\s*\.\s*get_or_init", "I.get_or_init"),
        ("cache-no-function-pointer", "zero",
         r"get_or_init\s*::\s*<\s*fn\s*\(\s*\)\s*->\s*_\s*>", "get_or_init"),
        ("cache-inferred-initializer", "zero",
         r"get_or_init\s*::\s*<\s*fn\s*\(\s*\)\s*->\s*_\s*>", "get_or_init::<_>"),
        ("cache-function-argument", "zero",
         r"(get_or_init\s*::\s*<\s*fn\s*\()\s*(\))", r"\g<1>Val\g<2>"),
        ("cache-split-arrow", "zero",
         r"(get_or_init\s*::\s*<\s*fn\s*\(\s*\)\s*)->", r"\g<1>- >"),
        ("shape", "custom-positive-layout", r"Shape\s*::\s*Constant", "Shape::Recursive"),
        ("trailing-statement", "unbounded-successor", r"}\s*$", "vm.successor(n_1); }"),
    ]
    controls = directory / "renderer"
    controls.mkdir()
    for name, program_name, pattern, replacement in mutations:
        if program_name not in compiled:
            require(False, "renderer mutation source unavailable: " + name)
            continue
        _, source, world, generated = compiled[program_name]
        original = (generated / "program.rs").read_text()
        changed, count = re.subn(pattern, replacement, original, count=1)
        require(count == 1 and changed != original, "renderer mutation was not applied: " + name)
        path = controls / (name + ".rs")
        path.write_text(changed)
        artifact(path)
        record = execute("native_renderer_" + name,
            [lean, "--run", str(output / "Ral/NativeRun.lean"), "--check-rendered", str(source), str(world), str(path)])
        rejected = record["status"] == "exited" and record["returncode"] == 1
        require(rejected, "semantic renderer mutation accepted: " + name)
        report["renderer_controls"].append({"name": name, "program": program_name,
            "candidate": str(path.relative_to(output)), "expected_exit": 1, "actual_exit": record["returncode"],
            "mutation_applied": count == 1 and changed != original, "passed": rejected})
    if "zero" in compiled:
        _, source, world, generated = compiled["zero"]
        # A semantic parser must accept insignificant whitespace, unlike a
        # render-and-compare-text validator. This goes through the real CLI.
        path = controls / "whitespace-equivalent.rs"
        path.write_text("\n\t" + (generated / "program.rs").read_text() + "\n\t")
        artifact(path)
        record = execute("native_renderer_whitespace-equivalent",
            [lean, "--run", str(output / "Ral/NativeRun.lean"), "--check-rendered", str(source), str(world), str(path)])
        passed = record["status"] == "exited" and record["returncode"] == 0
        require(passed, "renderer validator rejected equivalent whitespace")
        report["renderer_controls"].append({"name": "whitespace-equivalent", "expected_exit": 0,
            "candidate": str(path.relative_to(output)), "actual_exit": record["returncode"], "passed": passed})

    report["coverage"] = {
        "surface_programs": [row["name"] for row in surface],
        "dynamic_world_programs": [row["name"] for row in extras if len(row["runs"]) > 1],
        "obligations": ["all existing accepted and rejected surface rows", "independent expected observations",
            "actual source-reference exact remaining steps and cells", "same native code with multiple dynamic worlds",
            "160/200-bit dynamic naturals, 130/131-bit budgets, 192-bit failure code",
            "static argument-before-body events, fresh function environment, restored caller environment",
            "user positive layout, nested closed mu constant, two recursive branches, left-right event order",
            "nonzero store address preserves heterogeneous prefix/suffix",
            "actual emitted standalone wrapper with changed dynamic world",
            "invalid nested closed-mu/recursive values, positive description and trailing JSON",
            "zero/exact/one-short steps and cells, before/after publication prefixes",
            "adapter errors distinct from P0 errors", "executable renderer mutation rejection"],
        "boundary": "finite executions; Rust/runtime/JSON/physical-resource assumptions are not proved here",
    }
    save(directory / "results.json", report)
