"""Finite structural numeric clients; no universal soundness or host refinement claim."""
from __future__ import annotations

import json
from pathlib import Path
import re

from bootstrap_support.evidence import digest, save, command_timeout
from proofs.native_build import stage_native_modules
from proofs.value_checks import BUDGET_MODES, _pair, _word, _sequence, _natural


WIDTHS = (0, 1, 4, 64)


def _bits(width, value):
    # Width zero is the empty word, not Python's formatting of zero as "0".
    return [bool((value >> position) & 1) for position in reversed(range(width))]


def _boolean(value):
    return ["left" if value else "right", "unit"]


def _fixed(bits):
    result = "unit"
    for bit in reversed(bits):
        result = _pair(_boolean(bit), result)
    return result


def _integer(bits):
    return int("".join("1" if bit else "0" for bit in bits) or "0", 2)


def _subtract_expected(width, left, right):
    if len(left) != width or len(right) != width:
        return ["left", "unit"]
    difference = _integer(left) - _integer(right)
    return ["right", _pair(_boolean(difference < 0),
                            _word(_bits(width, difference % (1 << width))))]


def _multiply_expected(width, left, right):
    if len(left) != width or len(right) != width:
        return ["left", "unit"]
    return ["right", _word(_bits(2 * width, _integer(left) * _integer(right)))]


def _fixed_expected(operation, width, left, right):
    if operation == "compare":
        return (["left", "unit"] if left < right else
                ["right", ["left" if left == right else "right", "unit"]])
    if operation == "equal":
        return _boolean(left == right)
    if operation == "lessEqual":
        return _boolean(left <= right)
    if operation == "checkedSubtract":
        return (["right", _fixed(_bits(width, left - right))] if left >= right
                else ["left", "unit"])
    if operation == "borrowSubtract":
        return _pair(_boolean(left < right),
                     _fixed(_bits(width, (left - right) % (1 << width))))
    total = left + right
    if operation == "carryAdd":
        return _fixed(_bits(width + 1, total))
    return (["right", _fixed(_bits(width, total))] if total < 1 << width
            else ["left", "unit"])


def _zip_expected(left, right):
    if len(left) != len(right):
        return ["left", "unit"]
    return ["right", _sequence([_pair(_boolean(a), _boolean(b)) for a, b in zip(left, right)])]


def _signed_compare_expected(width, left, right):
    if len(left) != width or len(right) != width:
        return ["left", "unit"]
    lhs = _integer(left) - ((1 << width) if left[0] else 0)
    rhs = _integer(right) - ((1 << width) if right[0] else 0)
    return ["right", _fixed_expected("compare", width, lhs, rhs)]


def fixtures():
    """Distinct client/input fixtures, each exercised under all budget modes.

    Mathematical expectations use unbounded Python integers, not the providers'
    carry/borrow folds. Production constants occur only in structural Bool inputs.
    """
    rows, seen = [], {}

    def add(label, client, value, expected, **facts):
        key = (client, json.dumps(value, separators=(",", ":")))
        if key in seen:
            row = seen[key]
            if row["expected"] != expected:
                raise ValueError("conflicting numeric fixture oracle: " + client)
            row["coverage"].append(label)
            return
        row = {"name": client + "-" + label, "client": client, "value": value,
               "expected": expected, "coverage": [label], **facts}
        seen[key] = row
        rows.append(row)

    natural_values = [0, 1, 2, 3, 7, 8, 8 * 1024 * 1024, 86400000]
    for bits in (63, 64, 127, 128):
        natural_values.extend(((1 << bits) - 1, 1 << bits))
    for value in natural_values:
        add(str(value), "natural-successor", _natural(value), _natural(value + 1),
            integer=value)
        for left, right in ((value, value), (value, value + 1), (value + 1, value),
                            (0, value), (value, 0)):
            add(f"{left}-le-{right}", "natural-lessEqual",
                _pair(_natural(left), _natural(right)), _boolean(left <= right),
                left=left, right=right)
            for operation, expected in (("equal", _boolean(left == right)),
                                        ("add", _natural(left + right)),
                                        ("subtract", _natural(max(left - right, 0)))):
                add(f"{left}-{right}", "natural-" + operation,
                    _pair(_natural(left), _natural(right)), expected,
                    left=left, right=right)
    for count in (0, 1, 7, 8, 63, 64, 127, 128):
        add(str(count), "natural-length", _sequence(["unit"] * count),
            _natural(count), count=count)

    for width in WIDTHS:
        maximum, middle = (1 << width) - 1, (1 << width) // 2
        if width == 0:
            pairs = [("zero", 0, 0)]
        elif width == 1:
            pairs = [("zero", 0, 0), ("one-zero", 1, 0),
                     ("zero-one", 0, 1), ("maximum-self", 1, 1)]
        else:
            pairs = [("zero", 0, 0), ("one-zero", 1, 0), ("zero-one", 0, 1),
                     ("maximum-zero", maximum, 0), ("zero-maximum", 0, maximum),
                     ("maximum-one", maximum, 1), ("one-maximum", 1, maximum),
                     ("maximum-self", maximum, maximum),
                     ("signed-boundary-forward", middle - 1, middle),
                     ("signed-boundary-reverse", middle, middle - 1),
                     ("long-carry", middle - 1, 1), ("long-borrow", middle, 1),
                     ("equal-middle", middle, middle),
                     ("low-bit-forward", 2, 3), ("low-bit-reverse", 3, 2)]
        if width == 64:
            pairs += [("production-zero-le-i64-max", 0, (1 << 63) - 1)]
            for label, bound in (("byte-bound-8MiB", 8 * 1024 * 1024),
                                 ("work-duration-86400000", 86400000)):
                pairs += [("production-" + label + "-" + relation, bound + delta, bound)
                          for relation, delta in (("below", -1), ("at", 0), ("above", 1))]
        for label, left, right in pairs:
            lhs, rhs = _bits(width, left), _bits(width, right)
            add(label, f"subtract-{width}", _pair(_word(lhs), _word(rhs)),
                _subtract_expected(width, lhs, rhs), width=width, left=left, right=right)
            add(label, f"multiply-{width}", _pair(_word(lhs), _word(rhs)),
                _multiply_expected(width, lhs, rhs), width=width, left=left, right=right)
            add(f"width-{width}-" + label, "zip", _pair(_word(lhs), _word(rhs)),
                _zip_expected(lhs, rhs))
            if width:
                add(label, f"signed-compare-{width}", _pair(_word(lhs), _word(rhs)),
                    _signed_compare_expected(width, lhs, rhs))
            for operation in ("compare", "equal", "lessEqual", "checkedAdd", "carryAdd",
                              "checkedSubtract", "borrowSubtract"):
                add(label, f"fixed-{operation}-{width}", _pair(_fixed(lhs), _fixed(rhs)),
                    _fixed_expected(operation, width, left, right),
                    width=width, left=left, right=right)

        zero = [False] * width
        malformed_pairs = [("long-left", zero + [False], zero),
                           ("long-right", zero, zero + [False]),
                           ("long-both", zero + [False], zero + [False])]
        if width:
            malformed_pairs += [("empty-left", [], zero), ("empty-right", zero, []),
                                ("empty-both", [], [])]
        if width > 1:
            malformed_pairs += [("short-left", zero[:-1], zero),
                                ("short-right", zero, zero[:-1]),
                                ("short-both", zero[:-1], zero[:-1])]
        for label, lhs, rhs in malformed_pairs:
            add(label, f"subtract-{width}", _pair(_word(lhs), _word(rhs)),
                _subtract_expected(width, lhs, rhs), width=width,
                left_bits=lhs, right_bits=rhs)
            add(label, f"multiply-{width}", _pair(_word(lhs), _word(rhs)),
                _multiply_expected(width, lhs, rhs), width=width,
                left_bits=lhs, right_bits=rhs)
            add(f"width-{width}-" + label, "zip", _pair(_word(lhs), _word(rhs)),
                _zip_expected(lhs, rhs))
            if width:
                add(label, f"signed-compare-{width}", _pair(_word(lhs), _word(rhs)),
                    _signed_compare_expected(width, lhs, rhs))

        values = [0] if width == 0 else ([0, 1] if width == 1 else
                                         [0, 1, maximum, middle - 1, middle, 2, 3])
        for value in values:
            bits = _bits(width, value)
            fixed, word = _fixed(bits), _word(bits)
            for operation, argument, expected in (
                    ("toWord", fixed, word), ("fromWord", word, ["right", fixed]),
                    ("roundtrip", fixed, ["right", fixed]),
                    ("wordRoundtrip", word, ["right", word])):
                add("value-" + str(value), f"fixed-{operation}-{width}", argument,
                    expected, width=width, integer=value)
        malformed_words = [("long-zero", zero + [False])]
        if width:
            malformed_words += [("empty", []), ("long-ones", [True] * (width + 1))]
        if width > 1:
            malformed_words += [("short", zero[:-1])]
        for label, bits in malformed_words:
            for operation in ("fromWord", "wordRoundtrip"):
                add(label, f"fixed-{operation}-{width}", _word(bits), ["left", "unit"],
                    width=width, bits=bits)
    return rows


def check_numeric(root, output, lean, environment, manifest, execute, require):
    """Use the existing evidence executor/environment and frozen Lean source tree.

    Stop on the first missing prerequisite or failed command: never retry a
    physical crash. The complete plan and partially observed case survive failure.
    """
    root, output = Path(root).resolve(), Path(output).resolve()
    directory = output / "numeric"
    corpus = directory / "corpus"
    corpus.mkdir(parents=True)
    target = corpus / "target"
    rows = fixtures()
    report = {
        "sources": {}, "artifacts": {}, "receipts": {}, "programs": [],
        "fixture_count": len(rows), "planned_case_count": len(rows) * len(BUDGET_MODES),
        "completed": False, "passed_case_count": 0,
        "scope": "finite imported generic zip, binary subtraction, exact double-width multiplication, "
                 "signed comparison, structural fixed-word conversions/comparison/carry-add/checked-add, "
                 "unbounded binary successor/comparison; "
                 "production-size inputs, not production migration; "
                 "no universal soundness or host refinement claim",
        "cost_units": "exact CEK steps and cumulative logical cells, not physical allocations",
        "native_refinement": "conditional Rust/BigUint/Arc/JSON/toolchain boundary",
        "cases": [{"name": row["name"] + "_" + mode, "client": row["client"],
                   "fixture": row["name"], "mode": mode, "status": "pending"}
                  for row in rows for mode in BUDGET_MODES],
    }
    manifest["numeric_clients"] = report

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
        require(receipt["returncode"] == 0, "numeric command failed: " + name)
        return receipt

    def json_command(name, argv):
        command(name, argv)
        value = json.loads((output / "commands" / name / "stdout").read_text())
        require(isinstance(value, dict), "numeric command omitted object: " + name)
        return value

    def perform():
        for relative in ("proofs/numeric_checks.py", "proofs/value_checks.py", "proofs/native_build.py",
                         "bootstrap_support/evidence.py"):
            freeze(relative)
        (corpus / "rt.rs").write_bytes(freeze("proofs/native_runtime.rs"))
        for name in ("Cargo.toml", "Cargo.lock"):
            (corpus / name).write_bytes(freeze("proofs/native/" + name))
        (corpus / "runtime").mkdir()
        (corpus / "runtime/Cargo.toml").write_bytes(freeze("proofs/native/runtime/Cargo.toml"))
        pending, seen = ["Ral.NumericRun"], set()
        while pending:
            module = pending.pop()
            if module in seen:
                continue
            seen.add(module)
            data = freeze("proofs/" + module.replace(".", "/") + ".lean")
            source = output / (module.replace(".", "/") + ".lean")
            checkpoint()
            require(source.is_file() and source.read_bytes() == data,
                    "numeric compiled source mismatch: " + module)
            for imports in re.findall(r"^import\s+([^\n]+)", data.decode(), re.MULTILINE):
                pending.extend(name for name in imports.split() if name.startswith("Ral."))

        runner = [lean, "--run", str(output / "Ral/NumericRun.lean")]
        schemas, modules, dispatch, lengths = {}, [], [], []
        for client in sorted({row["client"] for row in rows}):
            name = client.replace("-", "_")
            emitted = json_command("numeric_emit_" + name, runner + ["--emit", client])
            require(emitted.get("status") == "compiled" and emitted.get("renderer_checked") is True,
                    "numeric renderer rejected " + client)
            schemas[client] = emitted["schema"]
            (corpus / (name + ".rs")).write_text(emitted["program"])
            save(corpus / (name + ".json"), emitted["schema"])
            artifact(corpus / (name + ".rs"))
            artifact(corpus / (name + ".json"))
            lengths.append(len(emitted["program"]))
            report["programs"].append({"client": client,
                "source_bytes": (corpus / (name + ".rs")).stat().st_size})
            modules.append((name, name + ".rs"))
            dispatch.append(f'        "{client}" => rt::run_cli_args({name}::entry, '
                            f'include_str!("{name}.json"), &args[1..]),')
        modules = stage_native_modules(corpus, modules, command, require, artifact,
                                       "numeric_native", recursion_limit=max(lengths) + 256)
        (corpus / "main.rs").write_text('#![recursion_limit = "' + str(max(lengths) + 256) +
            '"]\nuse ral_native_runtime as rt;\n' + '\n'.join(modules) +
            '\nfn main() {\n    let args: Vec<String> = std::env::args().skip(1).collect();\n' +
            '    if args.len() != 4 { std::process::exit(2); }\n    match args[0].as_str() {\n' +
            '\n'.join(dispatch) + '\n        _ => std::process::exit(2),\n    }\n}\n')
        for name in ("main.rs", "rt.rs", "Cargo.toml", "Cargo.lock", "runtime/Cargo.toml"):
            artifact(corpus / name)
        command("numeric_native_build", ["cargo", "build", "--locked", "--offline", "--jobs", "4", "--manifest-path",
                str(corpus / "Cargo.toml"), "--target-dir", str(target)], timeout=600)
        binary = target / "debug/ral-native"
        require(binary.is_file(), "numeric native executable missing")
        artifact(binary)
        for index, row in enumerate(rows):
            client, name, value = row["client"], row["name"], row["value"]
            schema = schemas[client]
            path = directory / "worlds" / (name + ".json")
            path.parent.mkdir(exist_ok=True)
            events = ["unit"] * (1 + index % 3)
            save(path, {"memory": [[schema["store"][0], value]], "event": "Unit", "events": events})
            artifact(path)
            report["active_fixture"] = name
            cost = json_command("numeric_cost_" + name, runner + ["--cost", client, str(path)])
            steps, cells = cost["steps"], cost["cells"]
            require(type(steps) is int and type(cells) is int and steps > 0 and cells > 0,
                    "numeric invalid positive costs: " + name)
            budgets = (("exact", steps, cells), ("spare", steps + 17, cells + 19),
                       ("short_steps", steps - 1, cells), ("short_cells", steps, cells - 1))
            budget_path = directory / "worlds" / (name + "-budgets.json")
            save(budget_path, [[step_budget, cell_budget] for _, step_budget, cell_budget in budgets])
            artifact(budget_path)
            reference_name = "numeric_models_" + name
            reference = json_command(reference_name,
                runner + ["--batch", client, str(path), str(budget_path)])
            models = reference.get("observations")
            require(isinstance(models, list) and len(models) == len(budgets),
                    "numeric reference batch omitted budget observations: " + name)
            for mode_index, (mode, supplied_steps, supplied_cells) in enumerate(budgets):
                case = report["cases"][index * len(BUDGET_MODES) + mode_index]
                case.update(status="running", steps=supplied_steps, cells=supplied_cells,
                            exact_cost=cost)
                report["active_case"] = case["name"]
                checkpoint()
                arguments = [client, str(path), str(supplied_steps), str(supplied_cells)]
                native = json_command("numeric_native_" + case["name"], [str(binary)] + arguments)
                case["native_stdout"] = str((output / "commands" /
                    ("numeric_native_" + case["name"]) / "stdout").relative_to(output))
                checkpoint()
                model = models[mode_index]
                case["reference_stdout"] = str((output / "commands" /
                    reference_name / "stdout").relative_to(output))
                case["reference_index"] = mode_index
                checkpoint()
                require(native == model, "numeric native/reference mismatch: " + case["name"])
                observation = native["observation"]
                require(observation["memory"] == [value] and observation["events"] == events,
                        "pure numeric client changed world: " + case["name"])
                require(native.get("status") == "executed", "numeric execution status: " + case["name"])
                if mode in ("exact", "spare"):
                    require(observation == {"kind": "success", "type": schema["result"],
                            "value": row["expected"], "memory": [value], "events": events},
                            "numeric independent result mismatch: " + case["name"])
                    require((native["steps_left"], native["cells_left"]) ==
                            (supplied_steps - steps, supplied_cells - cells),
                            "numeric exact credit mismatch: " + case["name"])
                else:
                    require(observation["kind"] == "resource" and observation["resource"] ==
                            ("steps" if mode == "short_steps" else "cells"),
                            "numeric budget boundary: " + case["name"])
                case["status"] = "passed"
                report["passed_case_count"] += 1
                report.pop("active_case", None)
                checkpoint()
        report["completed"] = True
        report.pop("active_command", None)
        report.pop("active_fixture", None)

    save(directory / "fixtures.json", rows)
    artifact(directory / "fixtures.json")
    checkpoint()
    try:
        perform()
    except Exception as error:
        report["failure"] = {"type": type(error).__name__, "message": str(error)}
        for case in report["cases"]:
            if case["status"] == "running":
                case["status"] = "failed"
        checkpoint()
        raise
    checkpoint()
