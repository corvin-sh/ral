"""Source-linked finite scalar clients, independent Python integer/UTF8 oracle.

P0 laws do not discharge ScalarLowering or prove Rust/SMT/source adapters.
No subprocess executes at import time. The parent owns compilation and execution.
"""
from __future__ import annotations

from pathlib import Path
import re

from bootstrap_support.evidence import digest, save, command_timeout
from proofs.native_build import stage_native_modules
from proofs.value_checks import BUDGET_MODES, _pair, _natural, _nat, _sequence
from proofs.storage_checks import _compact, _load_json, _equal

I64_MIN, I64_MAX = -(1 << 63), (1 << 63) - 1
I128_MIN, I128_MAX = -(1 << 127), (1 << 127) - 1
BIG_MAX = (1 << 130) - 1
APPLICABILITY = {
    "signed": ["src/semantics.rs", "proofs/ScalarLowering.lean:67-98"],
    "preconditions": ["src/verify/tests.rs:965-990"],
    "nominal": ["src/verify/tests.rs:993-1002"],
    "mandatory_results": ["src/verify/tests.rs:441-479", "src/verify/tests.rs:1005-1023"],
    "decimal": ["src/verify/tests.rs:1026-1103", "src/codegen.rs:456-510"],
    "bigint": ["src/verify/tests.rs:1106-1131", "runtime/src/bigint.rs"],
    "record": ["src/verify/tests.rs:1134-1197"],
    "text_bytes": ["src/verify/tests.rs:1200-1221"],
}
PREMISES = [
    "faithful source reification and declaration identities",
    "source checker proves widening globally and narrowing on each evaluated path",
    "all-path nested mandatory Result analysis remains a source-checker obligation",
    "Rust i64/i128/limb and UTF8 ABI adapters; external Z3 obligations",
    "pinned Lean/C reference compiler and generated Rust/native toolchain refinement",
    "ScalarLowering source/target correspondence remains separately preserved until production compiler migration",
]


def _boolean(value):
    return ["left" if value else "right", "unit"]


def _signed(value):
    if isinstance(value, dict):
        return _pair(_boolean(value["negative"]), _natural(value["magnitude"]))
    return _pair(_boolean(value < 0), _natural(abs(value)))


def _identity(value):
    return _sequence([_natural(byte) for byte in value.encode("utf-8")])


def _result(value=None, error=None):
    return {"error": error} if error is not None else {"value": value}


def _valid(value, minimum=I64_MIN, maximum=I64_MAX):
    return isinstance(value, int) and not isinstance(value, bool) and minimum <= value <= maximum


def _bounded(value, minimum=I64_MIN, maximum=I64_MAX):
    return _result(value) if minimum <= value <= maximum else _result(error=2)


def _exact(a, b):
    if b == 0:
        return _result(error=3)
    # Exactness removes floor/truncation ambiguity for negative inputs.
    if a % b:
        return _result(error=4)
    return _result(a // b)


def oracle(client, data):
    """Host integers, divmod and strict UTF8; independent of P0 bit recurrences."""
    if client.startswith("text") or client == "bytes8":
        maximum = 4096 if client == "text4096" else 8
        if len(data) > maximum or any(type(b) is not int or not 0 <= b <= 255 for b in data):
            return False
        if client == "bytes8":
            return True
        try:
            bytes(data).decode("utf-8", errors="strict")
            return True
        except UnicodeDecodeError:
            return False
    if client == "big-invalid" or client == "round-invalid":
        return _result(error=5)
    if client.startswith("nominal-"):
        source, target, maximum = (("Small", "Wide", 10) if client == "nominal-wide"
                                   else ("Wide", "Small", 5))
        if data[0] != source:
            return _result(error=5)
        if not _valid(data[1], 0, 5 if client == "nominal-wide" else 10):
            return _result(error=1)
        if not _valid(data[1], 0, maximum):
            return _result(error=2)
        return _result([target, data[1]])
    if client == "preserve":
        return data
    if client == "inspect":
        return data[1] if data[0] == "ok" else 0
    if client == "inspect-optional":
        return 0 if data is None else oracle("inspect", data)
    if client in ("balanced", "reverse"):
        if any(not _valid(n, 0, 10) for n in data):
            return _result(error=1)
        if sum(data) != 10:
            return _result(error=8)
        return _result(data if client == "balanced" else list(reversed(data)))
    if client == "reduce":
        if not _valid(data, 0, 10):
            return _result(error=1)
        return _result(data) if data <= 5 else _result(error=6)
    if client == "intermediate":
        product = oracle("i64-mul", data[:2])
        if "error" in product:
            return product
        return oracle("i64-sub", [product["value"], data[2]])
    if client.startswith("i64-"):
        args = data if isinstance(data, list) else [data]
        if any(not _valid(n) for n in args):
            return _result(error=1)
        if client == "i64-neg":
            value = -data
        elif client == "i64-sub":
            value = data[0] - data[1]
        else:
            value = data[0] * data[1]
        return _bounded(value)
    if client.startswith("big130-"):
        args = data if isinstance(data, list) else [data]
        if any(not _valid(n, -BIG_MAX, BIG_MAX) for n in args):
            return _result(error=1)
        value = (-data if client == "big130-neg" else
                 data[0] - data[1] if client == "big130-sub" else
                 data * (2 if client == "big130-double" else I64_MIN))
        return _bounded(value, -BIG_MAX, BIG_MAX)
    args = data if isinstance(data, list) else [data]
    if any(not _valid(n) for n in args):
        return _result(error=1)
    if client == "rescale-up":
        return _bounded(data * 10, -100000, 100000)
    if client == "rescale-down":
        quotient = _exact(data, 10)
        return quotient if "error" in quotient else _bounded(quotient["value"], -10000, 10000)
    if client.startswith("round"):
        divisor = 10 ** 18 if client == "round-min" else 10
        value = (abs(data) + divisor // 2) // divisor
        if data < 0:
            value = -value
        bounds = ((I64_MIN, I64_MAX) if client == "round-min" else
                  (-999, 999) if client == "round-small" else (-10000, 10000))
        return _bounded(value, *bounds)
    a, b = data
    if client in ("decimal-div", "decimal-div-scale") and b == 0:
        return _result(error=3)
    if client == "decimal-mul":
        numerator, denominator, bounds = a * b, 100, (-10000, 10000)
    elif client == "decimal-overflow":
        numerator, denominator, bounds = a * b * 10 ** 18, 1, (0, I64_MAX)
    elif client == "decimal-div-scale":
        numerator, denominator, bounds = a * 10 ** 36, b, (I64_MIN, I64_MAX)
    elif client == "decimal-div":
        numerator, denominator, bounds = a * 100, b, (-10000, 10000)
    else:
        raise ValueError("unknown scalar client: " + client)
    if not I128_MIN <= numerator <= I128_MAX:
        return _result(error=2)
    quotient = _exact(numerator, denominator)
    return quotient if "error" in quotient else _bounded(quotient["value"], *bounds)


def _outcome(value):
    tag, payload = value
    return ["left", _signed(payload)] if tag == "ok" else ["right", _boolean(payload)]


def _input(client, data):
    if client.startswith("text") or client == "bytes8":
        return _sequence([_nat(n) for n in data])
    if client.startswith("nominal-"):
        return _pair(_identity(data[0]), _signed(data[1]))
    if client in ("preserve", "inspect"):
        return _outcome(data)
    if client == "inspect-optional":
        return ["left", "unit"] if data is None else ["right", _outcome(data)]
    if client == "intermediate":
        return _pair(_pair(_signed(data[0]), _signed(data[1])), _signed(data[2]))
    if isinstance(data, list):
        return _pair(_signed(data[0]), _signed(data[1]))
    return _signed(data)


def _expected(client, value):
    if client.startswith("text") or client == "bytes8":
        return _boolean(value)
    if client == "preserve":
        return _outcome(value)
    if client in ("inspect", "inspect-optional"):
        return _signed(value)
    if "error" in value:
        return ["left", _nat(value["error"])]
    if client.startswith("nominal-"):
        payload = _pair(_identity(value["value"][0]), _signed(value["value"][1]))
    elif client in ("balanced", "reverse"):
        payload = _pair(*map(_signed, value["value"]))
    else:
        payload = _signed(value["value"])
    return ["right", payload]


def fixtures():
    rows = []

    def add(client, name, data):
        result = oracle(client, data)
        rows.append({"name": name, "client": client, "data": data, "oracle": result,
                     "value": _input(client, data), "expected": _expected(client, result)})

    for i, n in enumerate((I64_MIN - 1, I64_MIN, I64_MIN + 1, -1, 0, 1, I64_MAX, I64_MAX + 1)):
        add("i64-neg", f"neg-boundary-{i}", n)
    add("i64-neg", "negative-zero-ingress", {"negative": True, "magnitude": 0})
    for i, args in enumerate(((I64_MIN, 1), (I64_MIN, I64_MIN), (0, I64_MIN), (I64_MAX, -1),
                              (I64_MAX, I64_MAX), (-1, 1), (0, 0))):
        add("i64-sub", f"subtract-boundary-{i}", list(args))
    for i, args in enumerate(((I64_MIN, -1), (I64_MIN, 1), (I64_MIN, 0), (I64_MAX, 2),
                              (3037000499, 3037000499), (3037000500, 3037000500), (-7, -9))):
        add("i64-mul", f"multiply-boundary-{i}", list(args))
    add("intermediate", "overflow-not-cancelled", [I64_MAX, 2, I64_MAX])
    add("intermediate", "left-overflow-before-invalid-right", [I64_MAX, 2, I64_MAX + 1])
    add("intermediate", "right-invalid-after-left-success", [2, 3, I64_MAX + 1])
    add("intermediate", "eager-success", [7, 9, 60])
    for i, n in enumerate((-BIG_MAX, -(1 << 64), -1, 0, 1, 1 << 64, BIG_MAX, BIG_MAX + 1)):
        add("big130-neg", f"big-neg-{i}", n)
    add("big130-sub", "big-cross-limb-borrow", [1 << 64, 1])
    add("big130-sub", "big-sub-overflow", [BIG_MAX, -1])
    for i, n in enumerate((BIG_MAX // 2, BIG_MAX // 2 + 1, -BIG_MAX // 2, 0)):
        add("big130-double", f"big-double-{i}", n)
    add("big130-minfactor", "signed-min-factor", 1)
    add("big130-minfactor", "signed-min-factor-negative", -1)
    add("big-invalid", "invalid-declared-width", 0)
    for i, n in enumerate((-100000, -1230, -1231, 0, 1230, 1231, 100000)):
        add("rescale-down", f"exact-scale-{i}", n)
    for i, n in enumerate((-10000, 0, 10000, 10001, I64_MAX)):
        add("rescale-up", f"scale-up-{i}", n)
    for i, n in enumerate((-100005, -9995, -1255, -1250, -1245, -5, -4, 0, 4, 5, 1245, 1250, 1255, 9995, 100005)):
        add("round", f"half-away-{i}", n)
    add("round-small", "round-target-overflow", 9995)
    add("round-small", "round-target-last-fit", 9994)
    add("round-min", "round-i64-min-i128-intermediate", I64_MIN)
    add("round-invalid", "round-cannot-increase-scale", 100)
    for i, args in enumerate(((400, 200), (-400, 200), (400, -200), (1, 1), (100, 0), (100, 300))):
        add("decimal-div", f"decimal-div-{i}", list(args))
    for i, args in enumerate(((100, 1), (1, 1), (-100, 123), (10000, 10000))):
        add("decimal-mul", f"decimal-mul-{i}", list(args))
    add("decimal-overflow", "decimal-i128-intermediate-overflow", [I64_MAX, I64_MAX])
    add("decimal-div-scale", "decimal-zero-before-scaling-overflow", [I64_MAX, 0])
    add("decimal-div-scale", "decimal-scaled-numerator-overflow", [I64_MAX, 1])
    for client in ("nominal-wide", "nominal-narrow"):
        source = "Small" if client == "nominal-wide" else "Wide"
        for i, data in enumerate(([source, 5], [source, 6], [source + "\0", 5], [source.lower(), 5])):
            add(client, f"{client}-{i}", data)
    for i, n in enumerate((-1, 0, 5, 6, 10, 11)):
        add("reduce", f"nonvacuous-precondition-{i}", n)
    for i, pair in enumerate(([0, 10], [5, 5], [10, 0], [4, 4], [-1, 11], [I64_MAX, 1])):
        add("balanced", f"record-invariant-{i}", pair)
    add("reverse", "record-reverse-conserved", [3, 7])
    for i, outcome in enumerate((["ok", 7], ["err", True], ["err", False])):
        for client in ("preserve", "inspect", "inspect-optional"):
            add(client, f"{client}-result-{i}", outcome)
    add("inspect-optional", "nested-none", None)
    utf8 = [[], list(b"12345678"), list(b"123456789"), list("é🙂".encode()), [0], [255],
            [0xC0, 0x80], [0xED, 0xA0, 0x80], [0xF4, 0x90, 0x80, 0x80],
            [0xF4, 0x8F, 0xBF, 0xBF], [0xE0, 0xA0, 0x80], [0xE2, 0x82], [256]]
    for i, data in enumerate(utf8):
        add("text8", f"utf8-{i}", data)
        add("bytes8", f"bytes-{i}", data)
    add("text4096", "text-production-boundary", [65] * 4096)
    add("text4096", "text-production-overflow", [65] * 4097)
    return rows


def check_scalar(root, output, lean, environment, manifest, execute, require):
    """Parent-compatible evidence runner; four budgets for every native fixture."""
    root, output = Path(root), Path(output)
    directory = output / "scalar_clients"
    corpus, target = directory / "native", directory / "target"
    corpus.mkdir(parents=True, exist_ok=True)
    rows = fixtures()
    report = {"completed": False, "fixture_count": len(rows), "budget_modes": list(BUDGET_MODES),
              "applicability": APPLICABILITY, "remaining_premises": PREMISES,
              "sources": {}, "artifacts": {}, "receipts": {}, "programs": [],
              "passed_case_count": 0,
              "cases": [{"name": row["name"] + "-" + mode, "fixture": row["name"],
                         "client": row["client"], "mode": mode, "status": "pending"}
                        for row in rows for mode in BUDGET_MODES]}
    manifest["scalar_clients"] = report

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
        require(receipt["returncode"] == 0, "scalar command failed: " + name)
        return receipt

    def json_command(name, argv):
        command(name, argv)
        value = _load_json((output / "commands" / name / "stdout").read_text())
        require(isinstance(value, dict), "scalar command omitted object: " + name)
        return value

    def perform():
        for relative in ("proofs/scalar_checks.py", "proofs/value_checks.py", "proofs/storage_checks.py",
                         "proofs/reference_build.py", "proofs/lean-toolchain",
                         "bootstrap_support/evidence.py", "proofs/ScalarLowering.lean",
                         "src/verify/tests.rs", "src/codegen.rs", "runtime/src/bigint.rs"):
            freeze(relative)
        freeze("proofs/native_build.py")
        (corpus / "rt.rs").write_bytes(freeze("proofs/native_runtime.rs"))
        (corpus / "runtime").mkdir(exist_ok=True)
        for name in ("Cargo.toml", "Cargo.lock", "runtime/Cargo.toml"):
            (corpus / name).write_bytes(freeze("proofs/native/" + name))
        pending, seen = ["Ral.ScalarRun"], set()
        while pending:
            module = pending.pop()
            if module in seen:
                continue
            seen.add(module)
            data = freeze("proofs/" + module.replace(".", "/") + ".lean")
            compiled_source = output / (module.replace(".", "/") + ".lean")
            require(compiled_source.is_file() and compiled_source.read_bytes() == data,
                    "scalar compiled source mismatch: " + module)
            for imports in re.findall(r"^import\s+([^\n]+)", data.decode(), re.MULTILINE):
                pending.extend(name for name in imports.split() if name.startswith("Ral."))
        from proofs.reference_build import compile_reference
        report["reference_build"] = compile_reference(
            root, output, lean, "Ral.ScalarRun", command, require, artifact)
        runner = report["reference_build"]["argv"]
        schemas, modules, dispatch, lengths = {}, [], [], []
        for client in sorted({row["client"] for row in rows}):
            name = client.replace("-", "_")
            emitted = json_command("scalar_emit_" + name, runner + ["--emit", client])
            require(emitted.get("status") == "compiled" and emitted.get("renderer_checked") is True,
                    "scalar renderer rejected " + client)
            schemas[client] = emitted["schema"]
            (corpus / (name + ".rs")).write_text(emitted["program"])
            save(corpus / (name + ".json"), emitted["schema"])
            artifact(corpus / (name + ".rs"))
            artifact(corpus / (name + ".json"))
            lengths.append(len(emitted["program"]))
            report["programs"].append({"client": client, "source_bytes": len(emitted["program"])})
            modules.append((name, name + ".rs"))
            dispatch.append(f'"{client}" => rt::run_cli_args({name}::entry, include_str!("{name}.json"), &args[1..]),')
        modules = stage_native_modules(
            corpus, modules, command, require, artifact, "scalar",
            recursion_limit=max(lengths) + 256)
        (corpus / "main.rs").write_text('#![recursion_limit = "' + str(max(lengths) + 256) + '"]\nuse ral_native_runtime as rt;\n'
            + '\n'.join(modules) + '\nfn main() { let args: Vec<String> = std::env::args().skip(1).collect();'
            + 'if args.len() != 4 { std::process::exit(2); } match args[0].as_str() {\n'
            + '\n'.join(dispatch) + '\n_ => std::process::exit(2), }}\n')
        for name in ("main.rs", "rt.rs", "Cargo.toml", "Cargo.lock", "runtime/Cargo.toml"):
            artifact(corpus / name)
        command("scalar_native_build", ["cargo", "build", "--jobs", "4", "--locked", "--offline", "--manifest-path",
                str(corpus / "Cargo.toml"), "--target-dir", str(target)], timeout=600)
        binary = target / "debug/ral-native"
        require(binary.is_file(), "scalar native executable missing")
        artifact(binary)
        for index, row in enumerate(rows):
            client, name, value = row["client"], row["name"], row["value"]
            schema = schemas[client]
            path = directory / "worlds" / (name + ".json")
            path.parent.mkdir(exist_ok=True)
            events = ["unit"] * (1 + index % 3)
            path.write_text(_compact({"memory": [[schema["store"][0], value]], "event": "Unit", "events": events}))
            artifact(path)
            cost = json_command("scalar_cost_" + name, runner + ["--cost", client, str(path)])
            steps, cells = cost["steps"], cost["cells"]
            require(type(steps) is int and type(cells) is int and steps > 0 and cells > 0,
                    "scalar invalid positive costs: " + name)
            budgets = (("exact", steps, cells), ("spare", steps + 17, cells + 19),
                       ("short_steps", steps - 1, cells), ("short_cells", steps, cells - 1))
            budget_path = directory / "worlds" / (name + "-budgets.json")
            save(budget_path, [[s, c] for _, s, c in budgets])
            artifact(budget_path)
            reference_name = "scalar_models_" + name
            reference = json_command(reference_name, runner + ["--batch", client, str(path), str(budget_path)])
            models = reference.get("observations")
            require(isinstance(models, list) and len(models) == 4, "scalar missing resource observations: " + name)
            for mode_index, (mode, supplied_steps, supplied_cells) in enumerate(budgets):
                case = report["cases"][index * len(BUDGET_MODES) + mode_index]
                case.update(status="running", steps=supplied_steps, cells=supplied_cells, exact_cost=cost)
                report["active_case"] = case["name"]
                checkpoint()
                native_name = "scalar_native_" + case["name"]
                native = json_command(native_name, [str(binary), client, str(path), str(supplied_steps), str(supplied_cells)])
                case.update(native_stdout=str((output / "commands" / native_name / "stdout").relative_to(output)),
                            reference_stdout=str((output / "commands" / reference_name / "stdout").relative_to(output)),
                            reference_index=mode_index)
                require(_equal(native, models[mode_index]), "scalar native/reference mismatch: " + case["name"])
                observation = native["observation"]
                require(_equal(observation["memory"], [value]) and observation["events"] == events,
                        "scalar pure world changed: " + case["name"])
                require(native.get("status") == "executed", "scalar execution status: " + case["name"])
                if mode in ("exact", "spare"):
                    expected = {"kind": "success", "type": schema["result"], "value": row["expected"],
                                "memory": [value], "events": events}
                    require(_equal(observation, expected), "scalar independent oracle mismatch: " + case["name"])
                    require((native["steps_left"], native["cells_left"]) ==
                            (supplied_steps - steps, supplied_cells - cells), "scalar credit mismatch: " + case["name"])
                else:
                    require(observation["kind"] == "resource" and observation["resource"] ==
                            ("steps" if mode == "short_steps" else "cells"), "scalar budget boundary: " + case["name"])
                case["status"] = "passed"
                report["passed_case_count"] += 1
                report.pop("active_case", None)
                checkpoint()
        report["completed"] = True
        report.pop("active_command", None)

    (directory / "fixtures.json").write_text(_compact(rows))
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
