"""Finite imported crypto admission/publication evidence, NOT cryptographic proofs.

Actual public bytes are Nat cells: malformed magnitudes affect logical cost. No
artificial byte cap is applied before the certified operation's resource accounting.
The existing source-policy and native source_crypto_smoke suites remain required.
"""
from __future__ import annotations

from copy import deepcopy
from pathlib import Path
import re

from bootstrap_support.evidence import digest, save, command_timeout
from proofs.native_build import stage_native_modules
from proofs.domain_checks import _bool, _facts, _row
from proofs.snapshot_checks import _binding
from proofs.storage_checks import _compact, _equal, _load_json
from proofs.value_checks import BUDGET_MODES, _pair, _nat, _natural, _sequence


EXACT_FORMATS = {
    "signingSeed": 32, "publicKey": 32, "signature": 64, "digest": 32,
    "mac": 32, "aesKey": 32, "nonce": 12, "tag": 16, "passwordSalt": 16,
    "passwordDerived": 32, "passwordRecord": 48, "passwordIterations": 600000,
}
CLIENTS = tuple("format-" + kind for kind in ("random", *EXACT_FORMATS, "ciphertext")) + (
    "inputBound", "inputBounds", "sealedLength", "publish", "guarded", "request")
BINDING = [[1, 2], [3, 4], [5]]


def _bytes(values):
    return _sequence([_nat(value) for value in values])


def _bound_wire(field):
    return _pair(_natural(field[0]), _bytes(field[1]))


def _inputs_wire(inputs):
    return _pair(_natural(inputs[0]), _sequence([_bound_wire(field) for field in inputs[1]]))


def _reply_wire(reply):
    kind, value = reply
    if kind == "incomplete":
        return ["left", "unit"]
    if kind == "error":
        return ["right", ["left", _nat(value)]]
    if kind == "bytes":
        payload = ["left", _bytes(value)]
    elif kind == "bool":
        payload = ["right", ["left", _bool(value)]]
    elif kind == "secret":
        payload = ["right", ["right", _natural(value)]]
    else:
        raise ValueError("unknown reply kind: " + kind)
    return ["right", ["right", payload]]


def _facts_wire(facts):
    def row_wire(row):
        return _row(owner=row.get("owner", (1, 2)), exists=row.get("exists", True),
                    policy=row.get("policy", True))
    return _facts(session=facts.get("session", True), row=row_wire(facts),
                  ancestry=facts.get("ancestry", (True, True)),
                  sources=[row_wire(row) for row in facts.get("sources", ({}, {}))])


def _gate_wire(row, reply=None):
    publish = _pair(_natural(row["bound"]), _reply_wire(row["reply"]) if reply is None else reply)
    return _pair(_facts_wire(row["facts"]),
                 _pair(_pair(_binding(*row["binding"]), _binding(*row["current"])), publish))


def _input_wire(row, encoded_reply=None):
    client = row["client"]
    if client.startswith("format-") or client == "sealedLength":
        return _natural(row["number"])
    if client == "inputBound":
        return _bound_wire(row["field"])
    if client == "inputBounds":
        return _inputs_wire(row["inputs"])
    if client == "publish":
        return _pair(_natural(row["bound"]),
                     _reply_wire(row["reply"]) if encoded_reply is None else encoded_reply)
    if client == "guarded":
        return _gate_wire(row, encoded_reply)
    if client == "request":
        return _pair(_inputs_wire(row["inputs"]), _gate_wire(row, encoded_reply))
    raise ValueError("unknown crypto client: " + client)


def oracle(row):
    """Independent ordinary integer/list semantics, never Lean observations/costs."""
    def fits(field):
        bound, values = field
        return len(values) <= bound and all(0 <= byte <= 255 for byte in values)

    def inputs_fit(inputs):
        count, fields = inputs
        return count == len(fields) and all(fits(field) for field in fields)

    def allowed(facts):
        def row_allowed(item):
            return (item.get("exists", True) and item.get("policy", True)
                    and list(item.get("owner", (1, 2))) == [1, 2])
        return (facts.get("session", True) and row_allowed(facts)
                and all(facts.get("ancestry", (True, True)))
                and all(row_allowed(item) for item in facts.get("sources", ({}, {}))))

    def failure(code):
        return ["left", _nat(code)]

    client = row["client"]
    if client.startswith("format-"):
        kind, number = client[7:], row["number"]
        valid = (1 <= number <= 4096 if kind == "random" else
                 number >= 28 if kind == "ciphertext" else number == EXACT_FORMATS[kind])
        return _bool(valid)
    if client == "inputBound":
        return _bool(fits(row["field"]))
    if client == "inputBounds":
        return _bool(inputs_fit(row["inputs"]))
    if client == "sealedLength":
        return _natural(row["number"] + 28)
    if client == "request" and not inputs_fit(row["inputs"]):
        return failure(9)
    if client in ("guarded", "request"):
        if not allowed(row["facts"]):
            return failure(7)
        if row["binding"] != row["current"]:
            return failure(8)
    kind, value = row["reply"]
    if kind == "incomplete":
        return failure(5)
    if kind == "error":
        return failure(value)
    if kind == "bytes" and row["bound"] != 0 and fits([row["bound"], value]):
        return ["right", ["left", _bytes(value)]]
    if kind == "bool" and row["bound"] == 0:
        return ["right", ["right", _bool(value)]]
    return failure(6)


def fixtures():
    """Full preallocated corpus; each fixture requires all four budget executions."""
    rows = []

    def add(client, name, **data):
        rows.append(dict(client=client, name=name, **deepcopy(data)))

    for number in (0, 1, 4096, 4097):
        add("format-random", "format_random_" + str(number), number=number)
    for kind, size in EXACT_FORMATS.items():
        for number in (size - 1, size, size + 1):
            add("format-" + kind, "format_" + kind + "_" + str(number), number=number)
    for number in (27, 28):
        add("format-ciphertext", "format_ciphertext_" + str(number), number=number)

    fields = [
        ("zero_empty", [0, []]), ("positive_empty", [1, []]),
        ("zero_nonempty", [0, [0]]), ("exact", [3, [0, 127, 255]]),
        ("oversize", [2, [0, 127, 255]]), ("invalid_byte", [1, [256]]),
        ("malformed_magnitude", [1, [4096]]), ("production_exact", [4096, [0] * 4096]),
        ("production_oversize", [4096, [0] * 4097]), ("large_bound", [600000, [255]]),
    ]
    for name, field in fields:
        add("inputBound", "input_" + name, field=field)
    inputs = [
        ("empty", [0, []]), ("exact", [2, [[1, [255]], [0, []]]]),
        ("missing", [2, [[1, [255]]]]), ("extra", [1, [[1, [255]], [0, []]]]),
        ("zero_extra", [0, [[0, []]]]), ("oversize", [1, [[1, [0, 1]]]]),
        ("invalid_byte", [1, [[1, [256]]]]), ("empty_field", [1, [[1, []]]]),
    ]
    for name, value in inputs:
        add("inputBounds", "inputs_" + name, inputs=value)
    for number in (0, 1, 4068, 4069, 4096):
        add("sealedLength", "sealed_" + str(number), number=number)

    publications = [
        ("empty", 1, ["bytes", []]), ("exact", 3, ["bytes", [0, 127, 255]]),
        ("oversize", 2, ["bytes", [0, 127, 255]]), ("zero_empty", 0, ["bytes", []]),
        ("zero_bytes", 0, ["bytes", [0]]), ("invalid_byte", 1, ["bytes", [256]]),
        ("production_exact", 4096, ["bytes", [0] * 4096]),
        ("production_oversize", 4096, ["bytes", [0] * 4097]),
        ("true", 0, ["bool", True]), ("false", 0, ["bool", False]),
        ("true_nonzero", 1, ["bool", True]), ("false_nonzero", 4096, ["bool", False]),
    ]
    for name, bound, reply in publications:
        add("publish", "publish_" + name, bound=bound, reply=reply)
    for bound in (0, 1, 4096, 600000):
        add("publish", "publish_raw_secret_" + str(bound), bound=bound, reply=["secret", 42])
    for code in (*range(10), 255):
        add("publish", "publish_error_" + str(code), bound=0, reply=["error", code])
    for bound in (0, 1, 4096):
        add("publish", "publish_incomplete_" + str(bound), bound=bound, reply=["incomplete", None])
    # The CLI calls CryptoData.encodeOpen; these are result-encoder witnesses,
    # not a manufactured Backend or a claim that an actual open call succeeded.
    for code in range(10):
        add("publish", "encoded_open_error_" + str(code), bound=4096,
            reply=["error", code], encode_open=["error", code])
    for handle, bound in ((0, 0), (1, 1), (600000, 4096)):
        add("publish", "encoded_open_handle_" + str(handle), bound=bound,
            reply=["secret", handle], encode_open=["handle", handle])

    denials = [
        ("session", {"session": False}), ("missing_row", {"exists": False}),
        ("policy", {"policy": False}), ("owner_first", {"owner": [9, 2]}),
        ("owner_second", {"owner": [1, 9]}), ("ancestry", {"ancestry": [True, False]}),
        ("source_missing", {"sources": [{}, {"exists": False}]}),
        ("source_policy", {"sources": [{}, {"policy": False}]}),
        ("source_owner", {"sources": [{}, {"owner": [9, 2]}]}),
    ]
    mismatches = []
    for component in range(3):
        for change in ("first", "missing", "extra"):
            binding = deepcopy(BINDING)
            if change == "first":
                binding[component][0] += 1
            elif change == "missing":
                binding[component].pop()
            else:
                binding[component].append(0)
            mismatches.append((str(component) + "_" + change, binding))
        for position in range(1, len(BINDING[component])):
            binding = deepcopy(BINDING)
            binding[component][position] += 1
            mismatches.append((str(component) + "_position_" + str(position), binding))
    for client in ("guarded", "request"):
        base = dict(bound=0, reply=["bool", False], facts={}, binding=BINDING,
                    current=BINDING, inputs=[1, [[1, [255]]]])
        add(client, client + "_allowed_public_false", **base)
        for name, facts in denials:
            add(client, client + "_denied_" + name, **dict(base, facts=facts))
        for name, current in mismatches:
            add(client, client + "_binding_" + name, **dict(base, current=current))
        add(client, client + "_denial_before_stale", **dict(base, facts={"session": False}, current=[[], [], []]))
        add(client, client + "_stale_before_backend_error", **dict(base, current=[[], [], []], reply=["error", 3]))
        if client == "request":
            for name, value in inputs:
                add(client, "request_inputs_" + name, **dict(base, inputs=value))
            add(client, "request_invalid_before_denial", **dict(base, inputs=[1, [[1, [256]]]], facts={"session": False}))
            add(client, "request_invalid_before_stale", **dict(base, inputs=[2, []], current=[[], [], []]))
            add(client, "request_invalid_before_backend_error", **dict(base, inputs=[1, [[0, [0]]]], reply=["error", 3]))
    return rows


def check_crypto(root, output, lean, environment, manifest, execute, require):
    """Same callback contract as check_work/check_storage; caller owns environment.

    No commands run at import time. Failures retain receipts/checkpoints and never
    turn planned counts into passed counts. One reference batch, four native
    invocations per fixture; command timeout 180s and Cargo build timeout 600s.
    """
    root, output = Path(root).resolve(), Path(output).resolve()
    directory = output / "crypto"
    corpus = directory / "corpus"
    corpus.mkdir(parents=True)
    target = corpus / "target"
    rows = fixtures()
    report = {
        "sources": {}, "artifacts": {}, "receipts": {}, "programs": [],
        "fixture_count": len(rows), "planned_case_count": len(rows) * len(BUDGET_MODES),
        "passed_case_count": 0, "completed": False,
        "scope": "finite certified imported runtime crypto admission/publication; no crypto algorithms",
        "cost_units": "exact CEK steps and cumulative logical cells, not host memory/wall time",
        "nat_byte_cost": "Public byte cells are unbounded Nat; malformed magnitude affects cost. "
                         "No artificial cap before resource accounting; finite fixtures do not bound arbitrary Nat costs.",
        "required_existing_evidence": ["DomainRun/source-policy corpus including hash/MAC/sign/seal/password "
                                       "declassification and raw/decrypted-secret export refusals",
                                       "source_crypto_smoke.py and runtime crypto/secrets regressions"],
        "remaining_premises": [
            "Declared field count and each input/output bound are tied to the checked source declaration, "
            "not freely trusted request descriptors. Existing source provenance/declassification checks remain required.",
            "Fresh complete current authority facts and injective complete schema/declaration, authority, "
            "history/generation bindings; omitted source facts cannot be discovered by this pure checker.",
            "Actual backend call equality plus explicit BackendLaws and its Authentic relation are needed "
            "for authentication claims. Caller-supplied replies/Bool tags establish neither invocation nor authenticity.",
            "Open encoder cases call actual encodeOpen on supplied Except outcomes only; no fake cryptographic "
            "Backend is implemented, and no actual backend cryptography is executed by this helper.",
            "Injective actual byte decoding and adapter-owned Secret handles bound to invoked operations; "
            "no raw Secret handle may escape through public Bytes/Bool.",
            "Input validation precedes authorization; authorization precedes transaction entry and is repeated "
            "on retry; current schema/history/generation/request scope precede store lookup/backend work; "
            "final scope precedes publication. Pure result precedence alone does not establish host call ordering.",
            "OS entropy/RNG availability, ring algorithms and bounded per-key GCM usage, secret provisioning, "
            "physical zeroization and subtle timing remain external; no service-wide constant-time claim.",
            "Conditional Lean/compiler/native renderer/Rust/BigUint/Arc/JSON/toolchain boundary; finite "
            "agreement does not establish universal native refinement or physical resource bounds.",
        ],
        "cases": [{"name": row["name"] + "_" + mode, "fixture": row["name"],
                   "client": row["client"], "mode": mode, "status": "pending"}
                  for row in rows for mode in BUDGET_MODES],
    }
    manifest["crypto_clients"] = report

    def checkpoint():
        save(directory / "results.json", report)

    def artifact(path):
        report["artifacts"][str(path.relative_to(output))] = digest(path.read_bytes())

    def compact_save(path, value):
        path.write_text(_compact(value) + "\n", encoding="utf-8")
        artifact(path)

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
        try:
            receipt = execute(name, argv, timeout=timeout)
            report["receipts"][name] = receipt
        finally:
            for path in sorted((output / "commands" / name).rglob("*")):
                if path.is_file():
                    artifact(path)
            checkpoint()
        require(receipt["returncode"] == 0, "crypto command failed: " + name)
        return receipt

    def json_command(name, argv):
        command(name, argv)
        value = _load_json((output / "commands" / name / "stdout").read_text())
        require(isinstance(value, dict), "crypto command omitted object: " + name)
        return value

    def perform():
        for relative in ("proofs/crypto_checks.py", "proofs/domain_checks.py", "proofs/snapshot_checks.py",
                         "proofs/storage_checks.py", "proofs/value_checks.py", "bootstrap_support/evidence.py",
                         "tests/smoke/source_crypto_smoke.py", "src/crypto.rs", "runtime/src/crypto.rs",
                         "runtime/src/secrets.rs", "Cargo.toml", "Cargo.lock", "runtime/Cargo.toml",
                         "examples/source-crypto.ral",
                         "examples/rejected/crypto/secret-output.ral",
                         "examples/rejected/crypto/secret-record.ral",
                         "examples/rejected/crypto/decrypted-output.ral",
                         "examples/rejected/crypto/secret-format.ral",
                         "examples/rejected/crypto/secret-table.ral"):
            freeze(relative)
        freeze("proofs/native_build.py")
        (corpus / "rt.rs").write_bytes(freeze("proofs/native_runtime.rs"))
        (corpus / "runtime").mkdir(exist_ok=True)
        for name in ("Cargo.toml", "Cargo.lock", "runtime/Cargo.toml"):
            (corpus / name).write_bytes(freeze("proofs/native/" + name))
        pending, seen = ["Ral.CryptoRun"], set()
        while pending:
            module = pending.pop()
            if module in seen:
                continue
            seen.add(module)
            data = freeze("proofs/" + module.replace(".", "/") + ".lean")
            source = output / (module.replace(".", "/") + ".lean")
            checkpoint()
            require(source.is_file() and source.read_bytes() == data,
                    "crypto compiled source mismatch: " + module)
            for imports in re.findall(r"^import\s+([^\n]+)", data.decode(), re.MULTILINE):
                pending.extend(name for name in imports.split() if name.startswith("Ral."))
        runner = [lean, "--run", str(output / "Ral/CryptoRun.lean")]
        schemas, modules, dispatch = {}, [], []
        for index, client in enumerate(CLIENTS):
            emitted = json_command("crypto_emit_" + client, runner + ["--emit", client])
            require(emitted.get("status") == "compiled" and emitted.get("renderer_checked") is True,
                    "crypto renderer rejected " + client)
            schemas[client] = emitted["schema"]
            module = "client_" + str(index)
            (corpus / (module + ".rs")).write_text(emitted["program"])
            compact_save(corpus / (module + ".json"), emitted["schema"])
            artifact(corpus / (module + ".rs"))
            report["programs"].append({"client": client,
                "source_bytes": (corpus / (module + ".rs")).stat().st_size})
            modules.append((module, module + ".rs"))
            dispatch.append(f'        "{client}" => rt::run_cli_args({module}::entry, '
                            f'include_str!("{module}.json"), &args[1..]),')
        modules = stage_native_modules(corpus, modules, command, require, artifact, "crypto")
        (corpus / "main.rs").write_text('use ral_native_runtime as rt;\n' + '\n'.join(modules) +
            '\nfn main() {\n    let args: Vec<String> = std::env::args().skip(1).collect();\n' +
            '    if args.len() != 4 { std::process::exit(2); }\n    match args[0].as_str() {\n' +
            '\n'.join(dispatch) + '\n        _ => std::process::exit(2),\n    }\n}\n')
        for name in ("main.rs", "rt.rs", "Cargo.toml", "Cargo.lock", "runtime/Cargo.toml"):
            artifact(corpus / name)
        command("crypto_native_build", ["cargo", "build", "--jobs", "4", "--locked", "--offline", "--manifest-path",
                str(corpus / "Cargo.toml"), "--target-dir", str(target)], timeout=600)
        binary = target / "debug/ral-native"
        require(binary.is_file(), "crypto native executable missing")
        artifact(binary)
        for index, row in enumerate(rows):
            client, name = row["client"], row["name"]
            report["active_fixture"] = name
            encoded_reply = None
            if "encode_open" in row:
                kind, number = row["encode_open"]
                encoding_name = "crypto_encode_" + name
                encoded = json_command(encoding_name, runner + ["--encode-open-" + kind, str(number)])
                encoded_reply = encoded.get("reply")
                require(_equal(encoded_reply, _reply_wire(row["reply"])), "crypto open encoding mismatch: " + name)
                report.setdefault("open_encodings", []).append({"fixture": name,
                    "stdout": str((output / "commands" / encoding_name / "stdout").relative_to(output)),
                    "actual_backend_invocation": False})
            schema, value = schemas[client], _input_wire(row, encoded_reply)
            expected = oracle(row)
            path = directory / "worlds" / (name + ".json")
            path.parent.mkdir(exist_ok=True)
            events = ["unit"] * (1 + index % 3)
            compact_save(path, {"memory": [[schema["store"][0], value]], "event": "Unit", "events": events})
            cost = json_command("crypto_cost_" + name, runner + ["--cost", client, str(path)])
            steps, cells = cost["steps"], cost["cells"]
            require(type(steps) is int and type(cells) is int and steps > 0 and cells > 0,
                    "crypto invalid positive costs: " + name)
            budgets = (("exact", steps, cells), ("spare", steps + 17, cells + 19),
                       ("short_steps", steps - 1, cells), ("short_cells", steps, cells - 1))
            budget_path = directory / "worlds" / (name + "-budgets.json")
            compact_save(budget_path, [[s, c] for _, s, c in budgets])
            reference_name = "crypto_models_" + name
            reference = json_command(reference_name, runner + ["--batch", client, str(path), str(budget_path)])
            models = reference.get("observations")
            require(isinstance(models, list) and len(models) == len(budgets),
                    "crypto reference batch omitted budget observations: " + name)
            for mode_index, (mode, supplied_steps, supplied_cells) in enumerate(budgets):
                case = report["cases"][index * len(BUDGET_MODES) + mode_index]
                case.update(status="running", steps=supplied_steps, cells=supplied_cells,
                            exact_steps=steps, exact_cells=cells, world=str(path.relative_to(output)))
                report["active_case"] = case["name"]
                native_name = "crypto_native_" + case["name"]
                case["native_stdout"] = str((output / "commands" / native_name / "stdout").relative_to(output))
                case["reference_stdout"] = str((output / "commands" / reference_name / "stdout").relative_to(output))
                case["reference_index"] = mode_index
                checkpoint()
                native = json_command(native_name, [str(binary), client, str(path),
                                      str(supplied_steps), str(supplied_cells)])
                require(_equal(native, models[mode_index]), "crypto native/reference mismatch: " + case["name"])
                observation = native["observation"]
                case["observation_kind"] = observation.get("kind")
                require(_equal(observation["memory"], [value]) and observation["events"] == events,
                        "pure crypto client changed world: " + case["name"])
                require(native.get("status") == "executed", "crypto execution status: " + case["name"])
                if mode in ("exact", "spare"):
                    require(_equal(observation, {"kind": "success", "type": schema["result"],
                            "value": expected, "memory": [value], "events": events}),
                            "crypto independent result mismatch: " + case["name"])
                    require((native["steps_left"], native["cells_left"]) ==
                            (supplied_steps - steps, supplied_cells - cells),
                            "crypto exact credit mismatch: " + case["name"])
                else:
                    resource = "steps" if mode == "short_steps" else "cells"
                    require(observation["kind"] == "resource" and observation["resource"] == resource,
                            "crypto budget boundary: " + case["name"])
                    case["resource"] = resource
                case["status"] = "passed"
                report["passed_case_count"] += 1
                report.pop("active_case", None)
                checkpoint()
        report["completed"] = True
        for key in ("active_command", "active_fixture"):
            report.pop(key, None)

    checkpoint()
    try:
        # Store compact oracle data once; checkpoints never duplicate full worlds.
        compact_save(directory / "fixtures.json", rows)
        perform()
    except Exception as error:
        report["failure"] = {"type": type(error).__name__, "message": str(error)}
        for case in report["cases"]:
            if case["status"] == "running":
                case["status"] = "failed"
        checkpoint()
        raise
    checkpoint()
    return report
