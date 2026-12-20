"""Independent traceparent/queue oracles and observed transaction continuation.

Finite P0/native agreement is not a runtime threading, RNG, filesystem or SQLite
refinement proof. Original observability_smoke.py remains an independent gate.
"""
from __future__ import annotations

import json
from pathlib import Path
import re

from bootstrap_support.evidence import digest, save, command_timeout
from proofs.native_build import stage_native_modules
from proofs.reference_build import compile_reference
from proofs.storage_checks import _compact
from proofs.transaction_checks import (
    pair, nat, boolean, sequence, unsequence, state, request, encode_state,
    decode_state, encode_request, transition,
)

NONE = ["left", "unit"]
VALID = "00-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01"


def byte_string(text):
    data = text.encode("utf-8") if isinstance(text, str) else text
    return sequence([nat(b) for b in data])


def some(value):
    return ["right", value]


def parse_oracle(text):
    """Do not split/parse via the generated implementation or its model."""
    raw = text.encode("utf-8") if isinstance(text, str) else bytes(text)
    if len(raw) != 55 or raw[:3] != b"00-" or raw[35] != 45 or raw[52] != 45:
        return NONE
    fields = (raw[3:35], raw[36:52], raw[53:55])
    if any(any(b not in b"0123456789abcdefABCDEF" for b in field) for field in fields):
        return NONE
    if int(fields[0], 16) == 0 or int(fields[1], 16) == 0:
        return NONE
    return some(pair(byte_string(fields[0].lower()),
                     pair(byte_string(fields[1].lower()), byte_string(fields[2].lower()))))


def trace():
    return parse_oracle(VALID)[1]


def public_event(context):
    trace_id = NONE if context == NONE else some(context[1][1])
    return pair(byte_string("accounts"), pair(byte_string("transfer"), pair("unit", trace_id)))


def preparation(queue, enabled=True, connected=True, fault=False, context=None):
    return pair(sequence(queue), pair(boolean(enabled), pair(boolean(connected),
                pair(boolean(fault), some(trace()) if context is None else context))))


def queue_oracle(queue, enabled=True, connected=True, fault=False, context=None):
    if not enabled:
        return pair(sequence(queue), nat(0))
    if not connected:
        return pair(sequence(queue), nat(3))
    if len(queue) >= 128:
        return pair(sequence(queue), nat(2))
    if fault:
        return pair(sequence(queue), nat(4))
    event = public_event(some(trace()) if context is None else context)
    return pair(sequence([event] + queue), nat(1))


def fixtures():
    cases = []

    def add(name, client, value, expected):
        cases.append(dict(name=name, client=client, value=value, expected=expected))

    texts = {
        "valid": VALID, "uppercase": VALID.upper(),
        "flags-ff": VALID[:-2] + "fF", "flags-zero": VALID[:-2] + "00",
        "short": VALID[:-1], "long": VALID + "0", "trailing-field": VALID + "-00",
        "version01": "01" + VALID[2:], "versionff": "ff" + VALID[2:],
        "zero-trace": "00-" + "0" * 32 + VALID[35:],
        "zero-span": VALID[:36] + "0" * 16 + VALID[52:],
        "missing-separator": VALID[:35] + VALID[36:],
        "nonascii": VALID[:3] + "é" + VALID[4:], "space": " " + VALID,
        "newline": VALID + "\n", "empty": "", "nul": VALID[:10] + "\0" + VALID[11:],
        "minimum": "00-" + "0" * 31 + "1-" + "0" * 15 + "1-00",
        "maximum": "00-" + "f" * 32 + "-" + "f" * 16 + "-ff",
    }
    for index in (0, 1, 2, 3, 34, 35, 36, 51, 52, 53, 54):
        texts[f"badhex-position-{index}"] = VALID[:index] + "g" + VALID[index + 1:]
    for name, text in texts.items():
        add("parse-" + name, "parse", byte_string(text), parse_oracle(text))
    good = some(byte_string(VALID))
    for name, values, expected in (
        ("singleton", [good], parse_oracle(VALID)), ("missing", [], NONE),
        ("invalid-transport", [NONE], NONE), ("duplicate", [good, good], NONE),
        ("invalid-first", [NONE, good], NONE), ("invalid-last", [good, NONE], NONE),
        ("invalid-middle", [good, NONE, good], NONE),
        ("invalid-syntax", [some(byte_string("garbage"))], NONE),
    ):
        add("headers-" + name, "inbound", sequence(values), expected)
    add("encode-valid", "encode", trace(), some(byte_string(VALID)))
    upper_trace = pair(byte_string("A" * 32), pair(byte_string("B" * 16), byte_string("Ff")))
    add("encode-uppercase", "encode", upper_trace,
        some(byte_string("00-" + "a" * 32 + "-" + "b" * 16 + "-ff")))
    add("encode-zero", "encode", pair(byte_string("0" * 32), trace()[2]), NONE)
    add("encode-invalid-width", "encode", pair(byte_string("a" * 31), trace()[2]), NONE)
    add("encode-invalid-digit", "encode", pair(byte_string("g" * 32), trace()[2]), NONE)
    for name, span in (("fresh", "1234567890ABCDEF"), ("same", "00f067aa0ba902b7"),
                       ("zero", "0" * 16), ("short", "a" * 15), ("badhex", "g" * 16)):
        expected = NONE if name in ("zero", "short", "badhex") else some(
            pair(trace()[1], pair(byte_string(span.lower()), trace()[2][2])))
        add("child-" + name, "child", pair(trace(), byte_string(span)), expected)
    invalid_parent = pair(byte_string("0" * 32), trace()[2])
    add("child-invalid-parent", "child", pair(invalid_parent, byte_string("1" * 16)), NONE)
    add("event-invalid-trace", "event", some(invalid_parent), public_event(NONE))
    for context in (NONE, some(trace())):
        suffix = "none" if context == NONE else "trace"
        add("event-" + suffix, "event", context, public_event(context))
        for secret in ("credential-A", "credential-B", "request-body-secret", "arbitrary-error-secret"):
            add("private-" + suffix + "-" + secret, "private_event",
                pair(context, byte_string(secret)), public_event(context))
    sentinel = pair(byte_string("prior"), pair(byte_string("declared"), pair("unit", NONE)))
    for count in (0, 1, 127, 128, 129):
        queue = [sentinel] * count
        for outcome, flags in (("ready", {}), ("disabled", {"enabled": False}),
                               ("disconnected", {"connected": False}), ("fault", {"fault": True})):
            add(f"queue-{count}-{outcome}", "submit", preparation(queue, **flags),
                queue_oracle(queue, **flags))
    add("queue-no-trace", "submit", preparation([], context=NONE), queue_oracle([], context=NONE))
    return cases


def check_observability(root, output, lean, environment, manifest, execute, require):
    root, output = Path(root).resolve(), Path(output).resolve()
    directory, corpus = output / "observability", output / "observability/corpus"
    corpus.mkdir(parents=True)
    report = {"sources": {}, "artifacts": {}, "receipts": {}, "cases": [], "continuations": [],
              "scope": "P0 laws and finite native/reference/oracle agreement; not thread/OS/RNG/SQLite refinement",
              "assumptions": ["faithful complete header adapter including invalid slots", "source-fixed declarations",
                              "RNG freshness", "non-waiting try_send adapter", "worker I/O isolation",
                              "adapter FIFO order equals reverse of physical P0 queue",
                              "host invokes telemetry as a separate machine with separate credits",
                              "fault4 is optional preparation/adapter failure, not source worker write failure",
                              "worker I/O occurs after enqueue and supplies no durable acknowledgement",
                              "durable transaction audit remains mandatory"],
              "original_gate": "observability_smoke.py retained, not executed by this helper"}
    manifest["observability"] = report

    def artifact(path):
        report["artifacts"][str(path.relative_to(output))] = digest(path.read_bytes())

    def checkpoint():
        save(directory / "results.json", report)

    def freeze(relative):
        data = (root / relative).read_bytes()
        report["sources"][relative] = digest(data)
        target = directory / "frozen" / relative
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(data)
        artifact(target)
        return data

    for relative in ("proofs/observability_checks.py", "proofs/transaction_checks.py",
                     "proofs/storage_checks.py", "proofs/value_checks.py",
                     "proofs/native_build.py", "proofs/reference_build.py", "bootstrap_support/evidence.py",
                     "runtime/src/observability.rs", "tests/smoke/observability_smoke.py"):
        freeze(relative)
    pending, seen = ["Ral.ObservabilityRun"], set()
    while pending:
        module = pending.pop()
        if module in seen:
            continue
        seen.add(module)
        relative = "proofs/" + module.replace(".", "/") + ".lean"
        data = freeze(relative)
        require((output / relative.removeprefix("proofs/")).read_bytes() == data,
                "observability frozen compiled source mismatch: " + module)
        for imports in re.findall(r"^import\s+([^\n]+)", data.decode(), re.MULTILINE):
            pending.extend(name for name in imports.split()
                           if (root / "proofs" / (name.replace(".", "/") + ".lean")).is_file())
    (corpus / "rt.rs").write_bytes(freeze("proofs/native_runtime.rs"))
    (corpus / "runtime").mkdir()
    for name in ("Cargo.toml", "Cargo.lock", "runtime/Cargo.toml"):
        (corpus / name).write_bytes(freeze("proofs/native/" + name))

    def command(name, argv, timeout=None):
        timeout = command_timeout(manifest, timeout)
        receipt = execute(name, argv, timeout=timeout)
        report["receipts"][name] = receipt
        for path in sorted((output / "commands" / name).rglob("*")):
            if path.is_file():
                artifact(path)
        checkpoint()
        require(receipt["returncode"] == 0, "observability command failed: " + name)
        return receipt

    def json_command(name, argv):
        command(name, argv)
        return json.loads((output / "commands" / name / "stdout").read_text())

    reference = compile_reference(root, output, lean, "Ral.ObservabilityRun", command, require, artifact)
    report["compiled_reference"] = reference
    runner = reference["argv"]
    schemas, modules, dispatch = {}, [], []
    clients = ("parse", "encode", "inbound", "child", "event", "private_event", "submit", "business")
    for client in clients:
        emitted = json_command("obs_emit_" + client, runner + ["--emit", client])
        require(emitted.get("status") == "compiled" and emitted.get("renderer_checked") is True,
                "observability renderer rejected " + client)
        schemas[client] = emitted["schema"]
        (corpus / (client + ".rs")).write_text(emitted["program"])
        save(corpus / (client + ".json"), emitted["schema"])
        artifact(corpus / (client + ".rs")); artifact(corpus / (client + ".json"))
        modules.append((client, client + ".rs"))
        dispatch.append(f'        "{client}" => rt::run_cli_args({client}::entry, include_str!("{client}.json"), &args[1..]),')
    imports = stage_native_modules(corpus, modules, command, require, artifact, "obs")
    (corpus / "main.rs").write_text('use ral_native_runtime as rt;\n' + '\n'.join(imports) +
        '\nfn main() {\n    let args: Vec<String> = std::env::args().skip(1).collect();\n' +
        '    if args.len() != 4 { std::process::exit(2); }\n    match args[0].as_str() {\n' +
        '\n'.join(dispatch) + '\n        _ => std::process::exit(2),\n    }\n}\n')
    for name in ("main.rs", "rt.rs", "Cargo.toml", "Cargo.lock", "runtime/Cargo.toml"):
        artifact(corpus / name)
    target = corpus / "target"
    command("obs_native_build", ["cargo", "build", "--jobs", "4", "--locked", "--offline",
            "--manifest-path", str(corpus / "Cargo.toml"), "--target-dir", str(target)], timeout=600)
    binary = target / "debug/ral-native"
    artifact(binary)

    def run_case(name, client, memory, expected, next_memory=None, all_modes=True):
        schema = schemas[client]
        world = {"memory": [[ty, value] for ty, value in zip(schema["store"], memory)],
                 "event": "Unit", "events": ["unit", "unit"]}
        path = directory / "worlds" / (name + ".json")
        path.parent.mkdir(exist_ok=True)
        path.write_text(_compact(world) + "\n"); artifact(path)
        costs = json_command("obs_cost_" + name, runner + ["--cost", client, str(path)])
        steps, cells = costs["steps"], costs["cells"]
        modes = [("exact", steps, cells), ("spare", steps + 7, cells + 11)]
        if all_modes:
            modes += [("short_steps", steps - 1, cells), ("short_cells", steps, cells - 1)]
        observations = {}
        for mode, supplied_steps, supplied_cells in modes:
            label = name + "_" + mode
            args = [client, str(path), str(supplied_steps), str(supplied_cells)]
            native = json_command("obs_native_" + label, [str(binary)] + args)
            model = json_command("obs_reference_" + label, runner + args)
            report["cases"].append({"name": label, "costs": costs,
                "native_stdout": "commands/obs_native_" + label + "/stdout",
                "reference_stdout": "commands/obs_reference_" + label + "/stdout"})
            checkpoint()
            require(native == model, "observability native/reference mismatch: " + label)
            observed = native["observation"]
            require(observed["events"] == world["events"], "observability changed effect trace: " + label)
            if mode in ("exact", "spare"):
                require(observed == {"kind": "success", "type": schema["result"], "value": expected,
                        "memory": memory if next_memory is None else next_memory, "events": world["events"]},
                        "observability complete-state oracle mismatch: " + label)
                require((native["steps_left"], native["cells_left"]) ==
                        ((0, 0) if mode == "exact" else (7, 11)), "observability spare credits mismatch: " + label)
            else:
                require(observed["kind"] == "resource" and observed["resource"] ==
                        ("steps" if mode == "short_steps" else "cells"), "observability exhaustion mismatch: " + label)
                require(observed["memory"] == memory, "pure observability mutated world: " + label)
            observations[mode] = native
        return observations

    observed_cases = {}
    for row in fixtures():
        observed_cases[row["name"]] = run_case(row["name"], row["client"], [row["value"]], row["expected"])

    observed_queue = unsequence(observed_cases["queue-127-ready"]["exact"]["observation"]["value"][1])
    require(len(observed_queue) == 128, "bounded enqueue failed at 127")
    full_continuation = run_case("queue-observed-128", "submit", [preparation(observed_queue)],
                                 pair(sequence(observed_queue), nat(2)))
    require(full_continuation["exact"]["observation"]["value"][1] == sequence(observed_queue),
            "full queue continuation changed the complete retained prefix")

    # FIFO abstraction is independent of physical newest-first storage.
    # e2 has a different trace identity so reversing an accidental LIFO result
    # cannot pass by comparing indistinguishable sentinel events.
    first_context = some(trace())
    second_context = parse_oracle("00-" + "1" * 32 + "-" + "2" * 16 + "-01")
    first_event, second_event = public_event(first_context), public_event(second_context)
    first_enqueue = run_case("fifo-e1", "submit", [preparation([], context=first_context)],
                             pair(sequence([first_event]), nat(1)))
    first_observed_queue = unsequence(first_enqueue["exact"]["observation"]["value"][1])
    second_enqueue = run_case("fifo-e2-after-observed-e1", "submit",
                              [preparation(first_observed_queue, context=second_context)],
                              pair(sequence([second_event, first_event]), nat(1)))
    second_observed_queue = unsequence(second_enqueue["exact"]["observation"]["value"][1])
    fifo_projection = list(reversed(second_observed_queue))
    require(fifo_projection == [first_event, second_event], "native queue FIFO abstraction changed enqueue order")
    report["fifo_order"] = {"physical": second_observed_queue, "fifo": fifo_projection,
                            "expected_fifo": [first_event, second_event],
                            "adapter_contract": "oldest-first mpsc order = reverse(newest-first P0 storage)"}
    checkpoint()

    # Actual packed publication, followed by real bounded preparation/submission
    # under separate credits, then replay from the observed published state.
    old, req = state(), request()
    successor, response = transition("inbox", old, req, audited=True, source_mode=True)
    published = run_case("business-commit", "business", [encode_state(old, True), encode_request(req, True)],
                         response, [encode_state(successor, True), encode_request(req, True)], all_modes=False)
    actual_state = published["exact"]["observation"]["memory"][0]
    require(decode_state(actual_state, True)["audits"] == successor["audits"], "durable audit publication missing")
    by_name = {row["name"]: row for row in fixtures()}
    for case in ("queue-127-ready", "queue-128-ready", "queue-129-ready", "queue-0-disabled",
                 "queue-0-disconnected", "queue-0-fault"):
        row = by_name[case]
        after_commit = run_case("after-commit-" + case, "submit", [row["value"]], row["expected"])
        for mode in after_commit:
            # Feed the actual published state forward; no model substitute.
            continued_state, replay_response = transition("inbox", decode_state(actual_state, True), req,
                                                          audited=True, source_mode=True)
            replayed = run_case("continuation-" + case + "-" + mode, "business",
                [actual_state, encode_request(req, True)], replay_response,
                [encode_state(continued_state, True), encode_request(req, True)], all_modes=False)
            require(replayed["exact"]["observation"]["memory"][0] == actual_state,
                    "telemetry continuation duplicated mutation or audit")
            report["continuations"].append({"case": case, "mode": mode,
                "business_stdout": "commands/obs_native_business-commit_exact/stdout",
                "telemetry_stdout": "commands/obs_native_after-commit-" + case + "_" + mode + "/stdout",
                "replay_stdout": "commands/obs_native_continuation-" + case + "-" + mode + "_exact/stdout"})
            checkpoint()
    report["completed"] = True
    checkpoint()
