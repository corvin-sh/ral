"""Finite native evidence for state and effects, not a proof of the OS or Rust runtime.

Logical events record acknowledgements. Journal bytes record physical writes;
neither an acknowledgement nor a flush is a durability/atomicity guarantee.
"""
from __future__ import annotations

import errno
import json
from pathlib import Path
import re
import sys

from bootstrap_support.evidence import digest, save, command_timeout
from proofs.native_build import stage_native_modules


CLIENTS = ("success", "failure", "twice", "borrowed", "readonly", "packed")
OBSERVABLES = ("status", "observation", "steps_left", "cells_left")
# This code runs only in a subprocess, before exec of the real native binary.
# stdout is a pipe in the receipt runner, not a regular file subject to this cap.
LIMIT_LAUNCHER = (
    "import os, resource, signal, sys\n"
    "limit = int(sys.argv[1])\n"
    "signal.signal(signal.SIGXFSZ, signal.SIG_IGN)\n"
    "resource.setrlimit(resource.RLIMIT_FSIZE, (limit, limit))\n"
    "os.execv(sys.argv[2], sys.argv[2:])\n"
)


def _nat(value):
    return ["nat", value]


def _memory(n, increment=0, packed=False, borrowed=False):
    return [["pair", _nat(4 if packed else 3), _nat(6 if packed else 5)],
            _nat(n + increment), _nat(24 if borrowed else 23)]


def _record(value):
    return (json.dumps(_nat(value), separators=(",", ":")) + "\n").encode("utf-8")


def _fixtures():
    """Independent hand-derived expectations: never filled from model output."""
    rows = []
    failure_code = 2**192 + 77

    def add(name, client, policy, mode, n, steps, cells, remaining, kind="success",
            increment=0, publications=0, packed=False, borrowed=False, resource=None,
            failure_at="never", error_code=0, partial=False):
        memory = _memory(n, increment, packed, borrowed)
        if kind != "success" and policy == "rollback":
            memory = _memory(n)
        observation = {"kind": kind, "memory": memory,
                       "events": [_nat(41)] + [_nat(n + i) for i in range(1, publications + 1)]}
        if kind == "success":
            observation.update(type="Nat", value=_nat(4 if client == "packed" else n + increment))
        elif kind == "failure":
            observation["code"] = failure_code
        elif kind == "resource":
            observation["resource"] = resource
        elif kind == "io_failure":
            observation.update(code=error_code, attempted=_nat(n + increment), delivery="unknown")
        before = _record(41)
        after = before
        if mode == "append":
            after += b"".join(_record(n + i) for i in range(1, publications + 1))
            if partial:
                after += _record(n + increment)[:5]
        rows.append(dict(name=name, client=client, policy=policy, mode=mode, n=n,
                         steps=steps, cells=cells, failure_at=failure_at, error_code=error_code,
                         expected={"status": "environment_error" if kind == "io_failure" else "executed",
                                   "observation": observation, "steps_left": remaining[0],
                                   "cells_left": remaining[1]},
                         expected_exit=3 if kind == "io_failure" else 0,
                         before=before, after=after, partial=partial))

    costs = {"success": (13, 13), "failure": (13, 13), "twice": (25, 26),
             "borrowed": (8, 9), "readonly": (1, 0), "packed": (20, 15)}
    for width, n in (("small", 7), ("wide", 2**200 + 29)):
        for policy in ("keep", "rollback"):
            for client in CLIENTS:
                used_steps, used_cells = costs[client]
                steps, cells = ((used_steps, used_cells) if width == "small"
                                else (2**130 + 17, 2**131 + 19))
                increment = 2 if client == "twice" else int(client in ("success", "failure"))
                add(f"{client}-{width}-{policy}-append", client, policy, "append", n, steps, cells,
                    (steps - used_steps, cells - used_cells),
                    kind="failure" if client == "failure" else "success",
                    increment=increment, publications=increment, packed=client == "packed",
                    borrowed=client == "borrowed")
                if client in ("readonly", "borrowed"):
                    add(f"{client}-{width}-{policy}-readonly", client, policy, "readonly", n,
                        used_steps, used_cells, (0, 0), borrowed=client == "borrowed")
                if width == "small" and client in ("success", "failure", "twice"):
                    add(f"{client}-{policy}-none", client, policy, "none", n,
                        used_steps, used_cells, (0, 0),
                        kind="failure" if client == "failure" else "success",
                        increment=increment, publications=increment)
            for client in ("success", "failure"):
                add(f"{client}-{width}-{policy}-ebadf", client, policy, "readonly", n,
                    100, 100, (89, 88), kind="io_failure", increment=1,
                    failure_at=0, error_code=errno.EBADF)
            add(f"twice-{width}-{policy}-partial-efbig", "twice", policy, "append", n,
                100, 100, (77, 75), kind="io_failure", increment=2, publications=1,
                failure_at=1, error_code=errno.EFBIG, partial=True)

    for policy in ("keep", "rollback"):
        # Both single-publication clients have these same pre/following-emit boundaries.
        for client in ("success", "failure"):
            for label, steps, cells, remaining, publications, resource in (
                ("pre-emit-step", 10, 100, (0, 90), 0, "steps"),
                ("post-emit-step", 11, 100, (0, 88), 1, "steps"),
                ("emit-cell", 13, 11, (2, 1), 0, "cells"),
            ):
                add(f"{client}-{policy}-{label}", client, policy, "append", 7,
                    steps, cells, remaining, kind="resource", increment=1,
                    publications=publications, resource=resource)
        add(f"failure-{policy}-final-step", "failure", policy, "append", 7,
            12, 13, (0, 0), kind="resource", increment=1, publications=1, resource="steps")
        add(f"failure-{policy}-final-cell", "failure", policy, "append", 7,
            13, 12, (1, 0), kind="resource", increment=1, publications=1, resource="cells")
        add(f"success-{policy}-zero-steps", "success", policy, "append", 7,
            0, 100, (0, 100), kind="resource", resource="steps")
        add(f"success-{policy}-zero-cells", "success", policy, "append", 7,
            100, 0, (99, 0), kind="resource", resource="cells")
        for label, steps, cells, remaining, committed, resource in (
            ("pre-put-step", 15, 15, (0, 4), False, "steps"),
            ("post-put-step", 16, 15, (0, 2), True, "steps"),
            ("put-cell", 20, 12, (4, 1), False, "cells"),
        ):
            add(f"packed-{policy}-{label}", "packed", policy, "append", 7,
                steps, cells, remaining, kind="resource", packed=committed, resource=resource)
    return rows


def check_runtime(root, output, lean, environment, manifest, execute, require):
    root, output = Path(root).resolve(), Path(output).resolve()
    directory = output / "runtime"
    directory.mkdir()
    corpus = directory / "corpus"
    corpus.mkdir()
    frozen = directory / "frozen"
    target = corpus / "target"
    binary = target / "debug/ral-native"
    report = {
        "corpus": str(corpus.relative_to(output)), "binary": str(binary.relative_to(output)),
        "compilations": [], "cases": [], "sources": {}, "artifacts": {}, "receipts": {},
        "environment": {key: environment[key] for key in
                        ("ELAN_TOOLCHAIN", "LEAN_PATH", "CARGO_NET_OFFLINE", "RUSTUP_TOOLCHAIN")
                        if key in environment},
        "claims": {
            "scope": "Finite native executions and separately executed reference model comparisons.",
            "logical_trace": "Only acknowledged publications extend events; mode none has no physical IO.",
            "physical_trace": "Journal bytes are checked separately, including an unacknowledged partial record.",
            "rollback": "On non-success only memory is restored; credits and acknowledged events remain.",
            "external_premises": ["Host OS File/errno/RLIMIT_FSIZE behavior and toolchain correctness",
                                  "Exclusive writer to each newly created journal",
                                  "No durability, fsync, or whole-record atomicity guarantee"],
        },
        "partial_write_launcher": LIMIT_LAUNCHER,
    }
    manifest["runtime_effects"] = report

    def artifact(path):
        report["artifacts"][str(path.relative_to(output))] = digest(path.read_bytes())

    def freeze(relative):
        data = (root / relative).read_bytes()
        sha = digest(data)
        manifest.setdefault("sources", {})[relative] = sha
        report["sources"][relative] = sha
        destination = frozen / relative
        destination.parent.mkdir(parents=True, exist_ok=True)
        destination.write_bytes(data)
        artifact(destination)
        return data

    for relative in ("proofs/runtime_checks.py", "proofs/native_build.py", "bootstrap_support/evidence.py"):
        freeze(relative)
    (corpus / "rt.rs").write_bytes(freeze("proofs/native_runtime.rs"))
    for name in ("Cargo.toml", "Cargo.lock"):
        (corpus / name).write_bytes(freeze("proofs/native/" + name))
    (corpus / "runtime").mkdir()
    (corpus / "runtime/Cargo.toml").write_bytes(freeze("proofs/native/runtime/Cargo.toml"))

    # Freeze the actual local import closure, including the original driver template.
    # Never substitute live source bytes for differently compiled parent snapshots.
    pending = ["Ral.RuntimeEffectsRun", "Ral.EffectPermissions", "Ral.NativeRun"]
    seen = set()
    while pending:
        module = pending.pop()
        if module in seen:
            continue
        seen.add(module)
        relative = "proofs/" + module.replace(".", "/") + ".lean"
        data = freeze(relative)
        compiled_source = output / (module.replace(".", "/") + ".lean")
        require(compiled_source.is_file() and compiled_source.read_bytes() == data,
                "runtime frozen Lean source differs: " + module)
        for imports in re.findall(r"^import\s+([^\n]+)", data.decode("utf-8"), re.MULTILINE):
            pending.extend(name for name in imports.split() if name.startswith("Ral."))

    def command(name, argv, expected_exit=0, timeout=None):
        timeout = command_timeout(manifest, timeout)
        receipt = execute(name, argv, timeout=timeout)
        require(receipt["status"] == "exited" and receipt["returncode"] == expected_exit,
                "runtime command exit mismatch: " + name)
        receipt_dir = output / "commands" / name
        report["receipts"][name] = {"directory": str(receipt_dir.relative_to(output)),
                                    "expected_exit": expected_exit, "record": receipt}
        for path in sorted(receipt_dir.rglob("*")):
            if path.is_file():
                artifact(path)
        return receipt

    def json_command(name, argv, expected_exit):
        command(name, argv, expected_exit)
        path = output / "commands" / name / "stdout"
        try:
            value = json.loads(path.read_text())
        except (OSError, ValueError) as error:
            require(False, "runtime command did not return JSON: " + name)
            return {"receipt_error": str(error)}
        if not isinstance(value, dict):
            require(False, "runtime command did not return an object: " + name)
            return {"receipt_value": value}
        return value

    for name, argv in (("runtime_rustc_version", ["rustc", "-Vv"]),
                       ("runtime_cargo_version", ["cargo", "--version"])):
        command(name, argv)
        report[name] = (output / "commands" / name / "stdout").read_text()
    report["python"] = {"executable": sys.executable, "version": sys.version,
                        "platform": sys.platform, "EBADF": errno.EBADF, "EFBIG": errno.EFBIG}

    modules, dispatch, compiled = [], [], set()
    program_lengths = []
    schema_expected = {"store": [["Pair", "Nat", "Nat"], "Nat", "Nat"],
                       "event": "Nat", "result": "Nat"}
    for client in CLIENTS:
        result = json_command("runtime_emit_" + client,
                              [lean, "--run", str(output / "Ral/RuntimeEffectsRun.lean"),
                               "--emit", client], 0)
        report["compilations"].append({"client": client, "actual": result})
        ready = (result.get("status") == "compiled" and result.get("renderer_checked") is True
                 and isinstance(result.get("program"), str) and bool(result["program"])
                 and result.get("schema") == schema_expected and isinstance(result.get("core"), str))
        require(ready, "runtime compiler omitted checked client/schema: " + client)
        if not ready:
            continue
        program = corpus / ("program-" + client + ".rs")
        schema = corpus / ("schema-" + client + ".json")
        program.write_text(result["program"], encoding="utf-8")
        save(schema, result["schema"])
        artifact(program)
        artifact(schema)
        compiled.add(client)
        program_lengths.append(len(result["program"]))
        modules.append(("client_" + client, "program-" + client + ".rs"))
        dispatch.append(f'        "{client}" => rt::run_cli_effects_args(client_{client}::entry, '
                        f'include_str!("schema-{client}.json"), &args[4..], policy, publisher),')

    modules = stage_native_modules(corpus, modules, command, require, artifact,
                                   "runtime_corpus",
                                   recursion_limit=max(program_lengths, default=0) + 256)
    main = ('#![recursion_limit = "' + str(max(program_lengths, default=0) + 256) + '"]\n'
            'use ral_native_runtime as rt;\n' + "\n".join(modules) + '''
fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.len() != 7 {
        eprintln!("usage: CLIENT POLICY MODE JOURNAL WORLD STEPS CELLS");
        std::process::exit(2);
    }
    let policy = match args[1].as_str() {
        "keep" => rt::MemoryPolicy::KeepReached,
        "rollback" => rt::MemoryPolicy::RollbackOnFailure,
        _ => { eprintln!("unknown memory policy"); std::process::exit(2); }
    };
    let publisher = match args[2].as_str() {
        "none" => None,
        "append" => Some(std::fs::OpenOptions::new().append(true).open(&args[3])
            .expect("open existing append journal")),
        "readonly" => Some(std::fs::File::open(&args[3]).expect("open readonly journal")),
        _ => { eprintln!("unknown publisher mode"); std::process::exit(2); }
    };
    match args[0].as_str() {
''' + "\n".join(dispatch) + '''
        _ => { eprintln!("unknown effect client"); std::process::exit(2); }
    }
}
''')
    (corpus / "main.rs").write_text(main, encoding="utf-8")
    for name in ("main.rs", "rt.rs", "Cargo.toml", "Cargo.lock", "runtime/Cargo.toml"):
        artifact(corpus / name)
    build = command("runtime_corpus_build", ["cargo", "build", "--locked", "--offline", "--jobs", "4",
                    "--manifest-path", str(corpus / "Cargo.toml"), "--target-dir", str(target)],
                    timeout=300)
    built = build["status"] == "exited" and build["returncode"] == 0 and binary.is_file()
    require(built, "runtime corpus executable did not build")
    require(compiled == set(CLIENTS), "runtime corpus does not contain all six actual clients")
    if built:
        artifact(binary)

    for row in _fixtures():
        name, client = row["name"], row["client"]
        case_dir = directory / "cases" / name
        case_dir.mkdir(parents=True)
        world, journal = case_dir / "world.json", case_dir / "journal.jsonl"
        save(world, {"memory": list(zip(schema_expected["store"], _memory(row["n"]))),
                     "event": "Nat", "events": [_nat(41)]})
        journal.write_bytes(row["before"])
        before_path, expected_path = case_dir / "journal-before.bin", case_dir / "journal-expected.bin"
        before_path.write_bytes(row["before"])
        expected_path.write_bytes(row["after"])
        artifact(world)
        artifact(before_path)
        artifact(expected_path)
        model = json_command("runtime_model_" + name,
                             [lean, "--run", str(output / "Ral/RuntimeEffectsRun.lean"), client,
                              str(world), row["policy"], str(row["failure_at"]), str(row["error_code"]),
                              str(row["steps"]), str(row["cells"])], row["expected_exit"])
        require(all(key in model and model[key] == row["expected"][key] for key in OBSERVABLES),
                "runtime independent fixture disagrees with model: " + name)
        actual = None
        argv = [str(binary), client, row["policy"], row["mode"], str(journal), str(world),
                str(row["steps"]), str(row["cells"])]
        limit = None
        if row["partial"]:
            limit = len(row["before"]) + len(_record(row["n"] + 1)) + 5
            argv = [sys.executable, "-c", LIMIT_LAUNCHER, str(limit)] + argv
        if built and client in compiled:
            actual = json_command("runtime_run_" + name, argv, row["expected_exit"])
            require(all(key in actual and actual[key] == row["expected"][key] for key in OBSERVABLES),
                    "runtime independent native fixture mismatch: " + name)
            require(all(key in actual and key in model and actual[key] == model[key] for key in OBSERVABLES),
                    "runtime native/reference exact mismatch: " + name)
        after = journal.read_bytes()
        after_path = case_dir / "journal-after.bin"
        after_path.write_bytes(after)
        artifact(journal)
        artifact(after_path)
        require(actual is not None and after == row["after"],
                "runtime physical journal mismatch or native run unavailable: " + name)
        partial_evidence = None
        if row["partial"]:
            acknowledged = row["before"] + _record(row["n"] + 1)
            attempted = _record(row["n"] + 2)
            suffix = after[len(acknowledged):] if after.startswith(acknowledged) else b""
            partial_evidence = {
                "acknowledged_prefix_present": after.startswith(acknowledged),
                "partial_byte_count": len(suffix),
                "nonempty_strict_record_prefix": bool(suffix) and len(suffix) < len(attempted)
                                                 and attempted.startswith(suffix),
                "rlimit_fsize": limit,
                "actual_error_code": (actual or {}).get("observation", {}).get("code"),
            }
            require(partial_evidence["acknowledged_prefix_present"]
                    and partial_evidence["nonempty_strict_record_prefix"]
                    and partial_evidence["actual_error_code"] == errno.EFBIG,
                    "runtime lacks genuine EFBIG partial-write evidence after acknowledgement: " + name)
        report["cases"].append({
            **{key: row[key] for key in ("name", "client", "policy", "mode", "steps", "cells",
                                        "failure_at", "error_code", "expected", "expected_exit")},
            "world": str(world.relative_to(output)), "journal": str(journal.relative_to(output)),
            "model": model, "actual": actual,
            "journal_before": str(before_path.relative_to(output)),
            "journal_after": str(after_path.relative_to(output)),
            "journal_expected": str(expected_path.relative_to(output)),
            "journal_before_hex": row["before"].hex(), "journal_after_hex": after.hex(),
            "journal_expected_hex": row["after"].hex(), "partial_write": partial_evidence,
            "artifacts": {str(path.relative_to(output)): report["artifacts"][str(path.relative_to(output))]
                          for path in (world, journal, before_path, after_path, expected_path)},
        })
    save(directory / "results.json", report)
