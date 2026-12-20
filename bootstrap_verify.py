#!/usr/bin/env python3
"""Fail-closed C0→C1→C2→C3 RAL bootstrap and frozen R8 regression evaluator.

Run from repository root: python3 bootstrap_verify.py
All receipts live under a never-reused verification/self-hosting/run-* directory.
"""
from __future__ import annotations

import json
import os
from pathlib import Path
import re
import sys
import shutil
import time
import traceback

from bootstrap_support.evidence import artifact_tree, digest, must_succeed, run, safe_environment, save
from bootstrap_support.guards import COMPILER_GRANTS, audit_generated, restricted_command
from bootstrap_support.corpus import AST_TESTS as AST_CASES, inventory, validate_driver

ROOT = Path(__file__).resolve().parent
BASE = ROOT / "verification/self-hosting/baseline-r8"
SELF = ROOT / "verification/self-hosting"
BASELINE_MANIFEST_SHA256 = "c5b9ba51e5e61ea69d6ba8a8360a3166351a3564b448b11c428faa7d3f25007a"
# Frozen native smoke scripts are the inventory, not a handpicked passing subset.
POSITIONAL = {"collections_smoke.py": ("compiler", "bounded-collections"),
              "typed_collections_smoke.py": ("compiler", "typed-collections"),
              "stream_ownership_smoke.py": ("compiler",),
              "durable_smoke.py": ("durable-orders",),
              "stream_measure.py": ("stream",)}
SPECIAL = {"identity_smoke.py": "compiler", "source_crypto_smoke.py": "compiler",
           "storage_smoke.py": "compiler"}
APP_SOURCE = {"bounded-collections": "bounded-collections.ral",
              "typed-collections": "typed-collections.ral",
              "durable-orders": "durable-orders.ral", "stream": "stream-transfer.ral",
              "fenced-inventory": "fenced-inventory.ral"}


def check_baseline(manifest: dict) -> dict[str, str]:
    expected = manifest.get("baseline_sha256")
    if manifest.get("baseline") != "baseline-r8" or not isinstance(expected, dict) or len(expected) < 100:
        raise RuntimeError("invalid or incomplete frozen baseline manifest")
    present = {p.relative_to(BASE).as_posix() for p in BASE.rglob("*") if p.is_file()}
    if present != set(expected):
        raise RuntimeError(f"frozen baseline changed: missing={sorted(set(expected)-present)}, unexpected={sorted(present-set(expected))}")
    if any((BASE / name).is_symlink() for name in expected):
        raise RuntimeError("frozen baseline file was replaced by a symlink")
    for name, original in expected.items():
        if digest((BASE / name).read_bytes()) != original:
            raise RuntimeError(f"frozen baseline checksum mismatch: {name}")
    if not manifest.get("success_command") == "cargo test --workspace --locked && python3 bootstrap_verify.py":
        raise RuntimeError("unexpected baseline acceptance contract")
    return expected


def source_closure() -> dict[str, str]:
    roots = (ROOT / "compiler", ROOT / "stdlib")
    if not (ROOT / "compiler/ralc.ral").is_file():
        raise RuntimeError("missing RAL compiler compiler/ralc.ral (no substitute seed)")
    names = [p for root in roots for p in root.rglob("*")
             if p.is_file() and p.suffix == ".ral" and p != ROOT / "compiler/selftest.ral"]
    if any(p.is_symlink() for p in names):
        raise RuntimeError("compiler RAL source closure contains a symlink")
    if not names:
        raise RuntimeError("empty RAL compiler source closure")
    return {str(p.relative_to(ROOT)): digest(p.read_bytes()) for p in sorted(names)}


def execute(compiler: Path, args: list[str], label: str, destination: Path, *, timeout=900,
            env=None, restricted=True, grant_tools=True) -> dict:
    command = [str(compiler), *args]
    if restricted:
        command = restricted_command(compiler, args, destination / "restriction")
    temporary = destination / "tmp"
    temporary.mkdir(parents=True, exist_ok=False)
    environment = safe_environment() if env is None else dict(env)
    environment.update(RAL_CORE_SOURCE_ROOT=str(ROOT),
                       RAL_CORE_OUTPUT_ROOT=str(destination.parent),
                       TMPDIR=str(temporary))
    if grant_tools:
        environment["RAL_CORE_TOOLS"] = COMPILER_GRANTS
    if args and args[0] == "check" and len(args) > 1:
        # Keep check receipts beside the source (ralc >= the receipts-dir change
        # defaults to ./.ral/receipts; older binaries ignore this variable).
        environment["RAL_RECEIPTS_DIR"] = str(Path(args[1]).resolve().parent)
    input_hash = digest(Path(args[1]).read_bytes()) if args and args[0] == "build" else None
    result = run(label, command, ROOT, destination / "process", timeout=timeout, env=environment)
    must_succeed(result)
    if input_hash is not None:
        build_source = Path(args[3] + ".build") / "source.ral"
        if digest(build_source.read_bytes()) != input_hash or digest(Path(args[1]).read_bytes()) != input_hash:
            raise RuntimeError(f"{label}: compiled native source binding changed")
    return result


def run_bootstrap(seed: Path, closure: dict[str, str], out: Path) -> list[Path]:
    if not seed.is_file():
        raise RuntimeError(f"missing updated Rust seed: {seed}; build by parent after core integration")
    compilers = [seed]
    for index in range(1, 4):
        path = out / f"C{index}"
        build = out / f"stage-{index}"
        build.mkdir()
        execute(compilers[-1], ["build", str(ROOT / "compiler/ralc.ral"), "-o", str(path)],
                f"C{index - 1} -> C{index}", build, timeout=1800,
                restricted=index > 1)  # C0 is trusted bootstrap seed only.
        build_dir = Path(str(path) + ".build")
        if not path.is_file() or not build_dir.is_dir():
            raise RuntimeError(f"stage {index} did not produce compiler and retained build directory")
        binding = build_dir / "source.ral"
        if digest(binding.read_bytes()) != closure["compiler/ralc.ral"]:
            raise RuntimeError(f"stage {index} source binding differs from declared compiler")
        declaration = build_dir / "compiler-closure.json"
        audit = audit_generated(build_dir, declaration, closure, ROOT / "compiler/host-abi.json",
                                compilers[-1], index)
        save(build / "closure-audit.json", audit)
        if index > 1:
            previous = json.loads((out / "stage-1/closure-audit.json").read_text())
            if audit["sources"] != previous["sources"] or \
                    audit["host_source_sha256"] != previous["host_source_sha256"]:
                raise RuntimeError(f"C{index} changed compiler module/host source closure")
        save(build / "artifact-sha256.json", artifact_tree(build_dir))
        compilers.append(path)
    first = json.loads((out / "stage-1/artifact-sha256.json").read_text())
    for i in (2, 3):
        if json.loads((out / f"stage-{i}/artifact-sha256.json").read_text()) != first:
            raise RuntimeError(f"C{i} generated compiler artifact differs from C1")
    return compilers


def run_corpus(compilers: list[Path], out: Path, baseline: dict[str, str], closure: dict[str, str]) -> None:
    files = {name: name.startswith("examples/rejected/") is False
             for name in baseline if name.startswith("examples/") and name.endswith(".ral")}
    if not files or not any(not accepted for accepted in files.values()):
        raise RuntimeError("positive/negative frozen examples absent")
    exported = out / "verifier-cases.jsonl"
    # Exporter is test-only and MUST be exercised by the actual Rust verifier tests,
    # preserving their original expectations, not a static extraction of source text.
    verifier_temp = out / "verifier-test-tmp"
    verifier_temp.mkdir()
    env = safe_environment(RAL_EXPORT_VERIFIER_CASES=str(exported),
                           CARGO_TARGET_DIR=str(out / "verifier-test-target"),
                           TMPDIR=str(verifier_temp))
    test = run("export original verifier cases", ["cargo", "test", "--workspace", "--locked",
              "--", "--test-threads=1"], ROOT, out / "test-export", timeout=1800, env=env)
    must_succeed(test)
    if not exported.is_file():
        raise RuntimeError("actual verifier unit tests did not export their source cases")
    originals = (BASE / "src/verify/tests.rs").read_text()
    names = set(re.findall(r"#\[test\]\s*fn\s+(\w+)\s*\(", originals))
    cases = []
    for line in exported.read_text().splitlines():
        item = json.loads(line)
        if set(item) != {"source", "expected_accept", "diagnostic", "test", "file", "line"}:
            raise RuntimeError("invalid test case export schema")
        name = item["test"].rsplit("::", 1)[-1] if isinstance(item["test"], str) else None
        if item["file"] != "src/verify/tests.rs" or name not in names:
            continue  # new-core unit tests are not part of frozen R8 verifier inventory
        item["test"] = name
        if not isinstance(item["source"], str) or not isinstance(item["expected_accept"], bool):
            raise RuntimeError("invalid exported verifier source/expectation")
        cases.append(item)
    if not cases or not any(c["expected_accept"] for c in cases) or not any(not c["expected_accept"] for c in cases):
        raise RuntimeError("original verifier positive/negative test export incomplete")
    missing = names - {c["test"] for c in cases} - AST_CASES
    if missing:
        raise RuntimeError(f"original verifier tests not represented in exported corpus: {sorted(missing)}")
    selftest = ROOT / "compiler/selftest.ral"
    if not selftest.is_file():
        raise RuntimeError("missing complete RAL internal regression driver compiler/selftest.ral")
    driver_sha = digest(selftest.read_bytes())
    expected_internal = inventory(BASE)
    save(out / "corpus-inventory.json", {"examples": files, "verifier_case_count": len(cases),
                                         "verifier_tests": sorted(names), "internal_cases": sorted(expected_internal),
                                         "selftest_source_sha256": driver_sha})
    reference = out / "corpus-oracle"
    reference.mkdir()
    # Every generation must satisfy the frozen acceptance expectations below.
    # Old Rust diagnostic wording and SMT formatting are not language contracts.
    # Retain all oracle receipts, but compare complete normalized artifacts and
    # diagnostics between the RAL generations, without erasing semantic changes.
    for generation, compiler in enumerate([SELF / "seed-target/debug/ralc", *compilers[1:]]):
        target = reference if generation == 0 else out / f"corpus-C{generation}"
        if generation:
            target.mkdir()
        for number, (name, accept) in enumerate(sorted(files.items())):
            receipt = check_case(compiler, name, (BASE / name).read_bytes(), accept, None,
                                 target / f"example-{number:04d}", restricted=generation != 0)
            if generation > 1 and receipt != json.loads((out / f"corpus-C1/example-{number:04d}/result.json").read_text()):
                raise RuntimeError(f"C{generation} changed C1 normalized example result: {name}")
        for number, item in enumerate(cases):
            receipt = check_case(compiler, f"unit:{item['test']}:{item['line']}", item["source"].encode(),
                                 item["expected_accept"], item["diagnostic"], target / f"unit-{number:04d}",
                                 restricted=generation != 0)
            if generation > 1 and receipt != json.loads((out / f"corpus-C1/unit-{number:04d}/result.json").read_text()):
                raise RuntimeError(f"C{generation} changed C1 normalized verifier result: {item['test']}:{item['line']}")
        if not generation:
            continue
        if digest(selftest.read_bytes()) != driver_sha:
            raise RuntimeError("RAL internal regression driver changed during evaluation")
        ast_binary = target / "ast-regressions"
        execute(compiler, ["build", str(selftest), "-o", str(ast_binary)],
                "compile original internal parser/checker/lowering/certificate regressions",
                target / "ast-build", timeout=1800)
        ast_build = Path(str(ast_binary) + ".build")
        if digest((ast_build / "source.ral").read_bytes()) != driver_sha:
            raise RuntimeError("RAL internal regression driver source binding mismatch")
        selftest_closure = dict(closure, **{"compiler/selftest.ral": driver_sha})
        driver_audit = audit_generated(ast_build, ast_build / "compiler-closure.json",
                                       selftest_closure, ROOT / "compiler/host-abi.json",
                                       compiler, generation + 1, entry="compiler/selftest.ral")
        save(target / "ast-closure-audit.json", driver_audit)
        artifacts = artifact_tree(ast_build)
        save(target / "ast-artifacts.json", artifacts)
        if generation > 1 and artifacts != json.loads((out / "corpus-C1/ast-artifacts.json").read_text()):
            raise RuntimeError(f"C{generation} changed generated internal regression artifacts")
        execute(ast_binary, [], "run real RAL parser/checker/lowering/certificate regressions",
                target / "ast-run", timeout=300, restricted=False, grant_tools=False,
                env=safe_environment(RAL_CORE_TOOLS="z3"))
        validation = validate_driver((target / "ast-run/process/stdout").read_bytes(), expected_internal)
        save(target / "ast-cases.json", validation)


def check_case(compiler: Path, label: str, raw: bytes, accepted: bool,
               diagnostic: str | None, destination: Path, *, restricted: bool) -> dict:
    destination.mkdir(parents=True, exist_ok=False)
    temporary = destination / "tmp"
    temporary.mkdir()
    source = destination / "input.ral"
    source.write_bytes(raw)
    command = ([str(compiler), "check", str(source)] if not restricted else
               restricted_command(compiler, ["check", str(source)], destination / "restriction"))
    environment = safe_environment(RAL_CORE_SOURCE_ROOT=str(ROOT),
                                   RAL_CORE_OUTPUT_ROOT=str(destination), TMPDIR=str(temporary),
                                   RAL_RECEIPTS_DIR=str(destination),
                                   **({"RAL_CORE_TOOLS": COMPILER_GRANTS} if restricted else {}))
    result = run(label, command, ROOT, destination / "process", timeout=300, env=environment)
    status = result["status"] == "exited" and result["returncode"] == 0
    if result["status"] != "exited" or not isinstance(result["returncode"], int) or result["returncode"] < 0 or status != accepted:
        raise RuntimeError(f"{label}: expected accepted={accepted}, got {result['status']}, {result['returncode']}")
    stderr = (destination / "process/stderr").read_bytes()
    if diagnostic is not None and (not isinstance(diagnostic, str) or accepted):
        raise RuntimeError(f"{label}: malformed original diagnostic export")
    from bootstrap_support.evidence import normalized_text
    receipts = {}
    roots = sorted(destination.glob("input.ral.check-*"))
    if len(roots) > 1 or (accepted and not roots):
        raise RuntimeError(f"{label}: missing or ambiguous retained check/source binding")
    for root in roots:
        if digest((root / "source.ral").read_bytes()) != digest(raw):
            raise RuntimeError(f"{label}: compiler proof source binding differs from input")
    for root in roots:
        for file in sorted(root.rglob("*")):
            if file.is_file() and file.suffix in (".smt2", ".stdout", ".stderr"):
                relative = file.relative_to(root).as_posix()
                relative = re.sub(r"(?<=run-)\d+-\d+", "<RUN_ID>", relative)
                if relative in receipts:
                    raise RuntimeError(f"ambiguous solver receipt: {relative}")
                receipts[relative] = digest(normalized_text(file.read_bytes(), [destination]))
    if accepted and not receipts:
        raise RuntimeError(f"{label}: accepted without solver receipts")
    projection = {"accepted": accepted, "input_sha256": digest(raw), "diagnostic": diagnostic,
                  "stdout_sha256": digest(normalized_text((destination / "process/stdout").read_bytes(), [destination])),
                  "stderr_sha256": digest(normalized_text(stderr, [destination])),
                  "proof_receipts": receipts}
    save(destination / "result.json", projection)
    return projection


def native_runners(compilers: list[Path], out: Path, baseline: dict[str, str]) -> None:
    runners = sorted(n for n in baseline if n.endswith("_smoke.py") or n in ("smoke.py", "real_etcd_faults.py", "stream_measure.py"))
    if not runners or "real_etcd_faults.py" not in runners:
        raise RuntimeError("frozen native/proof runner inventory incomplete")
    proxy = ROOT / "bootstrap_support/compiler_proxy.py"
    if not proxy.is_file() or not os.access(proxy, os.X_OK):
        raise RuntimeError(f"missing executable native compiler sandbox proxy: {proxy}")
    for i, compiler in enumerate(compilers[1:], 1):
        generation = out / f"native-C{i}"
        generation.mkdir()
        fixture = generation / "frozen-fixture"
        shutil.copytree(BASE, fixture)
        for name, expected in baseline.items():
            if digest((fixture / name).read_bytes()) != expected:
                raise RuntimeError(f"copied frozen native fixture changed: {name}")
        save(generation / "fixture-path-map.json", {"original": str(BASE), "isolated": str(fixture),
                                                   "input_sha256": baseline})
        save(generation / "proxy-sha256.json", {"path": str(proxy), "sha256": digest(proxy.read_bytes())})
        apps = {}
        def app(name: str) -> Path:
            if name not in apps:
                source = APP_SOURCE[name]
                path = generation / f"app-{name}"
                execute(compiler, ["build", str(fixture / "examples" / source), "-o", str(path)],
                        f"build native {name}", generation / f"build-{name}", timeout=1800)
                apps[name] = path
            return apps[name]
        for runner in runners:
            if runner == "fenced_smoke.py":
                # Invoked by real_etcd_faults.py inside its OWN disposable 3-node cluster.
                continue
            path = fixture / runner
            if not path.is_file():
                raise RuntimeError(f"missing frozen native runner: {runner}")
            receipt = generation / runner.removesuffix(".py")
            receipt.mkdir()
            if runner == "real_etcd_faults.py":
                args = [str(app("fenced-inventory")), "--evidence", str(receipt / "fault.json"),
                        "--smoke", str(fixture / "fenced_smoke.py")]
            elif runner in POSITIONAL:
                args = [str(proxy if v == "compiler" else app(v)) for v in POSITIONAL[runner]]
            elif runner in SPECIAL:
                args = ["--compiler", str(proxy)]
            elif runner.endswith("_smoke.py") or runner == "smoke.py":
                args = ["--compiler", str(proxy), "--out", str(receipt / "output")]
            else:
                raise RuntimeError(f"unknown native runner convention: {runner}")
            temporary = receipt / "tmp"
            temporary.mkdir()
            invocations = receipt / "compiler-invocations"
            invocations.mkdir()
            result = run(runner, [sys.executable, str(path), *args], ROOT,
                         receipt / "process", timeout=1800,
                         env=safe_environment(CARGO_TARGET_DIR=str(receipt / "cargo-target"),
                                              RAL_CORE_SOURCE_ROOT=str(ROOT), RAL_CORE_OUTPUT_ROOT=str(generation),
                                              RAL_BOOTSTRAP_COMPILER=str(compiler),
                                              RAL_BOOTSTRAP_RECEIPTS=str(invocations),
                                              TMPDIR=str(temporary)))
            violations = sorted(invocations.glob("compiler-*/violation.txt"))
            if violations:
                raise RuntimeError(f"{runner}: compiler sandbox/source-binding violation; see {violations}")
            if runner not in ("real_etcd_faults.py", "durable_smoke.py", "stream_measure.py") and not list(
                invocations.glob("compiler-*/process/command.json")
            ):
                raise RuntimeError(f"{runner}: native runner did not invoke the restricted compiler")
            must_succeed(result)
            if runner == "real_etcd_faults.py":
                fault = json.loads((receipt / "fault.json").read_text())
                if fault.get("status") != "passed_narrow_real_etcd_fault_scenarios" or not any(
                    row.get("label") == "coordinator native three-voter smoke (includes restore and stale token)"
                    for row in fault.get("records", [])):
                    raise RuntimeError("disposable real-etcd native and fenced smoke evidence missing")


def proof_runner(out: Path) -> None:
    temporary = out / "proof-tmp"
    temporary.mkdir()
    result = run("frozen Lean/model proof contract",
                 [sys.executable, str(BASE / "proofs/check.py"), "--output", str(out / "proofs")],
                 ROOT, out / "proof-process", timeout=1800,
                 env=safe_environment(TMPDIR=str(temporary)))
    must_succeed(result)
    manifest = json.loads((out / "proofs/manifest.json").read_text())
    if manifest.get("status") != "passed" or manifest.get("errors") or not manifest.get("axiom_reports"):
        raise RuntimeError("frozen proof runner did not discharge required obligations")


def toolchain_fingerprints(out: Path) -> dict:
    versions = {"cargo": ["--version"], "rustc": ["-vV"],
                "z3": ["-version"], "python3": ["--version"]}
    found = {}
    for name, flags in versions.items():
        executable = shutil.which(name)
        if executable is None:
            raise RuntimeError(f"missing required compiler tool: {name}")
        program = Path(executable).resolve()
        result = run(f"identify {name}", [executable, *flags], ROOT, out / name, timeout=30)
        must_succeed(result)
        found[name] = {"path": str(program), "sha256": digest(program.read_bytes()),
                       "version_sha256": result["stdout_sha256"],
                       "version_stderr_sha256": result["stderr_sha256"]}
    rustup = shutil.which("rustup")
    if rustup:
        for name in ("rustc", "cargo", "rustdoc"):
            receipt = out / f"rustup-which-{name}"
            result = run(f"resolve installed {name}", [rustup, "which", name], ROOT, receipt, timeout=30)
            must_succeed(result)
            path = Path((receipt / "stdout").read_text().strip())
            if not path.is_absolute() or not path.is_file():
                raise RuntimeError(f"rustup did not identify installed {name} binary")
            found[f"installed-{name}"] = {"path": str(path.resolve()), "sha256": digest(path.read_bytes())}
    return found


def main() -> int:
    SELF.mkdir(parents=True, exist_ok=True)
    run_dir = SELF / f"run-{time.time_ns()}-{os.getpid()}"
    run_dir.mkdir(exist_ok=False)
    manifest = {"status": "failed", "run_dir": str(run_dir), "errors": []}
    save(run_dir / "manifest.json", manifest)
    try:
        baseline_bytes = (SELF / "baseline.json").read_bytes()
        if digest(baseline_bytes) != BASELINE_MANIFEST_SHA256:
            raise RuntimeError("frozen baseline manifest itself differs from the approved SHA256")
        baseline = check_baseline(json.loads(baseline_bytes))
        regression_temp = run_dir / "regression-tmp"
        regression_temp.mkdir()
        must_succeed(run("evaluator tamper/missing/delegation regressions",
                         [sys.executable, "-m", "unittest", "discover", "-s",
                          "bootstrap_support/tests", "-v"], ROOT,
                         run_dir / "evaluator-regressions", timeout=180,
                         env=safe_environment(TMPDIR=str(regression_temp))))
        closure = source_closure()
        save(run_dir / "source-closure-sha256.json", closure)
        seed = ROOT / "target/debug/ralc"
        oracle = SELF / "seed-target/debug/ralc"
        if not oracle.is_file():
            raise RuntimeError(f"frozen R8 oracle executable missing: {oracle}")
        tools = toolchain_fingerprints(run_dir / "toolchain-before")
        save(run_dir / "toolchain-before.json", tools)
        seed_temp = run_dir / "seed-tmp"
        seed_temp.mkdir()
        seed_env = safe_environment(TMPDIR=str(seed_temp))
        must_succeed(run("build updated Rust bootstrap seed",
                         ["cargo", "build", "--locked", "-p", "ralc"], ROOT,
                         run_dir / "seed-build", timeout=1800, env=seed_env))
        host_pin, host_source = ROOT / "compiler/host-abi.json", ROOT / "src/core/host.rs"
        if not host_pin.is_file() or not host_source.is_file():
            raise RuntimeError("missing approved host ABI source or SHA256 pin")
        identities = {"seed_sha256": digest(seed.read_bytes()), "oracle_sha256": digest(oracle.read_bytes()),
                      "host_pin_sha256": digest(host_pin.read_bytes()),
                      "host_source_sha256": digest(host_source.read_bytes()),
                      "evaluator_python_sha256": digest(Path(sys.executable).read_bytes()),
                      "baseline_manifest_sha256": digest((SELF / "baseline.json").read_bytes())}
        save(run_dir / "toolchain.json", identities)
        compilers = run_bootstrap(seed, closure, run_dir)
        run_corpus(compilers, run_dir, baseline, closure)
        native_runners(compilers, run_dir, baseline)
        proof_runner(run_dir)
        if toolchain_fingerprints(run_dir / "toolchain-after") != tools:
            raise RuntimeError("compiler toolchain changed between bootstrap generations")
        if check_baseline(json.loads((SELF / "baseline.json").read_text())) != baseline:
            raise RuntimeError("frozen baseline changed during bootstrap")
        if source_closure() != closure or digest(oracle.read_bytes()) != identities["oracle_sha256"] or \
                digest(seed.read_bytes()) != identities["seed_sha256"] or \
                digest(host_pin.read_bytes()) != identities["host_pin_sha256"] or \
                digest(host_source.read_bytes()) != identities["host_source_sha256"] or \
                digest(Path(sys.executable).read_bytes()) != identities["evaluator_python_sha256"] or \
                digest((SELF / "baseline.json").read_bytes()) != identities["baseline_manifest_sha256"]:
            raise RuntimeError("compiler source/host closure, toolchain identity or oracle changed during bootstrap")
        manifest["status"] = "passed"
    except BaseException as exc:
        manifest["errors"].append(f"{type(exc).__name__}: {exc}")
        (run_dir / "exception.txt").write_text(traceback.format_exc())
    finally:
        save(run_dir / "manifest.json", manifest)
        print(f"bootstrap {manifest['status']}: {run_dir / 'manifest.json'}", file=sys.stderr)
        for error in manifest["errors"]:
            print(error, file=sys.stderr)
    return 0 if manifest["status"] == "passed" else 1


if __name__ == "__main__":
    raise SystemExit(main())
