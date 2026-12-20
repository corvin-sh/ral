"""Auditable host-closure checks and observable compiler child-exec restrictions.

This is a bounded runtime restriction plus source inspection, NOT a proof that the
RAL compiler implements a correct parser, solver, or Rust backend. A compromised
trusted Rust backend/rustc/OS remains outside the boundary.
"""
from __future__ import annotations

import hashlib
import os
import json
from pathlib import Path
import shutil
import sys

from .evidence import run

COMPILER_GRANTS = "cargo,z3,proof-certify"

EXPECTED_COMPILER_CARGO = (
    '[package]\nname = "ral-core-app"\nversion = "0.1.0"\nedition = "2021"\n'
    '\n[workspace]\n\n[dependencies]\nlibc = "=0.2.191"\nring = "=0.17.14"\n'
    '\n[profile.release]\noverflow-checks = true\n'
)


def audit_generated(build_dir: Path, declaration: Path, source_files: dict[str, str],
                    host_pin: Path, producer: Path, generation: int,
                    entry: str = "compiler/ralc.ral") -> dict:
    """Verify independently pinned input and generated Rust/primitive-host closure.

    The parent writes the receipt after materializing src/main.rs and src/host.rs;
    this verifier checks hashes against bytes, including the approved host pin.
    A declaration is evidence of *which* source ran, not a semantic RAL refinement
    proof: the generated Rust/compiler bodies still require review and testing.
    """
    if not declaration.is_file() or not host_pin.is_file():
        raise RuntimeError("missing compiler source/host ABI closure declaration")
    manifest = json.loads(declaration.read_text(encoding="utf-8"))
    pin = json.loads(host_pin.read_text(encoding="utf-8"))
    required = {"source_sha256", "sources", "generated", "host_source_sha256", "compiler_stage",
                "producer_kind", "producer_executable", "producer_sha256", "native_dependencies"}
    if not required <= set(manifest) or set(pin) != {"host_source", "sha256"}:
        raise RuntimeError("host/compiler source closure declaration schema mismatch")
    if manifest["compiler_stage"] != "ral" or manifest["source_sha256"] != source_files[entry]:
        raise RuntimeError("compiler stage/source binding not declared as RAL")
    expected_kind = "rust-bootstrap-seed" if generation == 1 else "ral-self-hosted"
    if manifest["producer_kind"] != expected_kind or \
            Path(manifest["producer_executable"]).resolve() != producer.resolve() or \
            manifest["producer_sha256"] != hashlib.sha256(producer.read_bytes()).hexdigest():
        raise RuntimeError(f"C{generation} was not produced by the expected compiler generation")
    if manifest["native_dependencies"] != {"libc": "0.2.191", "ring": "0.17.14"}:
        raise RuntimeError("generated compiler native dependency closure changed")
    root = host_pin.parent.parent
    declared_sources = manifest["sources"]
    if not isinstance(declared_sources, dict) or not declared_sources:
        raise RuntimeError("compiler RAL module import closure absent")
    import_receipt = build_dir / "core-source-closure.json"
    if not import_receipt.is_file() or json.loads(import_receipt.read_text(encoding="utf-8")) != declared_sources:
        raise RuntimeError("compiler module import receipt missing or differs from generation closure")
    seen_sources = {}
    for absolute, sha in declared_sources.items():
        path = Path(absolute)
        if not path.is_absolute() or path.is_symlink() or not path.is_file() or \
                path.resolve() != path or not path.is_relative_to(root):
            raise RuntimeError(f"undeclared/out-of-root RAL module import: {absolute}")
        relative = path.relative_to(root).as_posix()
        if relative not in source_files or hashlib.sha256(path.read_bytes()).hexdigest() != sha or \
                source_files[relative] != sha:
            raise RuntimeError(f"RAL source module identity mismatch: {absolute}")
        seen_sources[relative] = sha
    if seen_sources.get(entry) != manifest["source_sha256"]:
        raise RuntimeError("RAL entrypoint absent from complete module import closure")
    relative_host = Path(pin["host_source"])
    if relative_host.as_posix() != "src/core/host.rs":
        raise RuntimeError("unapproved primitive host source path")
    host = host_pin.parent.parent / relative_host
    if not host.is_file() or not isinstance(pin["sha256"], str) or len(pin["sha256"]) != 64:
        raise RuntimeError("missing or invalid primitive host source digest")
    host_sha = hashlib.sha256(host.read_bytes()).hexdigest()
    if host_sha != pin["sha256"] or host_sha != manifest["host_source_sha256"]:
        raise RuntimeError("host ABI identity differs from approved source pin")
    declared = manifest["generated"]
    if not isinstance(declared, dict) or set(declared) != {"src/main.rs", "src/host.rs"}:
        raise RuntimeError("generated compiler/main and primitive host must be the only Rust source modules")
    seen = {}
    for relative, expected in declared.items():
        path = Path(relative)
        if path.is_absolute() or ".." in path.parts or path.suffix != ".rs":
            raise RuntimeError(f"unsafe declared Rust source path: {relative}")
        content = (build_dir / path).read_bytes()
        actual = hashlib.sha256(content).hexdigest()
        if expected != actual:
            raise RuntimeError(f"generated source hash mismatch: {relative}")
        seen[relative] = actual
    if seen["src/host.rs"] != host_sha:
        raise RuntimeError("generated host differs from pinned primitive host")
    actual_sources = {p.relative_to(build_dir).as_posix() for directory in ("src", "runtime/src")
                      for p in (build_dir / directory).rglob("*.rs")}
    if actual_sources != set(declared):
        raise RuntimeError(f"incomplete generated source/host import closure: missing={sorted(actual_sources - set(declared))}, excess={sorted(set(declared) - actual_sources)}")
    if any((build_dir / path).exists() for path in ("build.rs", "runtime/build.rs",
                                                    "runtime/Cargo.toml", "src/lib.rs")):
        raise RuntimeError("undeclared native build script, runtime or compiler library")
    cargo = build_dir / "Cargo.toml"
    if not cargo.is_file() or cargo.read_text(encoding="utf-8") != EXPECTED_COMPILER_CARGO:
        raise RuntimeError("generated Rust backend manifest is not the pinned host-adapter compiler manifest")
    return {"declaration": str(declaration), "host_pin": str(host_pin),
            "source_sha256": manifest["source_sha256"], "sources": seen_sources,
            "producer_kind": manifest["producer_kind"], "producer_sha256": manifest["producer_sha256"],
            "host_source_sha256": host_sha, "generated": seen}


def restricted_command(compiler: Path, argv: list[str], work: Path) -> list[str]:
    """Require an OS-enforced allowlist for every compiler process and descendant.

    macOS sandbox-exec's process-exec rule includes absolute native compiler paths,
    never the frozen oracle or Rust seed. Missing sandbox support is a hard error.
    Sandbox enforcement is only claimed for this command, not smoke scripts.
    """
    sandbox = shutil.which("sandbox-exec")
    if not sandbox or sys.platform != "darwin":
        raise RuntimeError("missing macOS sandbox-exec; cannot observe/restrict compiler delegation")
    work.mkdir(parents=True, exist_ok=False)
    tools = ["cargo", "rustc", "rustup", "z3", "cc", "clang", "ld", "ar", "as",
             "ranlib", "pkg-config", "xcrun"]
    if "--certify-scalar" in argv:
        tools.extend(("python3", "lean"))
    allowed = {compiler.resolve(), compiler.absolute()}
    for name in tools:
        resolved = shutil.which(name)
        if resolved:
            allowed.add(Path(resolved).resolve())
            allowed.add(Path(resolved).absolute())
    # /usr/bin compiler launchers exec the selected developer toolchain.
    # Resolve only these existing tool grants, never an executable directory.
    xcrun = shutil.which("xcrun")
    if not xcrun:
        raise RuntimeError("missing xcrun; cannot resolve trusted Apple backend tools")
    for name in ("cc", "clang", "ld", "ar", "as", "ranlib"):
        evidence = work / "apple-tools" / name
        result = run(f"resolve Apple {name}", [xcrun, "--find", name],
                     work.absolute(), evidence, timeout=30)
        if result.get("returncode") != 0:
            raise RuntimeError(f"cannot resolve Apple {name}; see {evidence}")
        native = Path((evidence / "stdout").read_text().strip())
        if not native.is_absolute() or not native.is_file():
            raise RuntimeError(f"xcrun returned no executable for {name}; see {evidence}")
        allowed.update((native.absolute(), native.resolve()))
    rustup_root = Path(os.environ.get("RUSTUP_HOME", Path.home() / ".rustup"))
    for name in ("rustc", "cargo", "rustdoc", "rust-lld", "rust-objcopy", "llvm-ar"):
        for tool in (rustup_root / "toolchains").glob(f"*/bin/{name}"):
            if tool.is_file():
                allowed.add(tool.resolve())
                allowed.add(tool.absolute())
        for tool in (rustup_root / "toolchains").glob(f"*/lib/rustlib/*/bin/{name}"):
            if tool.is_file():
                allowed.add(tool.resolve())
                allowed.add(tool.absolute())
    if "--certify-scalar" in argv:
        lean_shim = Path.home() / ".elan/bin/lean"
        if lean_shim.is_file():
            allowed.update((lean_shim.absolute(), lean_shim.resolve()))
        for lean in (Path.home() / ".elan/toolchains").glob("*/bin/lean"):
            if lean.is_file():
                allowed.update((lean.absolute(), lean.resolve()))
    # A macOS framework Python launcher execs this exact installed Mach-O.
    # Keep the allowlist literal; do not allow its directory or arbitrary Python.
    for executable in tuple(allowed):
        native = executable.resolve()
        if native.name.startswith("python") and native.parent.name == "bin" and \
                native.parent.parent.parent.name == "Versions" and \
                native.parent.parent.parent.parent.name == "Python.framework":
            application = native.parent.parent / "Resources/Python.app/Contents/MacOS/Python"
            if application.is_file():
                allowed.add(application.resolve())
                allowed.add(application.absolute())
    # Deliberately no old ralc, native compiler helper, or arbitrary executable.
    def literal(path: Path) -> str:
        return json.dumps(str(path))
    profile = '(version 1)\n(allow default)\n(deny process-exec)\n' + "\n".join(
        f'(allow process-exec (literal {literal(path)}))' for path in sorted(allowed)) + '\n'
    if argv and argv[0] == "build" and len(argv) >= 4 and argv[2] == "-o":
        # Trusted dependency build scripts (for example ring) are cargo-created
        # beneath the fresh target/build tree. This bounded exception is recorded;
        # it is NOT a proof against a malicious executable written in that tree.
        build = Path(argv[3] + ".build").resolve()
        for variant in ("debug", "release"):
            profile += f'(allow process-exec (subpath {literal(build / "target" / variant / "build")}))\n'
    (work / "sandbox.sb").write_text(profile)
    (work / "allowlisted-executables.json").write_text(json.dumps(sorted(map(str, allowed)), indent=2) + "\n")
    return [sandbox, "-f", str(work / "sandbox.sb"), str(compiler), *argv]
