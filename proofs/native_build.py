"""Compile independent verified programs as separate Rust units in one Cargo build."""
from contextlib import contextmanager
import fcntl
from pathlib import Path
import json
import tomllib
import time


@contextmanager
def native_build_slot(argv):
    """Serialize heavy Cargo builds, not generation or native execution.

    The lock is shared across verification processes. Waiting is reported
    separately; each build retains its original execution deadline.
    """
    if len(argv) < 2 or argv[0] != "cargo" or argv[1] != "build":
        yield 0.0
        return
    lock_path = Path(__file__).resolve().parents[1] / "verification/.native-build.lock"
    lock_path.parent.mkdir(parents=True, exist_ok=True)
    started = time.monotonic()
    with lock_path.open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        try:
            yield time.monotonic() - started
        finally:
            fcntl.flock(lock, fcntl.LOCK_UN)


def _registry_packages(lock: Path) -> dict:
    return {(p["name"], p["version"], p["source"]): p
            for p in tomllib.loads(lock.read_text())["package"] if "source" in p}


def stage_native_modules(corpus: Path, modules: list[tuple[str, str]], command,
                         require, artifact, prefix: str, *,
                         recursion_limit: int | None = None) -> list[str]:
    """Keep program bytes intact; return imports for the existing native dispatcher.

    The caller freezes this helper alongside its own sources. All generated units
    and the runtime share one Cargo build/deadline. Generated units stay at opt0;
    the common runtime retains the workspace's checked optimized profile.
    """
    manifest = (corpus / "Cargo.toml").read_text()
    imports = []
    attributes = (f'#![recursion_limit = "{recursion_limit}"]\n'
                  if recursion_limit is not None else "")
    for index, (alias, source) in enumerate(modules):
        package = f"ral-native-program-{index}"
        directory = corpus / "programs" / str(index)
        directory.mkdir(parents=True)
        package_manifest = (
            f'[package]\nname = "{package}"\nversion = "0.1.0"\n'
            'edition = "2021"\npublish = false\n\n'
            '[lib]\npath = "lib.rs"\n\n'
            '[dependencies]\nral-native-runtime = { path = "../../runtime" }\n')
        (directory / "Cargo.toml").write_text(package_manifest)
        (directory / "lib.rs").write_text(
            attributes + 'use ral_native_runtime as rt;\ninclude!('
            + json.dumps("../../" + source) + ');\n')
        artifact(directory / "Cargo.toml")
        artifact(directory / "lib.rs")
        manifest += (
            f'\n[dependencies.{package}]\npath = "programs/{index}"\n'
            f'\n[profile.dev.package."{package}"]\nopt-level = 0\n')
        imports.append(f"use {package.replace('-', '_')} as {alias};")
    (corpus / "Cargo.toml").write_text(manifest)
    artifact(corpus / "Cargo.toml")
    before = _registry_packages(corpus / "Cargo.lock")
    receipt = command(prefix + "_resolve", [
        "cargo", "update", "--offline", "--manifest-path", str(corpus / "Cargo.toml"),
        "-p", "ral-verified-native"], timeout=180)
    resolved = receipt["returncode"] == 0
    require(resolved, "native module dependency resolution failed: " + prefix)
    if not resolved:
        raise RuntimeError("native module dependency resolution failed: " + prefix)
    unchanged = before == _registry_packages(corpus / "Cargo.lock")
    require(unchanged, "native module staging changed registry dependencies: " + prefix)
    if not unchanged:
        raise RuntimeError("native module staging changed registry dependencies: " + prefix)
    artifact(corpus / "Cargo.lock")
    return imports
