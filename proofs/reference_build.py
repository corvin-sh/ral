"""Compile frozen Lean acceptance code, without changing its resource semantics.

This is an execution-mode optimization, not a new proof checker. Lake rechecks
and compiles the same source closure; generated C and its compiler remain part
of the reference execution's trusted toolchain. Each caller retains individual
command deadlines and compares complete native/reference observations.
"""
from pathlib import Path
import re

from bootstrap_support.evidence import digest


def compile_reference(root, output, lean, module, command, require, artifact):
    root, output = Path(root), Path(output)
    directory = output / "compiled-reference" / module.replace(".", "-")
    directory.mkdir(parents=True)
    pending, sources = [module], {}
    while pending:
        name = pending.pop()
        if name in sources:
            continue
        relative = Path(name.replace(".", "/") + ".lean")
        frozen = output / relative
        live = root / "proofs" / relative
        require(frozen.is_file(), "missing frozen reference dependency: " + name)
        data = frozen.read_bytes()
        require(live.is_file() and live.read_bytes() == data,
                "reference source mismatch: " + name)
        sources[name] = digest(data)
        destination = directory / relative
        destination.parent.mkdir(parents=True, exist_ok=True)
        destination.write_bytes(data)
        artifact(destination)
        for imports in re.findall(r"^import\s+([^\n]+)", data.decode(), re.MULTILINE):
            for dependency in imports.split():
                path = Path(dependency.replace(".", "/") + ".lean")
                if (root / "proofs" / path).is_file():
                    pending.append(dependency)

    toolchain = directory / "lean-toolchain"
    toolchain.write_bytes((root / "proofs/lean-toolchain").read_bytes())
    artifact(toolchain)
    config = directory / "lakefile.toml"
    libraries = sorted({name.split(".")[0] for name in sources})
    config.write_text('name = "ral_reference"\nversion = "0.1.0"\n' +
                      ''.join('\n[[lean_lib]]\nname = "' + name + '"\n' for name in libraries) +
                      '\n[[lean_exe]]\nname = "reference"\nroot = "' + module + '"\n')
    artifact(config)
    receipt = command(module.replace(".", "_") + "_reference_build",
                      [str(Path(lean).with_name("lake")), "-d", str(directory),
                       "build", "reference"], timeout=600)
    require(receipt["returncode"] == 0, "compiled reference build failed: " + module)
    binary = directory / ".lake/build/bin/reference"
    require(binary.is_file(), "compiled reference executable missing: " + module)
    artifact(binary)
    for name in ("reference.trace", "reference.rsp", "reference.hash"):
        path = binary.parent / name
        if path.is_file():
            artifact(path)
    return {"argv": [str(binary)], "sources": sources,
            "toolchain_sha256": digest(toolchain.read_bytes()),
            "binary_sha256": digest(binary.read_bytes()), "command": receipt,
            "scope": "same frozen Lean source compiled through C; not a native refinement proof"}
