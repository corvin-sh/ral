"""Generated pure-function certificate, native calls, and tampered-unit rejection.

python3 tests/smoke/scalar_calls_smoke.py --compiler target/debug/ralc --out NEW_DIRECTORY
The output directory is unique and retained, including every checker refusal.
"""
import argparse
import hashlib
import json
from pathlib import Path
import selectors
import shutil
import sqlite3
import subprocess
import urllib.error
import urllib.request

ROOT = Path(__file__).resolve().parents[2]
SOURCE = ROOT / "examples/scalar-calls.ral"
INPUTS = ("source.ral", "validated-main.rs", "scalar-certificate.lean",
          "ScalarLowering.lean", "lean-toolchain", "certify.py")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compiler", type=Path, default=ROOT / "target/debug/ralc")
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    compiler = args.compiler.resolve(strict=True)
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    binary = out / "ledger"
    db = out / "ledger.sqlite"
    receipts = []

    def run(label, command, expect=0):
        result = subprocess.run(list(map(str, command)), capture_output=True,
                                text=True, timeout=300)
        (out / f"{label}.stdout").write_text(result.stdout)
        (out / f"{label}.stderr").write_text(result.stderr)
        receipts.append({"step": label, "command": list(map(str, command)),
                         "exit": result.returncode})
        if expect == 0:
            assert result.returncode == 0, (label, result.stderr)
        else:
            assert result.returncode != 0, (label, result.stdout, result.stderr)
        return result

    run("build", [compiler, "build", SOURCE, "-o", binary, "--certify-scalar"])
    build = binary.with_name(binary.name + ".build")
    certificate = build / "scalar-certificate-proof" / "manifest.json"
    manifest = json.loads(certificate.read_text())
    assert manifest["status"] == "passed", manifest
    assert manifest["inputs"]["source.ral"]["sha256"] == hashlib.sha256(SOURCE.read_bytes()).hexdigest()
    assert manifest["inputs"]["validated-main.rs"]["sha256"] == hashlib.sha256(
        (build / "src/main.rs").read_bytes()).hexdigest()

    run("init", [binary, "init", db])
    log = (out / "server.stderr").open("w")
    process = subprocess.Popen([str(binary), "serve", str(db), "127.0.0.1:0"],
                               stdout=subprocess.PIPE, stderr=log, text=True)
    try:
        with selectors.DefaultSelector() as selector:
            selector.register(process.stdout, selectors.EVENT_READ)
            assert selector.select(15), "server did not publish listening address"
            address = process.stdout.readline().strip()
        assert address.startswith("127.0.0.1:"), address
        base = "http://" + address

        def http(method, path, body):
            request = urllib.request.Request(base + path, data=json.dumps(body).encode(),
                                             headers={"Content-Type": "application/json"},
                                             method=method)
            try:
                response = urllib.request.urlopen(request, timeout=20)
            except urllib.error.HTTPError as error:
                response = error
            with response:
                result = (response.status, json.loads(response.read()))
            receipts.append({"step": "native", "method": method, "path": path,
                             "input": body, "status": result[0], "output": result[1]})
            (out / "result.json").write_text(json.dumps({
                "passed": False, "receipts": receipts,
            }, indent=2) + "\n")
            return result

        assert http("POST", "/Ledger/1", {"value": 3, "mirror": 1, "enabled": True}) == (
            201, {"id": 1, "value": 3, "mirror": 1, "enabled": True})
        assert http("POST", "/Ledger/1/bump", {"delta": 2, "flag": True}) == (
            200, {"id": 1, "value": 5, "mirror": 3, "enabled": True})
        assert http("POST", "/Ledger/1/bump", {"delta": 2, "flag": False})[0] == 409
        assert http("POST", "/Ledger/1/bump", {"delta": 996, "flag": True})[0] == 409
        with sqlite3.connect(db) as connection:
            assert connection.execute("SELECT value, mirror, enabled FROM Ledger WHERE id=1").fetchone() == (5, 3, 1)
    finally:
        if process.poll() is None:
            process.terminate()
        process.wait(timeout=10)
        log.close()

    # Each mutation is made on a fresh frozen proof snapshot; checker itself
    # must reject changed native Rust bytes, not merely a helper string test.
    emitted = (build / "validated-main.rs").read_text()
    mutations = (
        ("function-body", "let result: i64 = std::ops::Add::add(a0, a1);",
         "let result: i64 = std::ops::Sub::sub(a0, a1);"),
        ("argument-order", "f1(a0, a1)", "f1(a1, a0)"),
        ("argument-slot", "f1(a0, a1)", "f1(a0, a0)"),
        ("ignored-failing-argument", "f2(row[0], std::ops::Add::add(row[0], args[0]))",
         "f2(row[0], (0i64))"),
    )
    for label, original, altered in mutations:
        assert original in emitted, (label, "expected generated Rust expression absent")
        snapshot = out / ("tampered-" + label)
        snapshot.mkdir()
        for name in INPUTS:
            shutil.copyfile(build / name, snapshot / name)
        changed = emitted.replace(original, altered, 1)
        assert changed != emitted
        (snapshot / "validated-main.rs").write_text(changed)
        src = snapshot / "src"
        src.mkdir()
        (src / "main.rs").write_text(changed)
        run("reject-" + label, ["python3", snapshot / "certify.py", "--build-dir", snapshot], expect=1)
        refused = json.loads((snapshot / "scalar-certificate-proof/manifest.json").read_text())
        assert refused["status"] == "failed", label
    (out / "result.json").write_text(json.dumps({
        "passed": True, "certificate": str(certificate),
        "scope": "Generated native pure-call behavior plus checker tamper rejection; rustc, Z3, runtime/SQLite remain trusted; no native refinement proof",
        "receipts": receipts,
    }, indent=2) + "\n")
    print(json.dumps({"passed": True, "result": str(out / "result.json")}))


if __name__ == "__main__":
    main()
