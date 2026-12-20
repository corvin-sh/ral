"""Ordered scalar guards and pure contracts against native RAL and the frozen checker.

python3 tests/smoke/scalar_failures_smoke.py --compiler target/debug/ralc --out NEW_DIRECTORY
The first failed requirement is named in the Lean operational model; the HTTP
adapter intentionally redacts guard names, exposing only guard_rejected.
"""
import argparse
import hashlib
import json
from pathlib import Path
import selectors
import shutil
import sqlite3
import subprocess
import sys
import urllib.error
import urllib.request

ROOT = Path(__file__).resolve().parents[2]
SOURCE = ROOT / "examples/scalar-failures.ral"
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
    binary, db = out / "counter", out / "counter.sqlite"
    receipts = []

    def run(label, command, expect=0):
        result = subprocess.run(list(map(str, command)), capture_output=True, text=True, timeout=300)
        (out / f"{label}.stdout").write_text(result.stdout)
        (out / f"{label}.stderr").write_text(result.stderr)
        receipts.append({"step": label, "command": list(map(str, command)), "exit": result.returncode})
        assert (result.returncode == 0) == (expect == 0), (label, result.stdout, result.stderr)
        return result

    run("build", [compiler, "build", SOURCE, "-o", binary, "--certify-scalar"])
    build = binary.with_name(binary.name + ".build")
    manifest = json.loads((build / "scalar-certificate-proof/manifest.json").read_text())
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
                                             headers={"Content-Type": "application/json"}, method=method)
            try:
                response = urllib.request.urlopen(request, timeout=20)
            except urllib.error.HTTPError as error:
                response = error
            with response:
                output = response.status, json.loads(response.read())
            receipts.append({"step": "native", "method": method, "path": path,
                             "input": body, "status": output[0], "output": output[1]})
            (out / "result.json").write_text(json.dumps({"passed": False, "receipts": receipts}, indent=2) + "\n")
            return output

        assert http("POST", "/Counter/1", {"value": 0}) == (201, {"id": 1, "value": 0})
        for delta in (0, 1):
            status, value = http("POST", "/Counter/1/bump", {"delta": delta})
            assert (status, value["error"]["code"]) == (409, "guard_rejected")
        assert http("POST", "/Counter/2", {"value": 2}) == (201, {"id": 2, "value": 2})
        status, value = http("POST", "/Counter/2/bump", {"delta": 0})
        assert (status, value["error"]["code"]) == (409, "guard_rejected")
        assert http("POST", "/Counter/2/bump", {"delta": 3}) == (200, {"id": 2, "value": 5})
        assert http("POST", "/Counter/3", {"value": 1000}) == (201, {"id": 3, "value": 1000})
        status, value = http("POST", "/Counter/3/bump", {"delta": 1})
        assert (status, value["error"]["code"]) == (409, "guard_rejected")
        with sqlite3.connect(db) as connection:
            assert connection.execute("SELECT id, value FROM Counter ORDER BY id").fetchall() == (
                [(1, 0), (2, 5), (3, 1000)])
    finally:
        if process.poll() is None:
            process.terminate()
        process.wait(timeout=10)
        log.close()

    emitted = (build / "validated-main.rs").read_text()
    # All substitutions target actual callback/function statements, not
    # incidental substrings elsewhere in the generated compilation unit.
    lazy = next(line for line in emitted.splitlines() if 'return Err("lazy")' in line)
    assert " || " in lazy, "the generated lazy guard has no short-circuit"
    mutations = (
        ("first-guard", 'return Err("initialized")', 'return Err("positive")'),
        ("contract-failure", 'pure function choose precondition seed_present failed',
         'pure function choose precondition ignored_present failed'),
        ("lazy-operator", lazy, lazy.replace(" || ", " && ", 1)),
    )
    for label, original, replacement in mutations:
        assert original in emitted, (label, "expected Rust form missing")
        snapshot = out / ("tampered-" + label)
        snapshot.mkdir()
        for name in INPUTS:
            shutil.copyfile(build / name, snapshot / name)
        changed = emitted.replace(original, replacement, 1)
        (snapshot / "validated-main.rs").write_text(changed)
        (snapshot / "src").mkdir()
        (snapshot / "src/main.rs").write_text(changed)
        run("reject-" + label, [sys.executable, snapshot / "certify.py", "--build-dir", snapshot], expect=1)
        refused = json.loads((snapshot / "scalar-certificate-proof/manifest.json").read_text())
        assert refused["status"] == "failed" and not refused["runs"], refused
    (out / "result.json").write_text(json.dumps({"passed": True, "receipts": receipts,
        "scope": "ordered scalar operational errors, native guard rejection and emitted-code mutation rejection; no native panic or SQLite refinement proof"}, indent=2) + "\n")
    print(json.dumps({"passed": True, "result": str(out / "result.json")}))


if __name__ == "__main__":
    main()
