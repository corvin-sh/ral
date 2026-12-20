"""Native closed-enum certificate, ordinary/keyed transitions, and mutated artifact rejection.

python3 tests/smoke/scalar_enums_smoke.py --compiler target/debug/ralc --out NEW_DIRECTORY
All receipts and negative checker manifests remain under NEW_DIRECTORY.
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
SOURCE = ROOT / "examples/scalar-enums.ral"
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
    binary, db = out / "tasks", out / "tasks.sqlite"
    records = []

    def run(label, argv, expect=0):
        result = subprocess.run(list(map(str, argv)), capture_output=True, text=True, timeout=300)
        (out / f"{label}.stdout").write_text(result.stdout)
        (out / f"{label}.stderr").write_text(result.stderr)
        records.append({"step": label, "argv": list(map(str, argv)), "exit": result.returncode})
        assert (result.returncode == 0) == (expect == 0), (label, result.stdout, result.stderr)
        return result

    run("build", [compiler, "build", SOURCE, "-o", binary, "--certify-scalar"])
    build = binary.with_name(binary.name + ".build")
    manifest = json.loads((build / "scalar-certificate-proof/manifest.json").read_text())
    assert manifest["status"] == "passed", manifest
    for name, file in (("source.ral", SOURCE), ("validated-main.rs", build / "src/main.rs")):
        assert manifest["inputs"][name]["sha256"] == hashlib.sha256(file.read_bytes()).hexdigest()

    # Compiler source typing must reject the same ordinal backed by another
    # nominal enum, even though both happen to have a numeric case 0.
    wrong = out / "wrong-nominal.ral"
    wrong.write_text(SOURCE.read_text().replace("mode == Mode.Advance", "mode == Status.Open"))
    run("reject-wrong-nominal", [compiler, "check", wrong], expect=1)
    run("init", [binary, "init", db])
    log = (out / "server.stderr").open("w")
    server = subprocess.Popen([str(binary), "serve", str(db), "127.0.0.1:0"],
                              stdout=subprocess.PIPE, stderr=log, text=True)
    try:
        with selectors.DefaultSelector() as selector:
            selector.register(server.stdout, selectors.EVENT_READ)
            assert selector.select(15), "server did not announce address"
            address = server.stdout.readline().strip()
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
                status, value = response.status, json.loads(response.read())
            records.append({"step": "native", "method": method, "path": path,
                            "input": body, "status": status, "value": value})
            (out / "result.json").write_text(json.dumps({"passed": False, "records": records}, indent=2) + "\n")
            return status, value

        assert http("POST", "/Tasks/1", {"status": "Open", "count": 0, "enabled": True}) == (
            201, {"id": 1, "status": "Open", "count": 0, "enabled": True})
        assert http("POST", "/Tasks/1/tick", {"mode": "Advance"}) == (
            200, {"id": 1, "status": "Paused", "count": 1, "enabled": True})
        assert http("POST", "/Tasks/1/tick", {"mode": "Idle"}) == (
            200, {"id": 1, "status": "Paused", "count": 2, "enabled": True})
        assert http("POST", "/Tasks/1/close", {"key": "closing-1", "args": {}}) == (
            200, {"id": 1, "status": "Closed", "count": 2, "enabled": True})
        assert http("POST", "/Tasks/1/close", {"key": "closing-1", "args": {}})[0] == 200
        assert http("POST", "/Tasks/1/tick", {"mode": "Advance"})[0] == 409
        assert http("POST", "/Tasks/1/reopen", {})[0] == 200
        assert http("POST", "/Tasks/1/tick", {"mode": "Advance"})[1]["status"] == "Paused"
        assert http("POST", "/Tasks/1/tick", {"mode": "Other"})[0] == 400
        with sqlite3.connect(db) as conn:
            assert conn.execute('SELECT status, count FROM Tasks WHERE id=1').fetchone() == (1, 3)
    finally:
        if server.poll() is None:
            server.terminate()
        server.wait(timeout=10)
        log.close()

    emitted = (build / "validated-main.rs").read_text()
    # Mutations are valid native Rust, alter real callback/function behavior,
    # and challenge the frozen checker on exact compiled target bytes.
    mutations = (
        ("discriminant", "(match a0 { 2i64 => 2i64,", "(match a0 { 3i64 => 2i64,"),
        ("arm-body", "0i64 => 1i64,", "0i64 => 2i64,"),
        ("arm-selection", "1i64 => 2i64,", "0i64 => 2i64,"),
        ("function-result", "let result: i64 = (match a0 {", "let result: i64 = (match 0i64 {"),
    )
    for label, original, changed in mutations:
        assert original in emitted, (label, "expected emitted enum expression absent")
        snapshot = out / ("tampered-" + label)
        snapshot.mkdir()
        for name in INPUTS:
            shutil.copyfile(build / name, snapshot / name)
        changed_source = emitted.replace(original, changed, 1)
        assert changed_source != emitted
        (snapshot / "validated-main.rs").write_text(changed_source)
        (snapshot / "src").mkdir()
        (snapshot / "src/main.rs").write_text(changed_source)
        run("reject-" + label, [sys.executable, snapshot / "certify.py", "--build-dir", snapshot], expect=1)
        refused = json.loads((snapshot / "scalar-certificate-proof/manifest.json").read_text())
        assert refused["status"] == "failed" and not refused["runs"], refused
    (out / "result.json").write_text(json.dumps({
        "passed": True, "certificate": str(build / "scalar-certificate-proof/manifest.json"),
        "scope": "closed-enum source/Rust operational certificate and native scenario; no native SQLite refinement",
        "records": records,
    }, indent=2) + "\n")
    print(json.dumps({"passed": True, "result": str(out / "result.json")}))


if __name__ == "__main__":
    main()
