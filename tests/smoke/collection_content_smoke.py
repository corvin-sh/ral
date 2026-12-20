#!/usr/bin/env python3
"""Build source collection-content scenario; exercise distinct native entries and SMT refusals.

python3 tests/smoke/collection_content_smoke.py --compiler target/debug/ralc --out NEW_DIRECTORY
The output directory must not exist and retains the native/compiler receipts.
"""
import argparse
import json
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[2]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compiler", type=Path, default=ROOT / "target/debug/ralc")
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    compiler = args.compiler.resolve(strict=True)
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    receipts = []

    def run(label, command, expected_success):
        result = subprocess.run(list(map(str, command)), capture_output=True,
                                text=True, timeout=300)
        (out / f"{label}.stdout").write_text(result.stdout)
        (out / f"{label}.stderr").write_text(result.stderr)
        receipts.append({"step": label, "command": list(map(str, command)),
                         "status": result.returncode, "stdout": result.stdout,
                         "stderr": result.stderr})
        (out / "result.json").write_text(json.dumps({"passed": False,
                                                       "receipts": receipts}, indent=2) + "\n")
        assert (result.returncode == 0) == expected_success, (label, result)
        return result

    binary = out / "collection-content"
    run("build", [compiler, "build", ROOT / "examples/collection-content.ral", "-o", binary], True)
    expected = {
        "SumLeft": 4,
        "SumRight": 3,
        "FoundLow": [1, 2],
        "FoundHigh": [1, 4],
        "FoundOther": [1, 3],
    }
    for name, actual in expected.items():
        result = run("native-" + name, [binary, "evaluate", name], True)
        assert json.loads(result.stdout) == actual, (name, result.stdout)

    rejected = (
        "collections/content-wrong-post.ral",
        "collections/content-wrong-lookup.ral",
        "collections/content-overflow-intermediate.ral",
        "collections/content-symbolic-prefix.ral",
        "collections/content-key-collision.ral",
        "ownership/content-double-move.ral",
    )
    for filename in rejected:
        result = run("reject-" + filename.removesuffix(".ral").replace("/", "-"),
                     [compiler, "check", ROOT / "examples/rejected" / filename], False)
    (out / "result.json").write_text(json.dumps({"passed": True,
                                                   "receipts": receipts}, indent=2) + "\n")
    print(json.dumps({"passed": True, "result": str(out / "result.json")}))


if __name__ == "__main__":
    main()
