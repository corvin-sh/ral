#!/usr/bin/env python3
"""Exercise RAL stream lifetime checker on real source programs.

Usage: python3 tests/smoke/stream_ownership_smoke.py /path/to/ralc
"""
from pathlib import Path
import subprocess
import sys
import tempfile


def check(compiler, body, *, accepted=True):
    with tempfile.TemporaryDirectory() as directory:
        source = Path(directory) / "scope.ral"
        source.write_text("stream Upload[32] {\n" + body + "\n}", encoding="utf-8")
        result = subprocess.run([str(compiler), "check", str(source)], capture_output=True, text=True)
        assert (result.returncode == 0) == accepted, (body, result)


def main(compiler):
    check(compiler, "borrow transfer as view; release view; move transfer to worker; finish worker;")
    check(compiler, "move transfer to worker; cancel worker;")
    check(compiler, "close transfer;")
    check(compiler, "borrow transfer as view; move transfer to worker; finish worker;", accepted=False)
    check(compiler, "move transfer to worker; finish worker; finish worker;", accepted=False)
    check(compiler, "move transfer to worker; borrow transfer as view; finish worker;", accepted=False)
    check(compiler, "move transfer to worker; move transfer to worker; finish worker;", accepted=False)
    check(compiler, "close transfer; close transfer;", accepted=False)
    check(compiler, "borrow transfer as view; borrow transfer as view; release view; move transfer to worker; finish worker;", accepted=False)
    check(compiler, "borrow transfer as view; release view; release view; move transfer to worker; finish worker;", accepted=False)
    check(compiler, "move transfer to worker;", accepted=False)
    print("source-level stream lifetime checks passed")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("usage: python3 tests/smoke/stream_ownership_smoke.py /path/to/ralc")
    main(Path(sys.argv[1]).resolve(strict=True))
