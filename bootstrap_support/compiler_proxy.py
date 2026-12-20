#!/usr/bin/env python3
"""Transparent, per-invocation compiler sandbox for existing native smoke scripts.

Not a replacement for ralc: this only restricts and retains the actual C1/C2/C3
compiler subprocess when an unchanged smoke runner accepts a compiler pathname.
"""
from pathlib import Path
import os
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from bootstrap_support.evidence import run, safe_environment
from bootstrap_support.guards import COMPILER_GRANTS, restricted_command


def main() -> int:
    receipt = None
    try:
        compiler = Path(os.environ["RAL_BOOTSTRAP_COMPILER"]).resolve(strict=True)
        root = Path(os.environ["RAL_BOOTSTRAP_RECEIPTS"]).resolve(strict=True)
        if not compiler.is_file() or not root.is_dir():
            raise RuntimeError("compiler proxy identity or evidence root missing")
        receipt = root / f"compiler-{time.time_ns()}-{os.getpid()}"
        receipt.mkdir(exist_ok=False)
        args = sys.argv[1:]
        source = Path(args[1]) if len(args) > 1 and args[0] in ("check", "build") else None
        input_sha = None
        previous = set()
        if source is not None:
            from evidence import digest
            try:
                input_sha = digest(source.read_bytes())
            except OSError:
                pass  # The real compiler must report the missing/unreadable input.
            if args[0] == "check":
                previous = set(source.parent.glob(source.name + ".check-*"))
        command = restricted_command(compiler, args, receipt / "restriction")
        environment = safe_environment(RAL_CORE_SOURCE_ROOT=os.environ["RAL_CORE_SOURCE_ROOT"],
                                       RAL_CORE_OUTPUT_ROOT=os.environ["RAL_CORE_OUTPUT_ROOT"],
                                       RAL_CORE_TOOLS=COMPILER_GRANTS,
                                       TMPDIR=os.environ["TMPDIR"],
                                       **({"RAL_RECEIPTS_DIR": str(source.resolve().parent)}
                                          if source is not None and args[0] == "check" else {}))
        result = run("native smoke compiler invocation", command, Path.cwd(), receipt / "process",
                     timeout=300, env=environment)
        sys.stdout.buffer.write((receipt / "process/stdout").read_bytes())
        sys.stderr.buffer.write((receipt / "process/stderr").read_bytes())
        sys.stdout.buffer.flush()
        sys.stderr.buffer.flush()
        if result["status"] != "exited" or not isinstance(result["returncode"], int) or result["returncode"] < 0:
            (receipt / "violation.txt").write_text(f"compiler process {result['status']}: {result['returncode']}\n")
            print(f"ralc proxy: {result['status']}; see {receipt}", file=sys.stderr)
            return 1
        if result["returncode"] == 0 and source is not None:
            if input_sha is None:
                raise RuntimeError("compiler accepted an unavailable native smoke source")
            if digest(source.read_bytes()) != input_sha:
                raise RuntimeError("source changed during native compiler invocation")
            if args[0] == "build":
                if len(args) < 4:
                    raise RuntimeError("successful compiler build omitted output argument")
                output = Path(args[3] + ".build") / "source.ral"
                if digest(output.read_bytes()) != input_sha:
                    raise RuntimeError("native compiler build omitted or changed bound source")
            else:
                paths = set(source.parent.glob(source.name + ".check-*")) - previous
                if len(paths) != 1 or digest((next(iter(paths)) / "source.ral").read_bytes()) != input_sha:
                    raise RuntimeError("native compiler check omitted or changed bound source")
        return result["returncode"] if result["returncode"] >= 0 else 128 - result["returncode"]
    except (OSError, RuntimeError, ValueError, KeyError) as exc:
        if receipt is not None:
            (receipt / "violation.txt").write_text(f"{type(exc).__name__}: {exc}\n")
        print(f"ralc proxy: {type(exc).__name__}: {exc}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
