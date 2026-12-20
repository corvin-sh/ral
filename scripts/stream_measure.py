#!/usr/bin/env python3
"""Run a built stream-transfer RAL binary, measuring native allocation/RSS.

Usage: python3 scripts/stream_measure.py /path/to/binary
No compiler/proof execution is hidden here. Builds are the integration owner's job.
"""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time


def digest(path):
    h = hashlib.sha256()
    with open(path, "rb") as source:
        for block in iter(lambda: source.read(65536), b""):
            h.update(block)
    return h.hexdigest()


def invoke(binary, *args):
    with tempfile.TemporaryFile() as stdout, tempfile.TemporaryFile() as stderr:
        started = time.perf_counter()
        process = subprocess.Popen([str(binary), "transfer", *map(str, args)],
                                   stdout=stdout, stderr=stderr)
        pid, status, usage = os.wait4(process.pid, 0)
        assert pid == process.pid
        code = os.waitstatus_to_exitcode(status)
        process.returncode = code
        stdout.seek(0)
        stderr.seek(0)
        output = stdout.read().decode("utf-8")
        error = stderr.read().decode("utf-8")
        rss = usage.ru_maxrss if sys.platform == "darwin" else usage.ru_maxrss * 1024
        return {"exit": code, "stdout": output, "stderr": error,
                "wall_seconds": time.perf_counter() - started, "peak_rss_bytes": rss}


def main(binary):
    binary = Path(binary).resolve(strict=True)
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        chunk = bytes(range(256)) * 256
        measurements = []
        for size in (65536, 16 * 1024 * 1024):
            source, target = root / f"input-{size}", root / f"output-{size}"
            with source.open("wb") as stream:
                for _ in range(size // len(chunk)):
                    stream.write(chunk)
            measured = invoke(binary, "Bulk", source, target)
            assert measured["exit"] == 0, measured
            assert digest(source) == digest(target), "native stream changed bytes"
            assert target.stat().st_size == size
            match = re.fullmatch(r"read=(\d+) accepted=(\d+) completed=true "
                                 r"owner_buffer_address_preserved=(true|false) "
                                 r"allocations=(\d+) process_peak_live_heap_bytes=(\d+)\n",
                                 measured["stdout"])
            assert match, measured
            assert int(match.group(1)) == int(match.group(2)) == size
            assert match.group(3) == "true", "owned transfer relocated its payload buffer"
            measured.update({"input_bytes": size, "owner_buffer_address_preserved": True,
                             "allocations": int(match.group(4)),
                             "peak_live_heap_bytes": int(match.group(5))})
            measurements.append(measured)
        # Neither RSS nor process-wide heap should grow with 16 MiB input.
        # The slack accounts for the runtime/thread/allocator baseline, not an
        # assertion that Rust performed zero hidden allocations or copies.
        assert measurements[1]["peak_rss_bytes"] <= measurements[0]["peak_rss_bytes"] + 8 * 1024 * 1024, measurements
        assert measurements[1]["peak_live_heap_bytes"] <= measurements[0]["peak_live_heap_bytes"] + 8 * 1024 * 1024, measurements
        assert measurements[1]["allocations"] <= measurements[0]["allocations"] + 20, measurements
        source = root / "input-16777216"
        target = root / "cancelled"
        stopped = invoke(binary, "Bulk", source, target, 32768)
        assert stopped["exit"] != 0 and "completed=true" not in stopped["stdout"], stopped
        assert target.stat().st_size == 32768, stopped
        immediate = invoke(binary, "CancelImmediately", source, root / "cancelled-immediately")
        assert immediate["exit"] != 0 and "completed=true" not in immediate["stdout"], immediate
        assert (root / "cancelled-immediately").stat().st_size == 0
        closed = invoke(binary, "CloseWithoutMove", source, root / "closed-immediately")
        assert closed["exit"] != 0 and "completed=true" not in closed["stdout"], closed
        assert (root / "closed-immediately").stat().st_size == 0
        # A disconnected native output receiver must not turn partially
        # accepted pipe bytes into an EOF/flush success receipt.
        peer = subprocess.Popen([str(binary), "transfer-stdout", "Bulk", str(source)],
                                stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        try:
            received = peer.stdout.read(32768)
            assert len(received) == 32768
            peer.stdout.close()
            code = peer.wait(timeout=30)
            error = peer.stderr.read().decode("utf-8")
            assert code != 0 and "completion not confirmed" in error, (code, error)
            accepted = re.search(r"read (\d+), accepted (\d+); completion not confirmed", error)
            assert accepted and 32768 <= int(accepted.group(2)) < 16 * 1024 * 1024, error
        finally:
            if peer.poll() is None:
                peer.kill()
                peer.wait(timeout=10)
            peer.stderr.close()
        disconnected = {"read_by_peer": len(received), "worker_error": error}
        print(json.dumps({"completed": measurements, "cancelled": stopped,
                          "disconnected": disconnected}, indent=2))


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("usage: python3 scripts/stream_measure.py /path/to/compiled-stream-binary")
    main(sys.argv[1])
