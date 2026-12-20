#!/usr/bin/env python3
"""Native collection behavior and rejecting-source scenarios.

Usage: python3 tests/smoke/collections_smoke.py /path/to/ralc /path/to/bounded-collections-binary
"""
import json
from pathlib import Path
import subprocess
import sys
import tempfile

REJECT = object()


def native(binary, name, data, right=None, expected=REJECT):
    args = [str(binary), "collect", name, json.dumps(data)]
    if right is not None:
        args.append(json.dumps(right))
    result = subprocess.run(args, capture_output=True, text=True)
    if expected is REJECT:
        assert result.returncode != 0 and result.stdout == "", (args, result)
    else:
        assert result.returncode == 0, (args, result)
        assert json.loads(result.stdout) == expected, (args, result)


def rejected(ralc, source):
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "bad.ral"
        path.write_text(source, encoding="utf-8")
        result = subprocess.run([str(ralc), "check", str(path)], capture_output=True, text=True)
        assert result.returncode != 0, (source, result)


def main(ralc, binary):
    native(binary, "Add", [1, 2], expected=[1, 2, 3])
    native(binary, "Add", [1, 2, 3, 4])
    native(binary, "Remove", [1, 2, 2], expected=[1, 2])
    native(binary, "Find", [1, 2, 3], expected=1)
    native(binary, "Find", [1, 3], expected=None)
    native(binary, "Filter", [2, 1, 2], expected=[2, 2])
    native(binary, "SortAscending", [3, -1, 2], expected=[-1, 2, 3])
    native(binary, "SortDescending", [3, -1, 2], expected=[3, 2, -1])
    native(binary, "Group", [2, 1, 2], expected=[[1, 1], [2, 2]])
    native(binary, "Fold", [-2, 1], expected=-1)
    native(binary, "BigFold", [9223372036854775807, 1])
    native(binary, "Unique", [1, 2], expected=[1, 2, 3])
    native(binary, "Unique", [1, 1])
    native(binary, "UniqueRemove", [1, 2], expected=[1])
    native(binary, "MapAdd", [[1, 4]], expected=[[1, 4], [2, 9]])
    native(binary, "MapAdd", [[2, 4]], expected=[[2, 9]])
    native(binary, "MapRemove", [[2, 4], [1, 3]], expected=[[1, 3]])
    native(binary, "MapFind", [[2, 4]], expected=4)
    native(binary, "MapFilter", [[1, 3], [2, 4]], expected=[[2, 4]])
    native(binary, "MapFold", [[1, 3], [2, 4]], expected=7)
    native(binary, "Join", [[1, 7], [2, 8]], [[1, 9], [3, 9]], expected=[[1, 7, 9]])
    native(binary, "Join", [[1, 7]], [[1, 9], [1, 3]])
    native(binary, "Add", [1, "2"])
    native(binary, "Add", [101])
    native(binary, "Find", [1, 2, 3, 4, 5])
    # A bounded wire length is checked before deserialization/any Vec growth.
    native(binary, "Add", " " * 10000)
    base = "type N = Int[0, 10]; "
    rejected(ralc, base + "collection Bad: Seq[N, 0] = add(1);")
    rejected(ralc, base + "collection Bad: Seq[N, 4] = add(11);")
    rejected(ralc, base + "collection Bad: Set[N, 4] = sort(asc);")
    rejected(ralc, base + "collection Bad: Seq[N, 4] = join;")
    rejected(ralc, base + "collection Bad: Map[N, N, 4] = add(2);")
    print("native collection operations and rejecting source scenarios passed")


if __name__ == "__main__":
    if len(sys.argv) != 3:
        raise SystemExit("usage: python3 tests/smoke/collections_smoke.py /path/to/ralc /path/to/bounded-collections-binary")
    main(Path(sys.argv[1]).resolve(strict=True), Path(sys.argv[2]).resolve(strict=True))
