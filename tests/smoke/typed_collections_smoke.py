#!/usr/bin/env python3
"""Run generated RAL pure collection functions and rejected RAL programs.

Usage: python3 tests/smoke/typed_collections_smoke.py /path/to/ralc /path/to/typed-collections-binary
The supplied binary must have been built from examples/typed-collections.ral.
"""
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]


def main(compiler, binary):
    expected = {
        "Original": [3, -1, 3],
        "Sorted": [-1, 2, 3, 3],
        "Sum": 7,
        "Found": [1, 2],
        "Unique": [-1, 2],
        "Mapped": [[1, 3], [2, 4]],
        "Lookup": [1, 4],
        "Grouped": [[-1, 1], [2, 1], [3, 2]],
        "Joined": [[2, 4, 1]],
        "Missing": [0, 0],
        "Filtered": [-1],
        "MapFiltered": [[1, 3]],
        "ParamSortOne": [3, -1],
        "ParamSortTwo": [2, -4],
        "ParamAsc": [-1, 3, 3],
        "ParamKeep": [-2],
        "ParamYes": [1],
        "ParamNo": [2],
        "ParamChoiceFilter": [2, 2],
        "ParamUnique": [2, 4],
        "ParamDistinct": [-2, 4],
        "ParamIndex": [[2, -1], [3, 5]],
        "ParamFind": [1, -1],
        "ParamMissing": [0, 0],
        "ParamFold": -1,
        "ParamGroups": [[1, 2], [2, 1]],
        "ParamSmallGroups": [[0, 2], [1, 3]],
        "ParamPairFull": [0, 1],
        "ParamPairPartial": [0, 1],
        "ParamJoin": [[2, 3, 4]],
        "ParamWide": [3] * 9,
    }
    for function, value in expected.items():
        result = subprocess.run([str(binary), "evaluate", function], text=True,
                                capture_output=True, timeout=20)
        assert result.returncode == 0, (function, result)
        assert json.loads(result.stdout) == value, (function, result.stdout)
    for filename in [
        "ownership/borrow-escape.ral",
        "ownership/use-after-move.ral",
        "ownership/double-close.ral",
        "collections/over-capacity.ral",
        "collections/duplicate-map.ral",
        "collections/fold-overflow.ral",
        "collections/join-mixed-key.ral",
        "collections/symbolic-collection.ral",
        "collections/param-nominal.ral",
        "collections/param-over-capacity.ral",
        "collections/param-join-capacity.ral",
        "collections/param-group-count.ral",
        "collections/param-fold-range.ral",
        "collections/param-duplicate.ral",
        "ownership/param-use-after-move.ral",
    ]:
        source = ROOT / "examples/rejected" / filename
        result = subprocess.run([str(compiler), "check", str(source)], text=True,
                                capture_output=True, timeout=30)
        assert result.returncode != 0, (source, result)
    print("native typed collection composition and source-level ownership rejection passed")


if __name__ == "__main__":
    if len(sys.argv) != 3:
        raise SystemExit("usage: python3 tests/smoke/typed_collections_smoke.py /path/to/ralc /path/to/typed-collections-binary")
    main(Path(sys.argv[1]).resolve(strict=True), Path(sys.argv[2]).resolve(strict=True))
