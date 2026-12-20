"""Frozen Rust internal-test inventory and RAL native selftest receipt validation."""
from __future__ import annotations

import json
from pathlib import Path
import re


AST_TESTS = {"direct_ast_cannot_bypass_ownership_field_validation",
             "malformed_ast_identifiers_cannot_bypass_parser_validation",
             "direct_ast_sum_binders_cannot_bypass_identifier_rules"}


def inventory(baseline: Path) -> set[str]:
    expected = {f"verify::tests::{name}" for name in AST_TESTS}
    for module in ("parser", "lowering_validation", "scalar_certificate", "semantics"):
        source = (baseline / "src" / f"{module}.rs").read_text(encoding="utf-8")
        names = re.findall(r"#\[test\]\s*fn\s+(\w+)\s*\(", source)
        if not names:
            raise RuntimeError(f"missing original Rust internal cases: {module}")
        expected.update(f"{module}::tests::{name}" for name in names)
    return expected


def validate_driver(stdout: bytes, expected: set[str]) -> dict:
    try:
        rows = [json.loads(line) for line in stdout.decode("utf-8").splitlines()]
    except (UnicodeError, ValueError) as exc:
        raise RuntimeError(f"RAL internal driver has invalid JSONL: {exc}") from exc
    if len(rows) != len(expected) + 1:
        raise RuntimeError(f"RAL internal driver missed original tests: expected {len(expected)} cases, got {len(rows)-1}")
    if rows[-1] != {"completed": True, "cases": len(expected)}:
        raise RuntimeError("RAL internal driver did not complete the full original-case inventory")
    seen = set()
    for record in rows[:-1]:
        if not isinstance(record, dict) or set(record) != {"case", "passed", "checks"}:
            raise RuntimeError("RAL internal driver emitted unknown/incomplete result")
        name = record["case"]
        if name not in expected or name in seen:
            raise RuntimeError(f"RAL internal driver case missing/duplicated/unknown: {name}")
        if record["passed"] is not True or type(record["checks"]) is not int or record["checks"] < 1:
            raise RuntimeError(f"RAL internal driver case did not exercise real assertions: {name}")
        if name == "verify::tests::direct_ast_sum_binders_cannot_bypass_identifier_rules" and record["checks"] < 5:
            raise RuntimeError("RAL AST binding regression omitted original forbidden binder variants")
        seen.add(name)
    if seen != expected:
        raise RuntimeError(f"RAL internal driver cases absent: {sorted(expected - seen)}")
    return {"case_count": len(expected), "cases": sorted(seen), "checks_total": sum(row["checks"] for row in rows[:-1])}
