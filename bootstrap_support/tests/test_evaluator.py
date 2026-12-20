"""Consumer-visible fail-closed evaluator regression scenarios.

Run from repository root: python3 -m unittest discover -s bootstrap_support/tests
"""
import json
from pathlib import Path
import shutil
import sys
import tempfile
import unittest
from unittest.mock import patch

import bootstrap_verify as verifier
from bootstrap_support.evidence import artifact_tree, digest, must_succeed, run, safe_environment
from bootstrap_support.corpus import validate_driver
from bootstrap_support.guards import EXPECTED_COMPILER_CARGO, audit_generated, restricted_command


class BaselineAndGenerationTests(unittest.TestCase):
    def test_missing_and_modified_frozen_corpus_are_failures(self):
        with tempfile.TemporaryDirectory() as temp:
            baseline = Path(temp)
            expected = {}
            for n in range(101):
                file = baseline / f"examples/case-{n}.ral"
                file.parent.mkdir(exist_ok=True)
                file.write_text("table Valid {}")
                expected[file.relative_to(baseline).as_posix()] = digest(file.read_bytes())
            manifest = {"baseline": "baseline-r8", "baseline_sha256": expected,
                        "success_command": "cargo test --workspace --locked && python3 bootstrap_verify.py"}
            with patch.object(verifier, "BASE", baseline):
                self.assertEqual(verifier.check_baseline(manifest), expected)
                (baseline / "examples/case-5.ral").write_text("table Different {}")
                with self.assertRaises(RuntimeError):
                    verifier.check_baseline(manifest)
                (baseline / "examples/case-5.ral").unlink()
                with self.assertRaises(RuntimeError):
                    verifier.check_baseline(manifest)

    def test_generated_stage_tampering_is_detected(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            first, second = root / "C1.build", root / "C2.build"
            for build in (first, second):
                (build / "src").mkdir(parents=True)
                (build / "source.ral").write_text("module compiler;")
                (build / "src/main.rs").write_text('fn main() { println!("RAL"); }')
            self.assertEqual(artifact_tree(first), artifact_tree(second))
            (second / "src/main.rs").write_text('fn main() { println!("delegated"); }')
            self.assertNotEqual(artifact_tree(first), artifact_tree(second))
            (second / "src/main.rs").unlink()
            with self.assertRaises(RuntimeError):
                artifact_tree(second)

    def test_declared_host_and_generated_closure_rejects_hidden_imports(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp).resolve()
            (root / "src/core").mkdir(parents=True)
            (root / "compiler").mkdir()
            build = root / "C1.build"
            (build / "src").mkdir(parents=True)
            (root / "src/core/host.rs").write_text("pub fn read_only() {}")
            (build / "src/host.rs").write_bytes((root / "src/core/host.rs").read_bytes())
            (build / "src/main.rs").write_text("mod host; fn main() { host::read_only() }")
            (build / "Cargo.toml").write_text(EXPECTED_COMPILER_CARGO)
            (root / "compiler/ralc.ral").write_bytes(b"module compiler;")
            producer = root / "seed"
            producer.write_bytes(b"seed")
            source = digest((root / "compiler/ralc.ral").read_bytes())
            host_hash = digest((root / "src/core/host.rs").read_bytes())
            (root / "compiler/host-abi.json").write_text(json.dumps({
                "host_source": "src/core/host.rs", "sha256": host_hash}))
            receipt = build / "compiler-closure.json"
            record = {"source_sha256": source, "sources": {str(root / "compiler/ralc.ral"): source},
                      "generated": {"src/main.rs": digest((build / "src/main.rs").read_bytes()),
                                    "src/host.rs": host_hash},
                      "host_source_sha256": host_hash, "compiler_stage": "ral",
                      "native_dependencies": {"libc": "0.2.191", "ring": "0.17.14"},
                      "producer_kind": "rust-bootstrap-seed", "producer_executable": str(producer),
                      "producer_sha256": digest(producer.read_bytes())}
            receipt.write_text(json.dumps(record))
            (build / "core-source-closure.json").write_text(json.dumps(record["sources"]))
            inputs = {"compiler/ralc.ral": source}
            self.assertEqual(audit_generated(build, receipt, inputs, root / "compiler/host-abi.json",
                                             producer, 1)["host_source_sha256"], host_hash)
            (build / "src/hidden.rs").write_text("pub fn native_delegate() {}")
            with self.assertRaises(RuntimeError):
                audit_generated(build, receipt, inputs, root / "compiler/host-abi.json", producer, 1)
            (build / "src/hidden.rs").unlink()
            (build / "src/host.rs").write_text("pub fn unsafe_helper() {}")
            with self.assertRaises(RuntimeError):
                audit_generated(build, receipt, inputs, root / "compiler/host-abi.json", producer, 1)

    def test_missing_or_fake_internal_regressions_are_rejected(self):
        expected = {"parser::tests::precedence_and_left_associativity",
                    "verify::tests::direct_ast_sum_binders_cannot_bypass_identifier_rules"}
        actual = [{"case": "parser::tests::precedence_and_left_associativity",
                   "passed": True, "checks": 2},
                  {"case": "verify::tests::direct_ast_sum_binders_cannot_bypass_identifier_rules",
                   "passed": True, "checks": 5}]
        serial = lambda rows: ("\n".join(json.dumps(row) for row in rows) + "\n").encode()
        self.assertEqual(validate_driver(serial(actual + [{"completed": True, "cases": 2}]), expected)["case_count"], 2)
        with self.assertRaises(RuntimeError):
            validate_driver(serial(actual[:1] + [{"completed": True, "cases": 2}]), expected)
        with self.assertRaises(RuntimeError):
            validate_driver(serial([actual[0], dict(actual[1], checks=1),
                                    {"completed": True, "cases": 2}]), expected)

    def test_failed_and_timed_out_commands_retain_partial_streams(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp).resolve()
            script = "import sys,time; print('partial', flush=True); print('diagnostic', file=sys.stderr, flush=True); "
            failed = run("failed compiler", [sys.executable, "-c", script + "sys.exit(7)"],
                         root, root / "failed", timeout=10)
            self.assertEqual((failed["status"], failed["returncode"]), ("exited", 7))
            self.assertEqual((root / "failed/stdout").read_bytes(), b"partial\n")
            self.assertEqual((root / "failed/stderr").read_bytes(), b"diagnostic\n")
            timed = run("timed-out compiler", [sys.executable, "-c", script + "time.sleep(30)"],
                        root, root / "timed", timeout=1)
            self.assertEqual(timed["status"], "timeout")
            self.assertEqual((root / "timed/stdout").read_bytes(), b"partial\n")
            self.assertEqual((root / "timed/stderr").read_bytes(), b"diagnostic\n")


@unittest.skipUnless(sys.platform == "darwin" and shutil.which("sandbox-exec"),
                     "OS executable allowlist requires macOS sandbox-exec")
class CompilerDelegationTests(unittest.TestCase):
    def test_allowed_compiler_execution_and_hidden_child_rejection(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            compiler = Path(sys.executable)
            success = restricted_command(compiler, ["-c", "print('allowed')"], root / "allowlist-ok")
            result = run("allowed compiler", success, root, root / "allowed-process", timeout=20)
            must_succeed(result)
            self.assertEqual((root / "allowed-process/stdout").read_text(), "allowed\n")
            hidden = restricted_command(compiler, ["-c", "import subprocess; subprocess.run(['/bin/echo','hidden'], check=True)"],
                                        root / "allowlist-hidden")
            blocked = run("hidden compiler delegation", hidden, root, root / "hidden-process", timeout=20)
            self.assertEqual(blocked["status"], "exited")
            self.assertNotEqual(blocked["returncode"], 0)
            self.assertNotIn(b"hidden\n", (root / "hidden-process/stdout").read_bytes())

    def test_native_runner_compiler_proxy_preserves_result_and_blocks_delegate(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp).resolve()
            proxy = Path(verifier.ROOT / "bootstrap_support/compiler_proxy.py")
            invocations = root / "invocations"
            invocations.mkdir()
            environment = safe_environment(RAL_BOOTSTRAP_COMPILER=sys.executable,
                                           RAL_BOOTSTRAP_RECEIPTS=str(invocations),
                                           RAL_CORE_SOURCE_ROOT=str(root), RAL_CORE_OUTPUT_ROOT=str(root),
                                           TMPDIR=str(root))
            accepted = run("proxied compiler", [str(proxy), "-c", "print('same bytes')"],
                           root, root / "proxy-accept", env=environment, timeout=20)
            must_succeed(accepted)
            self.assertEqual((root / "proxy-accept/stdout").read_bytes(), b"same bytes\n")
            hidden = run("proxied hidden delegate",
                         [str(proxy), "-c", "import subprocess; subprocess.run(['/bin/echo','hidden'], check=True)"],
                         root, root / "proxy-deny", env=environment, timeout=20)
            self.assertNotEqual(hidden["returncode"], 0)
            self.assertEqual(len(list(invocations.glob("compiler-*/process/command.json"))), 2)


if __name__ == "__main__":
    unittest.main()
