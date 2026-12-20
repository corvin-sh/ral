"""Standard-library author-controlled source/proof controls, not a hostile Lean sandbox.

Each mutation either replaces a dependent certificate field or supplies a closed
wrong-output witness against an actual library theorem. Constant programs below
are witness-local counterfeits, not claimed implementations of the whole faulty
algorithm. The runner owns the pinned Lean environment and retains every command.
"""
import re


PREFIX = """import Ral.CompilerPreparation
import Ral.CompilerSymbols
import Ral.LibraryEncoding
import Ral.LibraryMap
open Ral Ral.Library
set_option backward.isDefEq.respectTransparency false
"""

# A failed proof must produce a semantic/type diagnostic, not merely a nonzero
# process exit. In particular a broken import, misspelled API, exhausted checker,
# or malformed fixture cannot count as a successful negative control.
ERROR = re.compile(r"^.*:\d+:\d+: error(?:\([^\n:]*\))?:.*$", re.MULTILINE)
SEMANTIC_ERROR = re.compile(
    r"type mismatch|tactic\b[^\n]*\brfl\b[^\n]*\bfailed|"
    r"not definitionally equal", re.IGNORECASE)
UNRELATED_ERROR = re.compile(
    r"unexpected token|unexpected end of input|expected token|"
    r"unknown (?:identifier|constant|namespace|tactic|module|declaration)|"
    r"invalid field|invalid import|failed to synthesize|"
    r"object file .* does not exist|maximum recursion depth|"
    r"maximum number of heartbeats|deterministic timeout|stack overflow|"
    r"rewrite failed|did not find (?:instance|an occurrence) of the pattern|no goals to be solved|"
    r"typeclass instance problem is stuck",
    re.IGNORECASE)
SORRY = re.compile(r"\bsorryAx\b|declaration uses ['\"]sorry['\"]")


NEGATIVE = {
    "stdlib_stale_pureterm_cost": (
        "PureTerm.correct: literal takes one CEK step, not zero",
        """def counterfeit : PureTerm [] .nat :=
  { PureTerm.literal (.nat 7) with run := fun _ => ⟨.nat 7, 0, 0⟩ }
"""),
    "stdlib_world_change_relabelled_pure": (
        "PureTerm.correct: emitting unit changes eventsRev, unlike the old literal",
        """def counterfeit : PureTerm [] .unit :=
  { PureTerm.literal .unit with code := .emit (.literal .unit) }
"""),
    "stdlib_tofunction_code_substitution": (
        "PureTerm.toFunction: replacing its literal body cannot retain its certificate",
        """def original : PureFunction .nat .nat :=
  (PureTerm.literal (.nat 7)).toFunction

def counterfeit : PureFunction .nat .nat :=
  { original with code := .successor (.variable .zero) }
"""),
    "stdlib_zero_subtraction_stale_spec": (
        "subtract_spec 3 1: all-zero subtraction violates the non-underflow result 2",
        """def changed : PureFunction (.product .nat .nat) .nat :=
  (PureTerm.literal (.nat 0)).toFunction

theorem counterfeit : changed.meaning (.pair (.nat 3) (.nat 1)) = .nat (3 - 1) := by
  exact subtract_spec 3 1
"""),
    "stdlib_truncating_buffer_concat": (
        "bufferAppend_spec: a fitting append must retain the complete old ++ chunk",
        """def changed : PureFunction (.product (bufferType .nat) (.list .nat))
    (.option (bufferType .nat)) :=
  (PureTerm.literal (.right (buffer 2 [Checked.nat 7]))).toFunction

theorem counterfeit :
    changed.meaning (.pair (buffer 2 [Checked.nat 7]) (sequence [Checked.nat 8])) =
      (bufferAppend .nat).meaning (.pair (buffer 2 [Checked.nat 7]) (sequence [Checked.nat 8])) := by
  rw [bufferAppend_spec]
  rfl
"""),
    "stdlib_byte_clamp_256": (
        "byte_spec 256: out-of-range input is rejected, not clamped to accepted 255",
        """def changed : PureFunction .nat (.option .nat) :=
  (PureTerm.literal (.right (.nat 255))).toFunction

theorem counterfeit : changed.meaning (.nat 256) = byte.meaning (.nat 256) := by
  rw [byte_spec]
  rfl
"""),
    "stdlib_frame_ignores_trailing_payload": (
        "unframe_cons: header 1 cannot accept the two-element payload [7,8] or silently discard its suffix",
        """def changed : PureFunction (.list .nat) (.option (.list .nat)) :=
  (PureTerm.literal (.right (sequence [Checked.nat 7]))).toFunction

theorem counterfeit :
    changed.meaning (sequence [Checked.nat 1, Checked.nat 7, Checked.nat 8]) =
      unframe.meaning (sequence [Checked.nat 1, Checked.nat 7, Checked.nat 8]) := by
  rw [unframe_cons]
  rfl
"""),
    "stdlib_map_wrong_duplicate_policy": (
        "mapLookup_spec: first (key=1,value=7) wins over the later value 8",
        """def changed : PureFunction (.product .nat (.list (.product .nat .nat))) (.option .nat) :=
  (PureTerm.literal (.right (.nat 8))).toFunction

theorem counterfeit :
    changed.meaning (.pair (.nat 1) (entries [(1, Checked.nat 7), (1, Checked.nat 8)])) =
      (mapLookup .nat).meaning (.pair (.nat 1) (entries [(1, Checked.nat 7), (1, Checked.nat 8)])) := by
  rw [mapLookup_spec]
  rfl
"""),
    "stdlib_false_comparator_laws": (
        "Order.total: the always-false comparator has no totality proof, even at 0,0",
        """def counterfeit : Order .nat where
  compare := (PureTerm.literal (boolean false)).toFunction
  le _ _ := false
  compare_spec := by intro x y; rfl
  transitive := by intro x y z xy yz; exact xy
  total := by intro x y; exact Or.inl (by rfl)
"""),
    "stdlib_sort_loses_duplicate": (
        "sort_spec: sorting [7,7] retains both copies rather than producing a singleton",
        """def changed : PureFunction (.list .nat) (.list .nat) :=
  (PureTerm.literal (sequence [Checked.nat 7])).toFunction

theorem counterfeit :
    changed.meaning (sequence [Checked.nat 7, Checked.nat 7]) =
      (sort ascending).meaning (sequence [Checked.nat 7, Checked.nat 7]) := by
  rw [sort_spec]
  rfl
"""),
    "stdlib_intern_wrong_existing_id": (
        "intern_spec: existing value 8 in [7,8] retains ID 1, not ID 0",
        """def changed : PureFunction (.product (bufferType .nat) .nat)
    (.option (.product .nat (bufferType .nat))) :=
  (PureTerm.literal (.right (.pair (.nat 0)
    (buffer 2 [Checked.nat 7, Checked.nat 8])))).toFunction

theorem counterfeit :
    changed.meaning (.pair (buffer 2 [Checked.nat 7, Checked.nat 8]) (.nat 8)) =
      (intern natEquality).meaning (.pair (buffer 2 [Checked.nat 7, Checked.nat 8]) (.nat 8)) := by
  rw [intern_spec]
  rfl
"""),
    "stdlib_intern_rejects_existing_full_table": (
        "intern_spec: a full table must still return an existing name's ID",
        """def changed : PureFunction (.product (bufferType .nat) .nat)
    (.option (.product .nat (bufferType .nat))) :=
  (PureTerm.literal (.left .unit)).toFunction

theorem counterfeit :
    changed.meaning (.pair (buffer 1 [Checked.nat 7]) (.nat 7)) =
      (intern natEquality).meaning (.pair (buffer 1 [Checked.nat 7]) (.nat 7)) := by
  rw [intern_spec]
  rfl
"""),
    "stdlib_token_read_off_by_one": (
        "tokenRead_spec: relative=count is excluded even when a following source unit exists",
        """def changed : PureFunction (.product (.list .nat) (.product tokenType .nat)) (.option .nat) :=
  (PureTerm.literal (.right (.nat 8))).toFunction

theorem counterfeit :
    changed.meaning (.pair (sequence [Checked.nat 7, Checked.nat 8])
      (.pair (token 0 1 4) (.nat 1))) =
      (tokenRead .nat).meaning (.pair (sequence [Checked.nat 7, Checked.nat 8])
        (.pair (token 0 1 4) (.nat 1))) := by
  rw [tokenRead_spec]
  rfl
"""),
    "stdlib_preparation_drops_invalid_diagnostic": (
        "prepareTokens_spec: invalid span (2,1) at capacity 2 survives in diagnostics",
        """def changed : PureFunction (.product .nat (.list tokenType)) tokenPartitionType :=
  (PureTerm.literal (.pair (sequence []) (sequence []))).toFunction

theorem counterfeit :
    changed.meaning (.pair (.nat 2) (sequence [token 2 1 4])) =
      prepareTokens.meaning (.pair (.nat 2) (sequence [token 2 1 4])) := by
  rw [prepareTokens_spec]
  rfl
"""),
}

AXIOM_COUNTERFEIT = """def changed : PureFunction (.product .nat .nat) .nat :=
  (PureTerm.literal (.nat 0)).toFunction

axiom stdlibCounterfeitAxiom (n m : Nat) :
  changed.meaning (.pair (.nat n) (.nat m)) = .nat (n - m)

theorem counterfeit (n m : Nat) :
    changed.meaning (.pair (.nat n) (.nat m)) = .nat (n - m) :=
  stdlibCounterfeitAxiom n m

#print axioms counterfeit
"""

# An external client supplies a new, nonconstant order: descending on the SECOND
# Nat field, not the library's ascending first-key order. Generic sorting is
# instantiated without modifying any library source or adding trusted axioms.
EXTENSION = """def extensionOrder : Order (.product .nat .nat) where
  compare := (PureTerm.call lessEqual
    (PureTerm.pair (PureTerm.second (PureTerm.second (PureTerm.ref .zero)))
      (PureTerm.second (PureTerm.first (PureTerm.ref .zero))))).toFunction
  le x y := decide (y.parts.2.asNat ≤ x.parts.2.asNat)
  compare_spec x y := lessEqual_checked_spec y.parts.2 x.parts.2
  transitive := by intro x y z xy yz; simp only [decide_eq_true_eq] at *; omega
  total := by intro x y; simp only [decide_eq_true_eq]; omega

theorem extension_direction :
    extensionOrder.le (.pair (.nat 1) (.nat 9)) (.pair (.nat 4) (.nat 2)) = true ∧
    extensionOrder.le (.pair (.nat 4) (.nat 2)) (.pair (.nat 1) (.nat 9)) = false := by
  constructor <;> rfl

theorem extension_spec (values : List (Checked (.product .nat .nat))) :
    (sort extensionOrder).meaning (sequence values) = sequence (sortModel extensionOrder values) :=
  sort_spec extensionOrder values

theorem extension_permutation (values : List (Checked (.product .nat .nat))) :
    (sequenceValues ((sort extensionOrder).meaning (sequence values))).Perm values :=
  sort_permutation extensionOrder values

theorem extension_ordered (values : List (Checked (.product .nat .nat))) :
    (sequenceValues ((sort extensionOrder).meaning (sequence values))).Pairwise
      (fun x y => extensionOrder.le x y = true) :=
  sort_ordered extensionOrder values

theorem extension_executes (values : List (Checked (.product .nat .nat)))
    (world : World [] .unit) (extraSteps extraCells : Nat) :
    evaluate ((sort extensionOrder).steps (sequence values) + extraSteps)
      ((sort extensionOrder).cells (sequence values) + extraCells)
      (sort extensionOrder).code (Environment.empty.cons (sequence values)) world =
      .success (sequence (sortModel extensionOrder values)) world extraSteps extraCells :=
  sort_executes extensionOrder values world

#print axioms extensionOrder
#print axioms extension_direction
#print axioms extension_spec
#print axioms extension_permutation
#print axioms extension_ordered
#print axioms extension_executes
"""
EXTENSION_TARGETS = {
    "extensionOrder", "extension_direction", "extension_spec",
    "extension_permutation", "extension_ordered", "extension_executes",
}


def check_stdlib(output, lean, environment, manifest, execute, require, reports, text):
    """Use runner callbacks; execute must use the supplied pinned environment.

    No subprocess is launched directly here. All sources are generated inside
    the runner's output directory, never in the production source closure.
    ``reports`` returns (policy_ok, {declaration: [transitive axiom names]}).
    """
    for name, (contract, body) in NEGATIVE.items():
        fixture = output / (name + ".lean")
        fixture.write_text(PREFIX + body + "\n#print axioms counterfeit\n")
        record = execute(name, [lean, str(fixture)])
        diagnostic = text(name)
        policy_ok, dependencies = reports(name, {"counterfeit"})
        errors = ERROR.findall(diagnostic)
        semantic_failure = bool(errors and SEMANTIC_ERROR.search(diagnostic))
        unrelated_failure = bool(UNRELATED_ERROR.search(diagnostic))
        accepted = (record["status"] == "exited" and record["returncode"] == 0
                    and policy_ok and not SORRY.search(diagnostic) and not errors)
        valid_control = (record["status"] == "exited" and record["returncode"] == 1
                         and semantic_failure and not unrelated_failure and not accepted)
        require(valid_control, "stdlib semantic negative control failed: " + name)
        manifest["negative_controls"].append({
            "name": name, "contract": contract, "expected_exit": 1,
            "exit": record["returncode"], "status": record["status"],
            "accepted": accepted, "control_passed": valid_control,
            "semantic_error": semantic_failure, "unrelated_error": unrelated_failure,
            "error_diagnostics": errors, "axiom_policy_ok": policy_ok,
            "axioms": dependencies, "fixture": fixture.name,
            "evidence": "commands/" + name,
        })

    # This counterfeit deliberately compiles. Requiring both exact reports and
    # its named forbidden dependency distinguishes policy rejection from a bad
    # fixture, an omitted report, or an unrelated compiler failure.
    name = "stdlib_axiom_backed_counterfeit"
    fixture = output / (name + ".lean")
    fixture.write_text(PREFIX + AXIOM_COUNTERFEIT)
    record = execute(name, [lean, str(fixture)])
    diagnostic = text(name)
    policy_ok, dependencies = reports(name, {"counterfeit"})
    exact_report = set(dependencies) == {"counterfeit"}
    forbidden_present = "stdlibCounterfeitAxiom" in dependencies.get("counterfeit", [])
    clean_compile = (record["status"] == "exited" and record["returncode"] == 0
                     and not ERROR.search(diagnostic) and not SORRY.search(diagnostic))
    valid_control = clean_compile and exact_report and forbidden_present and not policy_ok
    require(valid_control, "stdlib axiom policy negative control failed")
    manifest["negative_controls"].append({
        "name": name, "contract": "transitive axiom policy, independently of Lean acceptance",
        "expected_exit": 0, "exit": record["returncode"], "status": record["status"],
        "accepted": clean_compile and policy_ok, "control_passed": valid_control,
        "compiler_accepted": clean_compile, "exact_report": exact_report,
        "forbidden_axiom_present": forbidden_present, "axiom_policy_ok": policy_ok,
        "axioms": dependencies, "fixture": fixture.name, "evidence": "commands/" + name,
    })

    name = "stdlib_positive_external_order"
    fixture = output / (name + ".lean")
    fixture.write_text(PREFIX + EXTENSION)
    record = execute(name, [lean, "-R", str(output), "-o",
                            str(output / (name + ".olean")), str(fixture)])
    diagnostic = text(name)
    policy_ok, dependencies = reports(name, EXTENSION_TARGETS)
    accepted = (record["status"] == "exited" and record["returncode"] == 0
                and policy_ok and not ERROR.search(diagnostic) and not SORRY.search(diagnostic))
    require(accepted, "stdlib lawful external parameter instance rejected")
    manifest["stdlib_positive_extension"] = {
        "name": name, "contract": "external descending second-field record order; generic sort and CEK proofs",
        "expected_exit": 0, "exit": record["returncode"], "status": record["status"],
        "accepted": accepted, "axiom_policy_ok": policy_ok,
        "targets": sorted(EXTENSION_TARGETS), "axioms": dependencies,
        "fixture": fixture.name, "evidence": "commands/" + name,
        "output": diagnostic.splitlines(),
    }
