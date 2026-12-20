import Ral.Constructive
import Ral.LibrarySort

namespace Ral.Constructive.Sorting

open Library

inductive Direction where
  | ascending
  | descending
  deriving DecidableEq, Repr

/-- The requested relation is stated independently of any executable projection. -/
def Requested (direction : Direction) (left right : Nat) : Prop :=
  match direction with
  | .ascending => left ≤ right
  | .descending => right ≤ left

instance (direction : Direction) (left right : Nat) :
    Decidable (Requested direction left right) := by
  cases direction <;> unfold Requested <;> infer_instance

/-- A caller owns the key semantics as well as the direction and task identity. -/
structure Task (item : Ty) where
  identity : Module.Identity
  expectedKey : Checked item → Nat
  direction : Direction

/-- Permutation retains multiplicities, not merely membership. The quantifier
    ranges over every typed sequence, including empty and duplicate inputs. -/
def Task.specification (task : Task item) :
    Module.Specification (PureFunction (.list item) (.list item)) where
  identity := task.identity
  law function := ∀ input : Checked (.list item),
    (sequenceValues (function.meaning input)).Perm (sequenceValues input) ∧
    (sequenceValues (function.meaning input)).Pairwise
      (fun x y => Requested task.direction (task.expectedKey x) (task.expectedKey y))

/-- This law concerns the actual executable parameter, not a declared digest. -/
def KeyLaw (expected : Checked item → Nat) (key : PureFunction item .nat) : Prop :=
  ∀ value, (key.meaning value).asNat = expected value

def keySpecification (expected : Checked item → Nat) :
    Module.Specification (PureFunction item .nat) :=
  ⟨⟨"constructive.sort.key", 1⟩, KeyLaw expected⟩

structure Parameter (expected : Checked item → Nat) where
  definition : Module.Definition (PureFunction item .nat)
  certificate : Module.Certificate True (keySpecification expected) definition

/-- Each comparison calls the supplied P0 key on both records, then the existing
    P0 lessEqual. Reversing the operands implements descending order directly. -/
def compare (direction : Direction) (key : PureFunction item .nat) :
    PureFunction (.product item item) .boolean :=
  match direction with
  | .ascending =>
    (PureTerm.call lessEqual (PureTerm.pair
      (PureTerm.call key (PureTerm.first (PureTerm.ref .zero)))
      (PureTerm.call key (PureTerm.second (PureTerm.ref .zero))))).toFunction
  | .descending =>
    (PureTerm.call lessEqual (PureTerm.pair
      (PureTerm.call key (PureTerm.second (PureTerm.ref .zero)))
      (PureTerm.call key (PureTerm.first (PureTerm.ref .zero))))).toFunction

/-- Any executable Nat projection induces a total preorder. Its agreement with
    the caller's key is a separate premise of task soundness below. -/
def order (direction : Direction) (key : PureFunction item .nat) : Library.Order item where
  compare := compare direction key
  le x y := decide (Requested direction (key.meaning x).asNat (key.meaning y).asNat)
  compare_spec x y := by
    cases direction with
    | ascending => exact lessEqual_checked_spec (key.meaning x) (key.meaning y)
    | descending => exact lessEqual_checked_spec (key.meaning y) (key.meaning x)
  transitive := by
    intro x y z xy yz
    cases direction <;> simp only [Requested, decide_eq_true_eq] at * <;> omega
  total := by
    intro x y
    cases direction <;> simp only [Requested, decide_eq_true_eq] <;> omega

/-- Proof-free generation entry point: no key-law or task certificate is an
    argument. This is also the implementation exported for independent checks. -/
def implementation (direction : Direction) (key : PureFunction item .nat) :
    PureFunction (.list item) (.list item) :=
  Library.sort (order direction key)

/-- The dependency is the full definition whose implementation is called by the
    generated code. A same-labelled replacement does not inherit its certificate. -/
def definition (identity : Module.Identity) (direction : Direction)
    (key : Module.Definition (PureFunction item .nat)) :
    Module.Definition (PureFunction (.list item) (.list item)) :=
  ⟨identity, implementation direction key.implementation⟩

theorem sound (task : Task item) (key : PureFunction item .nat)
    (keyLaw : KeyLaw task.expectedKey key) :
    task.specification.law (implementation task.direction key) := by
  intro input
  simp only [KeyLaw] at keyLaw
  have perm := sort_permutation (order task.direction key) (sequenceValues input)
  have sorted := sort_ordered (order task.direction key) (sequenceValues input)
  have requested :
      (sequenceValues ((Library.sort (order task.direction key)).meaning
        (sequence (sequenceValues input)))).Pairwise
        (fun x y => Requested task.direction (task.expectedKey x) (task.expectedKey y)) := by
    simpa only [order, decide_eq_true_eq, keyLaw] using sorted
  constructor
  · simpa only [implementation, sequence_sequenceValues] using perm
  · simpa only [implementation, sequence_sequenceValues] using requested

/-- Keeping this conditional certificate separate prevents an unproved key law
    from becoming a completed Solution. -/
theorem conditionalCertificate (task : Task item) (identity : Module.Identity)
    (key : Module.Definition (PureFunction item .nat)) :
    Module.Certificate (KeyLaw task.expectedKey key.implementation)
      task.specification (definition identity task.direction key) :=
  ⟨fun keyLaw => sound task key.implementation keyLaw⟩

/-- One semantic counterexample rules out a certificate for this very parameter,
    even if a replacement implementation reuses the same module identity. -/
theorem keyMismatch_rejects (expected : Checked item → Nat)
    (key : Module.Definition (PureFunction item .nat)) (value : Checked item)
    (mismatch : (key.implementation.meaning value).asNat ≠ expected value) :
    ¬ Module.Certificate True (keySpecification expected) key := by
  intro claimed
  exact mismatch (claimed.proves True.intro value)

theorem certificate (task : Task item) (identity : Module.Identity)
    (parameter : Parameter task.expectedKey) :
    Module.Certificate True task.specification
      (definition identity task.direction parameter.definition) :=
  ⟨fun premise => (conditionalCertificate task identity parameter.definition).proves
    (parameter.certificate.proves premise)⟩

def generate (task : Task item) (identity : Module.Identity)
    (parameter : Parameter task.expectedKey) : Solution task.specification :=
  ⟨definition identity task.direction parameter.definition, certificate task identity parameter⟩

/-- The certificate and generated artifact are indexed by the same actual key
    definition; generation does not substitute a separate certified surrogate. -/
theorem generate_definition (task : Task item) (identity : Module.Identity)
    (parameter : Parameter task.expectedKey) :
    (generate task identity parameter).definition =
      definition identity task.direction parameter.definition := rfl

theorem generate_function (task : Task item) (identity : Module.Identity)
    (parameter : Parameter task.expectedKey) :
    (generate task identity parameter).function =
      implementation task.direction parameter.definition.implementation := rfl

theorem generate_solves (task : Task item) (identity : Module.Identity)
    (parameter : Parameter task.expectedKey) :
    task.specification.law (generate task identity parameter).function :=
  (generate task identity parameter).solves

namespace Examples

abbrev Row : Ty := .product .nat .nat

def firstKey (row : Checked Row) : Nat := row.parts.1.asNat
def secondKey (row : Checked Row) : Nat := row.parts.2.asNat

def firstProjection : Module.Definition (PureFunction Row .nat) :=
  ⟨⟨"row.first", 1⟩, (PureTerm.first (PureTerm.ref .zero)).toFunction⟩

def secondProjection : Module.Definition (PureFunction Row .nat) :=
  ⟨⟨"row.second", 1⟩, (PureTerm.second (PureTerm.ref .zero)).toFunction⟩

def ascendingFirstTask : Task Row :=
  ⟨⟨"rows.ascending-first", 1⟩, firstKey, .ascending⟩

def descendingSecondTask : Task Row :=
  ⟨⟨"rows.descending-second", 1⟩, secondKey, .descending⟩

/-- Raw examples are independent of the example theorem instances below. -/
def ascendingFirstDefinition :=
  definition ⟨"generated.rows.ascending-first", 1⟩ .ascending firstProjection

def descendingSecondDefinition :=
  definition ⟨"generated.rows.descending-second", 1⟩ .descending secondProjection

/-- A manually authored library client, not an invocation of this generator.
    It uses the existing record-key comparator directly, without projection calls. -/
def manualFirstDefinition : Module.Definition (PureFunction (.list Row) (.list Row)) :=
  ⟨⟨"manual.rows.ascending-first", 1⟩, Library.sort (Library.byKey .nat)⟩

/-- These rows exercise distinct fields, equal keys, and exact duplicate rows. -/
def sampleRows : List (Checked Row) :=
  [.pair (.nat 2) (.nat 7), .pair (.nat 1) (.nat 9),
   .pair (.nat 2) (.nat 3), .pair (.nat 2) (.nat 7)]

def ascendingFirstExpected : List (Checked Row) :=
  [.pair (.nat 1) (.nat 9), .pair (.nat 2) (.nat 7),
   .pair (.nat 2) (.nat 3), .pair (.nat 2) (.nat 7)]

def descendingSecondExpected : List (Checked Row) :=
  [.pair (.nat 1) (.nat 9), .pair (.nat 2) (.nat 7),
   .pair (.nat 2) (.nat 7), .pair (.nat 2) (.nat 3)]

theorem firstProjection_certificate :
    Module.Certificate True (keySpecification firstKey) firstProjection :=
  ⟨fun _ _ => rfl⟩

theorem secondProjection_certificate :
    Module.Certificate True (keySpecification secondKey) secondProjection :=
  ⟨fun _ _ => rfl⟩

def firstParameter : Parameter firstKey :=
  ⟨firstProjection, firstProjection_certificate⟩

def secondParameter : Parameter secondKey :=
  ⟨secondProjection, secondProjection_certificate⟩

def ascendingFirst : Solution ascendingFirstTask.specification :=
  generate ascendingFirstTask ⟨"generated.rows.ascending-first", 1⟩ firstParameter

def descendingSecond : Solution descendingSecondTask.specification :=
  generate descendingSecondTask ⟨"generated.rows.descending-second", 1⟩ secondParameter

theorem manualFirst_certificate :
    Module.Certificate True ascendingFirstTask.specification manualFirstDefinition := by
  constructor
  intro _ input
  have perm := sort_permutation (Library.byKey .nat) (sequenceValues input)
  have sorted := sort_ordered (Library.byKey .nat) (sequenceValues input)
  constructor
  · simpa only [manualFirstDefinition, sequence_sequenceValues] using perm
  · simpa only [manualFirstDefinition, Library.byKey, ascendingFirstTask,
      firstKey, Requested, decide_eq_true_eq, sequence_sequenceValues] using sorted

def manualFirst : Solution ascendingFirstTask.specification :=
  ⟨manualFirstDefinition, manualFirst_certificate⟩

theorem ascendingFirst_sample :
    ascendingFirst.function.meaning (sequence sampleRows) = sequence ascendingFirstExpected := by
  change (Library.sort (order .ascending firstProjection.implementation)).meaning
    (sequence sampleRows) = _
  rw [sort_spec]
  rfl

theorem descendingSecond_sample :
    descendingSecond.function.meaning (sequence sampleRows) = sequence descendingSecondExpected := by
  change (Library.sort (order .descending secondProjection.implementation)).meaning
    (sequence sampleRows) = _
  rw [sort_spec]
  rfl

end Examples
end Ral.Constructive.Sorting
