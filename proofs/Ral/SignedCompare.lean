import Ral.SignedCompareData
import Ral.SignedWord
import Ral.Module

namespace Ral.Library.SignedCompare

open PureTerm Binary SignedWord

/-- A finite sign truth table implemented by ordinary sum elimination. -/
def orderSignsCode : PureFunction (.product bitPair ordering) ordering :=
  (cases (first (first (ref .zero)))
    (cases (second (first (ref (.successor .zero))))
      (second (ref (.successor (.successor .zero))))
      (literal (encodeOrdering .lt)))
    (cases (second (first (ref (.successor .zero))))
      (literal (encodeOrdering .gt))
      (second (ref (.successor (.successor .zero)))))).toFunction

theorem orderSignsCode_spec (lhs rhs : Bool) (result : Ordering) :
    orderSignsCode.meaning (.pair (encodePair (lhs, rhs)) (encodeOrdering result)) =
      encodeOrdering (orderSigns lhs rhs result) := by
  cases lhs <;> cases rhs <;> rfl

private def finish : PureFunction (.product (.product word word) ordering) ordering :=
  (call orderSignsCode
    (pair (pair (call signBit (first (first (ref .zero))))
      (call signBit (second (first (ref .zero)))))
      (second (ref .zero)))).toFunction

set_option backward.isDefEq.respectTransparency.types false in
private theorem finish_spec (lhs rhs : List Bool) (result : Ordering) :
    finish.meaning (.pair (.pair (encode lhs) (encode rhs)) (encodeOrdering result)) =
      encodeOrdering (orderSigns (sign lhs) (sign rhs) result) := by
  simp only [finish, toFunction_meaning, call_value, pair_value, first_value,
    second_value, ref_value, Environment.cons]
  change orderSignsCode.meaning
    (.pair (.pair (signBit.meaning (encode lhs)) (signBit.meaning (encode rhs)))
      (encodeOrdering result)) = _
  rw [signBit_spec, signBit_spec]
  exact orderSignsCode_spec (sign lhs) (sign rhs) result

/-- Binary.compare validates both exact widths before either sign can decide
    the output. Its existing structural fold shares one execution run; this
    wrapper introduces no recursion and no new primitive. -/
def compare (magnitudeBits : Nat) : PureFunction (.product word word) (.option ordering) :=
  (cases (call (Binary.compare (magnitudeBits + 1)) (ref .zero))
    (left (literal .unit))
    (right (call finish (pair (ref (.successor .zero)) (ref .zero))))).toFunction

set_option backward.isDefEq.respectTransparency.types false in
theorem compare_spec (m : Nat) (lhs rhs : List Bool) :
    (compare m).meaning (.pair (encode lhs) (encode rhs)) =
      Library.optional ((model m lhs rhs).map encodeOrdering) := by
  simp only [compare, toFunction_meaning, cases_value, call_value, ref_value, Environment.cons,
    Binary.compare_spec]
  cases zipped : zipModel (m + 1) lhs rhs with
  | none =>
    rw [model, zipped]
    rfl
  | some bits =>
    change Checked.right (finish.meaning
      (.pair (.pair (encode lhs) (encode rhs)) (encodeOrdering (compareModel bits)))) = _
    rw [finish_spec]
    simp only [model, zipped, Option.map]
    rfl

theorem compare_checked (m : Nat) (lhs rhs : Checked word) :
    (compare m).meaning (.pair lhs rhs) =
      Library.optional ((model m (decode lhs) (decode rhs)).map encodeOrdering) := by
  simpa only [encode_decode] using compare_spec m (decode lhs) (decode rhs)

theorem compare_checked_input (m : Nat) (input : Checked (.product word word)) :
    (compare m).meaning input = Library.optional
      ((model m (decode input.parts.1) (decode input.parts.2)).map encodeOrdering) := by
  have eta : Checked.pair input.parts.1 input.parts.2 = input := by
    obtain ⟨raw, typed⟩ := input
    cases typed
    rfl
  simpa only [eta] using compare_checked m input.parts.1 input.parts.2

private theorem optional_ordering_none (result : Option Ordering) :
    Library.optional (result.map encodeOrdering) =
      (Checked.left .unit : Checked (.option ordering)) ↔ result = none := by
  cases result with
  | none => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | some result =>
    constructor
    · intro equal
      have raw := congrArg Subtype.val equal
      cases raw
    · intro equal
      cases equal

private theorem encodeOrdering_injective {lhs rhs : Ordering}
    (equal : encodeOrdering lhs = encodeOrdering rhs) : lhs = rhs := by
  have raw := congrArg Subtype.val equal
  cases lhs <;> cases rhs <;> cases raw <;> rfl

private theorem optional_ordering_some (result : Option Ordering) (order : Ordering) :
    Library.optional (result.map encodeOrdering) = Checked.right (encodeOrdering order) ↔
      result = some order := by
  cases result with
  | none =>
    constructor
    · intro equal
      have raw := congrArg Subtype.val equal
      cases raw
    · intro equal
      cases equal
  | some value =>
    constructor
    · intro equal
      have encoded : encodeOrdering value = encodeOrdering order := by
        have raw := congrArg Subtype.val equal
        have rawEqual : (encodeOrdering value).val = (encodeOrdering order).val := by
          injection raw
        exact Subtype.ext rawEqual
      exact congrArg some (encodeOrdering_injective encoded)
    · intro equal
      cases equal
      rfl

/-- Successful order is equivalent to both valid widths and the exact Int relation. -/
theorem compare_success_iff (m : Nat) (lhs rhs : List Bool) (result : Ordering) :
    (compare m).meaning (.pair (encode lhs) (encode rhs)) = .right (encodeOrdering result) ↔
      lhs.length = m + 1 ∧ rhs.length = m + 1 ∧
        Orders result (signedValue lhs) (signedValue rhs) := by
  rw [compare_spec, optional_ordering_some, model_some_iff]

theorem compare_invalid_iff (m : Nat) (lhs rhs : List Bool) :
    (compare m).meaning (.pair (encode lhs) (encode rhs)) = .left .unit ↔
      lhs.length ≠ m + 1 ∨ rhs.length ≠ m + 1 := by
  rw [compare_spec, optional_ordering_none, model_none_iff]

theorem compare_empty_left (m : Nat) (rhs : List Bool) :
    (compare m).meaning (.pair (encode []) (encode rhs)) = .left .unit :=
  (compare_invalid_iff m [] rhs).mpr (Or.inl (by simp))

theorem compare_empty_right (m : Nat) (lhs : List Bool) :
    (compare m).meaning (.pair (encode lhs) (encode [])) = .left .unit :=
  (compare_invalid_iff m lhs []).mpr (Or.inr (by simp))

/-- Exact logical CEK resources, with the pure world and extra credits preserved. -/
theorem compare_executes (m : Nat) (input : Checked (.product word word))
    (world : World [] .unit) :
    evaluate ((compare m).steps input + extraSteps) ((compare m).cells input + extraCells)
      (compare m).code (Environment.empty.cons input) world =
      .success (Library.optional
        ((model m (decode input.parts.1) (decode input.parts.2)).map encodeOrdering))
        world extraSteps extraCells := by
  rw [← compare_checked_input]
  exact ((compare m).correct input world).execute

def definition (m : Nat) :
    Module.Definition (PureFunction (.product word word) (.option ordering)) :=
  ⟨⟨"signed-word.checked-compare", 1⟩, compare m⟩

def specification (m : Nat) :
    Module.Specification (PureFunction (.product word word) (.option ordering)) :=
  ⟨⟨"signed-word.checked-compare-exact", 1⟩, fun function => ∀ input,
    function.meaning input = Library.optional
      ((model m (decode input.parts.1) (decode input.parts.2)).map encodeOrdering)⟩

theorem certificate (m : Nat) : Module.Certificate True (specification m) (definition m) :=
  ⟨fun _ => compare_checked_input m⟩

def client (m : Nat) :=
  Module.importDefinition (definition m) (specification m) (certificate m) True.intro

theorem client_spec (m : Nat) (input : Checked (.product word word)) :
    (client m).val.meaning input = Library.optional
      ((model m (decode input.parts.1) (decode input.parts.2)).map encodeOrdering) :=
  (client m).property.2 input

theorem client_success_iff (m : Nat) (input : Checked (.product word word)) (result : Ordering) :
    (client m).val.meaning input = .right (encodeOrdering result) ↔
      (decode input.parts.1).length = m + 1 ∧
      (decode input.parts.2).length = m + 1 ∧
      Orders result (signedValue (decode input.parts.1)) (signedValue (decode input.parts.2)) := by
  rw [client_spec, optional_ordering_some, model_some_iff]

theorem client_lt_iff (m : Nat) (input : Checked (.product word word)) :
    (client m).val.meaning input = .right (encodeOrdering .lt) ↔
      (decode input.parts.1).length = m + 1 ∧
      (decode input.parts.2).length = m + 1 ∧
      signedValue (decode input.parts.1) < signedValue (decode input.parts.2) :=
  client_success_iff m input .lt

theorem client_eq_iff (m : Nat) (input : Checked (.product word word)) :
    (client m).val.meaning input = .right (encodeOrdering .eq) ↔
      (decode input.parts.1).length = m + 1 ∧
      (decode input.parts.2).length = m + 1 ∧
      signedValue (decode input.parts.1) = signedValue (decode input.parts.2) :=
  client_success_iff m input .eq

theorem client_gt_iff (m : Nat) (input : Checked (.product word word)) :
    (client m).val.meaning input = .right (encodeOrdering .gt) ↔
      (decode input.parts.1).length = m + 1 ∧
      (decode input.parts.2).length = m + 1 ∧
      signedValue (decode input.parts.2) < signedValue (decode input.parts.1) :=
  client_success_iff m input .gt

theorem client_invalid_iff (m : Nat) (input : Checked (.product word word)) :
    (client m).val.meaning input = .left .unit ↔
      (decode input.parts.1).length ≠ m + 1 ∨
      (decode input.parts.2).length ≠ m + 1 := by
  rw [client_spec, optional_ordering_none, model_none_iff]

theorem client_executes (m : Nat) (input : Checked (.product word word))
    (world : World [] .unit) :
    evaluate ((client m).val.steps input + extraSteps) ((client m).val.cells input + extraCells)
      (client m).val.code (Environment.empty.cons input) world =
      .success (Library.optional
        ((model m (decode input.parts.1) (decode input.parts.2)).map encodeOrdering))
        world extraSteps extraCells := by
  rw [← client_spec]
  exact ((client m).val.correct input world).execute

/-- The same certified client at the two's-complement i64 width. -/
def i64Client := client 63

end Ral.Library.SignedCompare
