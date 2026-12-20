import Ral.SignedWordData
import Ral.BinaryWord
import Ral.Module

namespace Ral.Library.SignedWord

open PureTerm Binary

/-- Sign extraction is an ordinary elimination of the recursive word encoding. -/
def signBit : PureFunction word .boolean :=
  (cases (unroll (ref .zero)) (literal (boolean false)) (first (ref .zero))).toFunction

theorem signBit_spec (bits : List Bool) :
    signBit.meaning (encode bits) = boolean (sign bits) := by
  cases bits <;> rfl

/-- The finite overflow truth table is compiled using sum elimination, not a
    primitive integer operation or an externally supplied overflow witness. -/
def overflowCode : PureFunction (.product .boolean bitPair) .boolean :=
  (cases (first (ref .zero))
    (call (boolBinary (fun b result => boolean (overflowBits true b result)))
      (second (ref (.successor .zero))))
    (call (boolBinary (fun b result => boolean (overflowBits false b result)))
      (second (ref (.successor .zero))))).toFunction

theorem overflowCode_spec (a b result : Bool) :
    overflowCode.meaning (.pair (boolean a) (.pair (boolean b) (boolean result))) =
      boolean (overflowBits a b result) := by
  cases a <;> cases b <;> cases result <;> rfl

/-- Inspect the actual two input words and unsigned adder output. The carry is
    deliberately not mistaken for signed overflow. This helper is internal to
    `add`; its caller is the certified unsigned adder, not external authority. -/
private def finish : PureFunction (.product (.product word word) sumResult) (.option word) :=
  (cases (call overflowCode
    (pair (call signBit (first (first (ref .zero))))
      (pair (call signBit (second (first (ref .zero))))
        (call signBit (second (second (ref .zero)))))))
    (left (literal .unit))
    (right (second (second (ref (.successor .zero)))))).toFunction

set_option backward.isDefEq.respectTransparency.types false in
private theorem finish_spec (lhs rhs : List Bool) (result : Bool × List Bool) :
    finish.meaning (.pair (.pair (encode lhs) (encode rhs)) (encodeSum result)) =
      Library.optional ((if overflow lhs rhs result.2 then none else some result.2).map encode) := by
  rcases result with ⟨carry, sum⟩
  simp only [finish, toFunction_meaning, cases_value, call_value, pair_value, first_value,
    second_value, ref_value, Environment.cons]
  simp only [PureTerm.left, PureTerm.right, PureTerm.literal, PureTerm.second,
    PureTerm.ref, Environment.cons, encodeSum, Checked.parts, Checked.pair]
  erw [signBit_spec lhs, signBit_spec rhs, signBit_spec sum, overflowCode_spec]
  cases h : overflowBits (sign lhs) (sign rhs) (sign sum) <;>
    simp [overflow, h, boolean, Library.optional] <;> rfl

/-- Checked signed addition at width `m + 1`. Invalid widths are rejected by
    Binary.add before overflow inspection; the operation never returns a wrapped
    value as a successful signed sum. No magnitude-dependent Nat fold is used. -/
def add (m : Nat) : PureFunction (.product word word) (.option word) :=
  (cases (call (Binary.add (m + 1)) (ref .zero))
    (left (literal .unit))
    (call finish (pair (ref (.successor .zero)) (ref .zero)))).toFunction

set_option backward.isDefEq.respectTransparency.types false in
theorem add_spec (m : Nat) (lhs rhs : List Bool) :
    (add m).meaning (.pair (encode lhs) (encode rhs)) =
      Library.optional ((checkedAddModel m lhs rhs).map encode) := by
  simp only [add, toFunction_meaning, cases_value, call_value, ref_value, Environment.cons,
    Binary.add_spec]
  cases zipped : zipModel (m + 1) lhs rhs with
  | none =>
    rw [checkedAddModel, zipped]
    rfl
  | some bits =>
    change finish.meaning (.pair (.pair (encode lhs) (encode rhs))
      (encodeSum (Binary.addModel bits))) = _
    rw [finish_spec]
    simp only [checkedAddModel, zipped, Option.bind]

/-- Every checked word, not merely a supplied set of encoded examples. -/
theorem add_checked (m : Nat) (lhs rhs : Checked word) :
    (add m).meaning (.pair lhs rhs) =
      Library.optional ((checkedAddModel m (decode lhs) (decode rhs)).map encode) := by
  simpa only [encode_decode] using add_spec m (decode lhs) (decode rhs)

theorem add_checked_input (m : Nat) (input : Checked (.product word word)) :
    (add m).meaning input = Library.optional
      ((checkedAddModel m (decode input.parts.1) (decode input.parts.2)).map encode) := by
  have eta : Checked.pair input.parts.1 input.parts.2 = input := by
    obtain ⟨raw, typed⟩ := input
    cases typed
    rfl
  simpa only [eta] using add_checked m input.parts.1 input.parts.2

theorem add_invalid (m : Nat) (lhs rhs : List Bool)
    (invalid : lhs.length ≠ m + 1 ∨ rhs.length ≠ m + 1) :
    (add m).meaning (.pair (encode lhs) (encode rhs)) = .left .unit := by
  rw [add_spec, checkedAddModel_invalid _ _ _ invalid]
  rfl

theorem add_empty_left (m : Nat) (rhs : List Bool) :
    (add m).meaning (.pair (encode []) (encode rhs)) = .left .unit :=
  add_invalid m [] rhs (Or.inl (by simp))

theorem add_empty_right (m : Nat) (lhs : List Bool) :
    (add m).meaning (.pair (encode lhs) (encode [])) = .left .unit :=
  add_invalid m lhs [] (Or.inr (by simp))

private theorem optional_word_none (result : Option (List Bool)) :
    Library.optional (result.map encode) = (Checked.left .unit : Checked (.option word)) ↔
      result = none := by
  cases result with
  | none => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | some bits =>
    constructor
    · intro equal
      have raw := congrArg Subtype.val equal
      cases raw
    · intro equal
      cases equal

private theorem optional_word_some (result : Option (List Bool)) (bits : List Bool) :
    Library.optional (result.map encode) = Checked.right (encode bits) ↔ result = some bits := by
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
      have encoded : encode value = encode bits := by
        have raw := congrArg Subtype.val equal
        have rawEqual : (encode value).val = (encode bits).val := by injection raw
        exact Subtype.ext rawEqual
      exact congrArg some (encode_injective encoded)
    · intro equal
      cases equal
      rfl

/-- Under exact source widths, absence is precisely arithmetic overflow. -/
theorem add_rejection_iff (m : Nat) (lhs rhs : List Bool)
    (leftWidth : lhs.length = m + 1) (rightWidth : rhs.length = m + 1) :
    (add m).meaning (.pair (encode lhs) (encode rhs)) = .left .unit ↔
      overflow lhs rhs (Binary.addModel (lhs.zip rhs)).2 = true := by
  rw [add_spec, optional_word_none, rejection_iff_overflow _ _ _ leftWidth rightWidth]

theorem add_rejection_iff_out_of_range (m : Nat) (lhs rhs : List Bool)
    (leftWidth : lhs.length = m + 1) (rightWidth : rhs.length = m + 1) :
    (add m).meaning (.pair (encode lhs) (encode rhs)) = .left .unit ↔
      ¬ InRange m (signedValue lhs + signedValue rhs) := by
  rw [add_spec, optional_word_none,
    rejection_iff_out_of_range _ _ _ leftWidth rightWidth]

/-- Output width and exact mathematical addition are properties of the actual
    certified code, without an assumed caller-provided overflow flag. -/
theorem add_success_exact (m : Nat) (lhs rhs result : List Bool)
    (success : (add m).meaning (.pair (encode lhs) (encode rhs)) = .right (encode result)) :
    lhs.length = m + 1 ∧ rhs.length = m + 1 ∧ result.length = m + 1 ∧
      signedValue result = signedValue lhs + signedValue rhs := by
  rw [add_spec, optional_word_some] at success
  exact success_exact m lhs rhs result success

theorem add_success_iff_in_range (m : Nat) (lhs rhs : List Bool)
    (leftWidth : lhs.length = m + 1) (rightWidth : rhs.length = m + 1) :
    (∃ result, (add m).meaning (.pair (encode lhs) (encode rhs)) = .right (encode result) ∧
      signedValue result = signedValue lhs + signedValue rhs) ↔
      InRange m (signedValue lhs + signedValue rhs) := by
  simp only [add_spec, optional_word_some]
  exact success_iff_in_range m lhs rhs leftWidth rightWidth

/-- Exact logical CEK steps and cumulative cells; not native wall time or
    physical allocations. Additional credits and the pure world are preserved. -/
theorem add_executes (m : Nat) (input : Checked (.product word word))
    (world : World [] .unit) :
    evaluate ((add m).steps input + extraSteps) ((add m).cells input + extraCells)
      (add m).code (Environment.empty.cons input) world =
      .success (Library.optional
        ((checkedAddModel m (decode input.parts.1) (decode input.parts.2)).map encode))
        world extraSteps extraCells := by
  rw [← add_checked_input]
  exact ((add m).correct input world).execute

/-- An actual 64-bit checked operator, with signed domain [-2^63, 2^63-1]. -/
def i64Add : PureFunction (.product word word) (.option word) := add 63

def definition (m : Nat) : Module.Definition (PureFunction (.product word word) (.option word)) :=
  ⟨⟨"signed-word.checked-add", 1⟩, add m⟩

def specification (m : Nat) : Module.Specification (PureFunction (.product word word) (.option word)) :=
  ⟨⟨"signed-word.checked-add-exact", 1⟩, fun function => ∀ input,
    function.meaning input = Library.optional
      ((checkedAddModel m (decode input.parts.1) (decode input.parts.2)).map encode)⟩

theorem certificate (m : Nat) : Module.Certificate True (specification m) (definition m) :=
  ⟨fun _ => add_checked_input m⟩

def i64Definition : Module.Definition (PureFunction (.product word word) (.option word)) :=
  ⟨⟨"signed-word.i64.checked-add", 1⟩, i64Add⟩

theorem i64Certificate : Module.Certificate True (specification 63) i64Definition :=
  ⟨fun _ => add_checked_input 63⟩

def i64Client := Module.importDefinition i64Definition (specification 63) i64Certificate True.intro

theorem i64Client_spec (input : Checked (.product word word)) :
    i64Client.val.meaning input = Library.optional
      ((checkedAddModel 63 (decode input.parts.1) (decode input.parts.2)).map encode) :=
  i64Client.property.2 input

theorem i64Client_executes (input : Checked (.product word word)) (world : World [] .unit) :
    evaluate (i64Client.val.steps input + extraSteps) (i64Client.val.cells input + extraCells)
      i64Client.val.code (Environment.empty.cons input) world =
      .success (Library.optional
        ((checkedAddModel 63 (decode input.parts.1) (decode input.parts.2)).map encode))
        world extraSteps extraCells := by
  rw [← i64Client_spec]
  exact (i64Client.val.correct input world).execute

/- Scope boundary: this is signed fixed-width addition only. Subtraction,
   negation, multiplication, division, Decimal scaling/rounding, signed-magnitude
   BigInt, nominal source bounds/conversions and intermediate-failure sequencing
   remain distinct obligations. This does not prove a native i64/bitword adapter,
   Rust backend refinement, parser correspondence, or production scalar cutover.
   A production client must establish faithful MSB-first exact-width encoding,
   decode preservation, source nominal bounds and preservation of every checked
   intermediate; the executable pure library does not assume these adapters. -/

end Ral.Library.SignedWord
