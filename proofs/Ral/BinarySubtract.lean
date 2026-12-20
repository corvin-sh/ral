import Ral.BinarySubtractData
import Ral.BinaryWord
import Ral.Module

namespace Ral.Library.BinarySubtract

open PureTerm Binary

/-- Finite sum elimination implements the full-subtractor truth table. -/
def fullSubtractor : PureFunction (.product .boolean bitPair) bitPair :=
  (cases (first (ref .zero))
    (call (boolBinary (fun b borrow => encodePair (fullSubtractBit true b borrow)))
      (second (ref (.successor .zero))))
    (call (boolBinary (fun b borrow => encodePair (fullSubtractBit false b borrow)))
      (second (ref (.successor .zero))))).toFunction

theorem fullSubtractor_spec (a b borrow : Bool) :
    fullSubtractor.meaning (.pair (boolean a) (encodePair (b, borrow))) =
      encodePair (fullSubtractBit a b borrow) := by
  cases a <;> cases b <;> cases borrow <;> rfl

def subtractStep : PureFunction (.product bitPair sumResult) sumResult :=
  (bind (call fullSubtractor
      (pair (first (first (ref .zero)))
        (pair (second (first (ref .zero))) (first (second (ref .zero))))))
    (pair (first (ref .zero))
      (sequenceCons (second (ref .zero))
        (second (second (ref (.successor .zero))))))).toFunction

theorem subtractStep_spec (bits : Bool × Bool) (rest : Bool × List Bool) :
    subtractStep.meaning (.pair (encodePair bits) (encodeSum rest)) =
      encodeSum (subtractBit bits rest) := by
  rcases bits with ⟨a, b⟩
  rcases rest with ⟨borrow, difference⟩
  cases a <;> cases b <;> cases borrow <;> rfl

def subtractFoldBody (context : List Ty) :
    PureTerm (.sum .unit (.product bitPair sumResult) :: context) sumResult :=
  cases (ref .zero) (literal (encodeSum (false, [])))
    (call subtractStep (ref .zero))

/-- Structural right fold only: no Nat fold indexed by represented magnitude. -/
def subtractPairsBody : PureTerm [.list bitPair] sumResult :=
  sequenceFold (ref .zero) (subtractFoldBody [.list bitPair])

def subtractPairs : PureFunction (.list bitPair) sumResult := subtractPairsBody.toFunction

theorem subtractPairs_loop (env : Environment context) (bits : List (Bool × Bool)) :
    (sequenceFoldRun (subtractFoldBody context) env (bits.map encodePair)).value =
      encodeSum (subtractModel bits) := by
  induction bits with
  | nil => rfl
  | cons bit rest ih =>
    change subtractStep.meaning (.pair (encodePair bit)
      (sequenceFoldRun (subtractFoldBody context) env (rest.map encodePair)).value) = _
    rw [ih]
    exact subtractStep_spec bit (subtractModel rest)

theorem subtractPairs_spec (bits : List (Bool × Bool)) :
    subtractPairs.meaning (encodePairs bits) = encodeSum (subtractModel bits) := by
  change (sequenceFoldRun (subtractFoldBody [.list bitPair])
    (Environment.empty.cons (encodePairs bits)) (sequenceValues (encodePairs bits))).value = _
  rw [show sequenceValues (encodePairs bits) = bits.map encodePair from
    sequenceValues_sequence _]
  exact subtractPairs_loop _ _

/-- Reuse the existing zipWords body, sharing its complete run once; then
    execute the right-fold borrow chain once on accepted exact-width inputs. -/
def subtractBody (width : Nat) : PureTerm [.product word word] (.option sumResult) :=
  cases (call (Binary.zipBody width).toFunction (ref .zero))
    (left (literal .unit))
    (right (call subtractPairsBody.toFunction (ref .zero)))

def subtract (width : Nat) : PureFunction (.product word word) (.option sumResult) :=
  (subtractBody width).toFunction

theorem subtract_meaning_exact (width : Nat) (input : Checked (.product word word)) :
    (subtract width).meaning input =
      ((subtractBody width).run (Environment.empty.cons input)).value := rfl

theorem subtract_steps_exact (width : Nat) (input : Checked (.product word word)) :
    (subtract width).steps input =
      ((subtractBody width).run (Environment.empty.cons input)).steps := rfl

theorem subtract_cells_exact (width : Nat) (input : Checked (.product word word)) :
    (subtract width).cells input =
      ((subtractBody width).run (Environment.empty.cons input)).cells := rfl

set_option backward.isDefEq.respectTransparency.types false in
theorem subtract_spec (width : Nat) (lhs rhs : List Bool) :
    (subtract width).meaning (.pair (encode lhs) (encode rhs)) =
      Library.optional ((checkedSubtractModel width lhs rhs).map encodeSum) := by
  simp only [subtract, toFunction_meaning, subtractBody, cases_value, call_value,
    ref_value, Environment.cons]
  erw [zipBody_spec width lhs rhs]
  cases zipped : zipModel width lhs rhs with
  | none =>
    rw [checkedSubtractModel, zipped]
    rfl
  | some bits =>
    change Checked.right (subtractPairs.meaning (encodePairs bits)) = _
    rw [subtractPairs_spec]
    simp only [checkedSubtractModel, zipped, Option.map]
    rfl

/-- Exact model correspondence for arbitrary Checked words, not just literals. -/
theorem subtract_checked (width : Nat) (lhs rhs : Checked word) :
    (subtract width).meaning (.pair lhs rhs) =
      Library.optional ((checkedSubtractModel width (decode lhs) (decode rhs)).map encodeSum) := by
  simpa only [encode_decode] using subtract_spec width (decode lhs) (decode rhs)

theorem subtract_checked_input (width : Nat) (input : Checked (.product word word)) :
    (subtract width).meaning input = Library.optional
      ((checkedSubtractModel width (decode input.parts.1) (decode input.parts.2)).map encodeSum) := by
  have eta : Checked.pair input.parts.1 input.parts.2 = input := by
    obtain ⟨raw, typed⟩ := input
    cases typed
    rfl
  simpa only [eta] using subtract_checked width input.parts.1 input.parts.2

theorem subtract_valid (width : Nat) (lhs rhs : List Bool)
    (leftWidth : lhs.length = width) (rightWidth : rhs.length = width) :
    (subtract width).meaning (.pair (encode lhs) (encode rhs)) =
      .right (encodeSum (subtractModel (lhs.zip rhs))) ∧
    (subtractModel (lhs.zip rhs)).2.length = width ∧
    value (subtractModel (lhs.zip rhs)).2 + value rhs =
      value lhs + bitValue (subtractModel (lhs.zip rhs)).1 * 2 ^ width ∧
    ((subtractModel (lhs.zip rhs)).1 = true ↔ value lhs < value rhs) := by
  have model := checkedSubtractModel_success width lhs rhs (subtractModel (lhs.zip rhs))
    (checkedSubtractModel_valid width lhs rhs leftWidth rightWidth)
  refine ⟨?_, model.2.2⟩
  rw [subtract_spec, checkedSubtractModel_valid width lhs rhs leftWidth rightWidth]
  rfl

theorem subtract_invalid (width : Nat) (lhs rhs : List Bool)
    (invalid : lhs.length ≠ width ∨ rhs.length ≠ width) :
    (subtract width).meaning (.pair (encode lhs) (encode rhs)) = .left .unit := by
  rw [subtract_spec, checkedSubtractModel_invalid width lhs rhs invalid]
  rfl

theorem subtract_width_rejected (width : Nat) (lhs rhs : List Bool)
    (outside : lhs.length < width ∨ width < lhs.length ∨
      rhs.length < width ∨ width < rhs.length) :
    (subtract width).meaning (.pair (encode lhs) (encode rhs)) = .left .unit :=
  subtract_invalid width lhs rhs (by omega)

theorem zero_width_subtract :
    (subtract 0).meaning (.pair (encode []) (encode [])) =
      .right (encodeSum (false, [])) := rfl

private theorem optional_sum_some (result : Option (Bool × List Bool)) (expected : Bool × List Bool) :
    Library.optional (result.map encodeSum) = Checked.right (encodeSum expected) ↔
      result = some expected := by
  cases result with
  | none =>
    constructor
    · intro equal
      have raw := congrArg Subtype.val equal
      cases raw
    · intro equal
      cases equal
  | some actual =>
    constructor
    · intro equal
      have encoded : encodeSum actual = encodeSum expected := by
        have raw := congrArg Subtype.val equal
        have rawEqual : (encodeSum actual).val = (encodeSum expected).val := by injection raw
        exact Subtype.ext rawEqual
      have firstEqual := congrArg (fun v : Checked sumResult => decodeBit v.parts.1) encoded
      have secondEqual := congrArg (fun v : Checked sumResult => decode v.parts.2) encoded
      erw [Checked.parts_pair, Checked.parts_pair] at firstEqual secondEqual
      have actualEqual : actual = expected := by
        apply Prod.ext
        · simpa [encodeSum] using firstEqual
        · simpa [encodeSum] using secondEqual
      exact congrArg some actualEqual
    · intro equal
      cases equal
      rfl

/-- The flag and conservation law concern the actual successful output. -/
theorem subtract_success_exact (width : Nat) (lhs rhs result : List Bool) (borrow : Bool)
    (success : (subtract width).meaning (.pair (encode lhs) (encode rhs)) =
      .right (encodeSum (borrow, result))) :
    lhs.length = width ∧ rhs.length = width ∧ result.length = width ∧
      value result + value rhs = value lhs + bitValue borrow * 2 ^ width ∧
      (borrow = true ↔ value lhs < value rhs) := by
  rw [subtract_spec, optional_sum_some] at success
  exact checkedSubtractModel_success width lhs rhs (borrow, result) success

theorem subtract_success_checked (width : Nat) (input : Checked (.product word word))
    (result : Checked sumResult)
    (success : (subtract width).meaning input = .right result) :
    (decode input.parts.1).length = width ∧ (decode input.parts.2).length = width ∧
      (decode result.parts.2).length = width ∧
      value (decode result.parts.2) + value (decode input.parts.2) =
        value (decode input.parts.1) + bitValue (decodeBit result.parts.1) * 2 ^ width ∧
      (decodeBit result.parts.1 = true ↔
        value (decode input.parts.1) < value (decode input.parts.2)) := by
  have resultEta : encodeSum (decodeBit result.parts.1, decode result.parts.2) = result := by
    simp only [encodeSum, boolean_decodeBit, encode_decode]
    obtain ⟨raw, typed⟩ := result
    cases typed
    rfl
  rw [subtract_checked_input, ← resultEta, optional_sum_some] at success
  exact checkedSubtractModel_success width _ _ _ success

/-- Logical CEK steps and cumulative cells, not native timing/allocations. -/
theorem subtract_executes (width : Nat) (input : Checked (.product word word))
    (world : World [] .unit) :
    evaluate ((subtract width).steps input + extraSteps)
      ((subtract width).cells input + extraCells)
      (subtract width).code (Environment.empty.cons input) world =
      .success (Library.optional
        ((checkedSubtractModel width (decode input.parts.1) (decode input.parts.2)).map encodeSum))
        world extraSteps extraCells := by
  rw [← subtract_checked_input]
  exact ((subtract width).correct input world).execute

def definition (width : Nat) :
    Module.Definition (PureFunction (.product word word) (.option sumResult)) :=
  ⟨⟨"binary-word.subtract-with-borrow", 1⟩, subtract width⟩

def specification (width : Nat) :
    Module.Specification (PureFunction (.product word word) (.option sumResult)) :=
  ⟨⟨"binary-word.subtract-with-borrow-exact", 1⟩, fun function => ∀ input,
    function.meaning input = Library.optional
      ((checkedSubtractModel width (decode input.parts.1) (decode input.parts.2)).map encodeSum)⟩

theorem certificate (width : Nat) : Module.Certificate True (specification width) (definition width) :=
  ⟨fun _ => subtract_checked_input width⟩

def client (width : Nat) :=
  Module.importDefinition (definition width) (specification width) (certificate width) True.intro

theorem client_spec (width : Nat) (input : Checked (.product word word)) :
    (client width).val.meaning input = Library.optional
      ((checkedSubtractModel width (decode input.parts.1) (decode input.parts.2)).map encodeSum) :=
  (client width).property.2 input

theorem client_executes (width : Nat) (input : Checked (.product word word)) (world : World [] .unit) :
    evaluate ((client width).val.steps input + extraSteps) ((client width).val.cells input + extraCells)
      (client width).val.code (Environment.empty.cons input) world =
      .success (Library.optional
        ((checkedSubtractModel width (decode input.parts.1) (decode input.parts.2)).map encodeSum))
        world extraSteps extraCells := by
  rw [← client_spec]
  exact ((client width).val.correct input world).execute

end Ral.Library.BinarySubtract
