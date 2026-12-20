import Ral.BinaryMultiplyData
import Ral.BinaryWord
import Ral.BinaryZip
import Ral.Module

namespace Ral.Library.BinaryMultiply

open PureTerm Binary

private def appendWordBody : PureTerm [.product word word] word :=
  sequenceFold (first (ref .zero)) (Library.appendBody .boolean)

private theorem appendWordBody_spec (lhs rhs : List Bool) :
    (appendWordBody.run (Environment.empty.cons (.pair (encode lhs) (encode rhs)))).value =
      encode (lhs ++ rhs) := by
  change (Library.append .boolean).meaning (.pair (encode lhs) (encode rhs)) = _
  simpa only [encode, List.map_append] using
    Library.append_spec (lhs.map boolean) (rhs.map boolean)

private def addPairsBody : PureTerm [.list bitPair] sumResult :=
  sequenceFold (ref .zero) (Binary.addBody [.list bitPair])

private theorem addPairsBody_spec (bits : List (Bool × Bool)) :
    (addPairsBody.run (Environment.empty.cons (encodePairs bits))).value =
      encodeSum (addModel bits) := addPairs_spec bits

/-- The carry becomes the leading output bit, so addition is exact. -/
private def wideAddBody : PureTerm [.product word word] (.option word) :=
  cases (call BinaryZip.zipBody.toFunction (ref .zero))
    (left (literal .unit))
    (bind (call addPairsBody.toFunction (ref .zero))
      (right (sequenceCons (first (ref .zero)) (second (ref .zero)))))

set_option backward.isDefEq.respectTransparency.types false in
private theorem wideAddBody_spec (width : Nat) (lhs rhs : List Bool)
    (leftWidth : lhs.length = width) (rightWidth : rhs.length = width) :
    (wideAddBody.run (Environment.empty.cons (.pair (encode lhs) (encode rhs)))).value =
      .right (encode (wideAdd lhs rhs)) := by
  simp only [wideAddBody, cases_value, call_value, toFunction_meaning, ref_value, Environment.cons]
  erw [BinaryZip.zipBody_valid lhs rhs (leftWidth.trans rightWidth.symm)]
  change Checked.right (Checked.roll (Checked.right (Checked.pair
    (addPairsBody.run (Environment.empty.cons (encodePairs (lhs.zip rhs)))).value.parts.1
    (addPairsBody.run (Environment.empty.cons (encodePairs (lhs.zip rhs)))).value.parts.2)) :
      Checked word) = _
  rw [addPairsBody_spec]
  rfl

private def shiftAddBody (suffix : Nat) :
    PureTerm [.product word word] (.option word) :=
  call wideAddBody.toFunction
    (pair (call appendWordBody.toFunction
      (pair (first (ref .zero)) (literal (encode (zeros suffix)))))
      (second (ref .zero)))

private theorem shiftAddBody_spec (suffix width : Nat) (rhs acc : List Bool)
    (rightWidth : rhs.length = width) (partialWidth : acc.length = suffix + width) :
    ((shiftAddBody suffix).run
      (Environment.empty.cons (.pair (encode rhs) (encode acc)))).value =
      .right (encode (wideAdd (rhs ++ zeros suffix) acc)) := by
  simp only [shiftAddBody, call_value, toFunction_meaning, pair_value, first_value, second_value,
    ref_value, literal_value, Environment.cons, Checked.parts_pair]
  rw [appendWordBody_spec]
  exact wideAddBody_spec _ _ _ (by simp [rightWidth, Nat.add_comm]) partialWidth

private def rowStepBody (suffix : Nat) :
    PureTerm [.product .boolean (.product word word)] (.option word) :=
  cases (first (ref .zero))
    (call (shiftAddBody suffix).toFunction (second (ref (.successor .zero))))
    (right (sequenceCons (literal (boolean false))
      (second (second (ref (.successor .zero))))))

set_option backward.isDefEq.respectTransparency.types false in
private theorem rowStepBody_spec (suffix width : Nat) (bit : Bool) (rhs acc : List Bool)
    (rightWidth : rhs.length = width) (partialWidth : acc.length = suffix + width) :
    ((rowStepBody suffix).run (Environment.empty.cons
      (.pair (boolean bit) (.pair (encode rhs) (encode acc))))).value =
      .right (encode (if bit then wideAdd (rhs ++ zeros suffix) acc else false :: acc)) := by
  cases bit with
  | false => rfl
  | true =>
    simp only [rowStepBody, cases_value, first_value, ref_value, Environment.cons,
      Checked.parts_pair, boolean_true, call_value, toFunction_meaning, second_value]
    erw [shiftAddBody_spec suffix width rhs acc rightWidth partialWidth]
    rfl

/-- Width-specialized schoolbook rows. Recursion is on the number of bits;
    literals contain only zero padding, never a precomputed product. -/
private def rowsBody : (rows width : Nat) → PureTerm [.product word word] (.option word)
  | 0, width => right (literal (encode (zeros width)))
  | rows + 1, width =>
    cases (unroll (first (ref .zero)))
      (left (literal .unit))
      (cases (call (rowsBody rows width).toFunction
        (pair (second (ref .zero)) (second (ref (.successor .zero)))))
        (left (literal .unit))
        (call (rowStepBody rows).toFunction
          (pair (first (ref (.successor .zero)))
            (pair (second (ref (.successor (.successor .zero)))) (ref .zero)))))

set_option backward.isDefEq.respectTransparency.types false in
private theorem rowsBody_spec (rows width : Nat) (lhs rhs : List Bool)
    (leftWidth : lhs.length = rows) (rightWidth : rhs.length = width) :
    ((rowsBody rows width).run (Environment.empty.cons (.pair (encode lhs) (encode rhs)))).value =
      .right (encode (multiplyModel lhs rhs)) := by
  induction rows generalizing lhs with
  | zero =>
    have empty : lhs = [] := by cases lhs <;> simp_all
    subst lhs
    simp only [rowsBody, right_value, literal_value, multiplyModel, rightWidth]
  | succ rows ih =>
    cases lhs with
    | nil => simp at leftWidth
    | cons bit rest =>
      have restWidth : rest.length = rows := by simpa using leftWidth
      have recursive := ih rest restWidth
      simp only [rowsBody, cases_value, unroll_value, first_value, second_value,
        ref_value, call_value, toFunction_meaning, pair_value, Environment.cons,
        encode, List.map_cons, sequence, Checked.unroll, Checked.branch, Checked.parts,
        Checked.pair, Checked.roll, Checked.right, Binary.word, Ty.list, Ty.boolean,
        Ty.option, Desc.instantiate]
      erw [recursive]
      simp only [Checked.right]
      erw [rowStepBody_spec rows width bit rhs (multiplyModel rest rhs) rightWidth
        (by rw [multiplyModel_length, restWidth, rightWidth])]
      simp only [multiplyModel, restWidth] <;> rfl

/-- Reject both short and long operands before running any product rows. -/
def multiplyBody (width : Nat) : PureTerm [.product word word] (.option word) :=
  cases (call (zipBody width).toFunction (ref .zero))
    (left (literal .unit))
    (call (rowsBody width width).toFunction (ref (.successor .zero)))

def multiply (width : Nat) : PureFunction (.product word word) (.option word) :=
  (multiplyBody width).toFunction

theorem multiply_meaning_exact (width : Nat) (input : Checked (.product word word)) :
    (multiply width).meaning input =
      ((multiplyBody width).run (Environment.empty.cons input)).value := rfl

theorem multiply_steps_exact (width : Nat) (input : Checked (.product word word)) :
    (multiply width).steps input =
      ((multiplyBody width).run (Environment.empty.cons input)).steps := rfl

theorem multiply_cells_exact (width : Nat) (input : Checked (.product word word)) :
    (multiply width).cells input =
      ((multiplyBody width).run (Environment.empty.cons input)).cells := rfl

set_option backward.isDefEq.respectTransparency.types false in
theorem multiply_spec (width : Nat) (lhs rhs : List Bool) :
    (multiply width).meaning (.pair (encode lhs) (encode rhs)) =
      Library.optional ((checkedMultiplyModel width lhs rhs).map encode) := by
  simp only [multiply, toFunction_meaning, multiplyBody, cases_value, call_value,
    ref_value, Environment.cons]
  erw [zipBody_spec width lhs rhs]
  by_cases widths : lhs.length = width ∧ rhs.length = width
  · rw [zipModel_valid width lhs rhs widths.1 widths.2,
      checkedMultiplyModel_valid width lhs rhs widths.1 widths.2]
    exact rowsBody_spec width width lhs rhs widths.1 widths.2
  · have invalid : lhs.length ≠ width ∨ rhs.length ≠ width := by omega
    rw [zipModel_invalid width lhs rhs invalid,
      checkedMultiplyModel_invalid width lhs rhs invalid]
    rfl

theorem multiply_checked (width : Nat) (lhs rhs : Checked word) :
    (multiply width).meaning (.pair lhs rhs) = Library.optional
      ((checkedMultiplyModel width (decode lhs) (decode rhs)).map encode) := by
  simpa only [encode_decode] using multiply_spec width (decode lhs) (decode rhs)

theorem multiply_checked_input (width : Nat) (input : Checked (.product word word)) :
    (multiply width).meaning input = Library.optional
      ((checkedMultiplyModel width (decode input.parts.1) (decode input.parts.2)).map encode) := by
  have eta : Checked.pair input.parts.1 input.parts.2 = input := by
    obtain ⟨raw, typed⟩ := input
    cases typed
    rfl
  simpa only [eta] using multiply_checked width input.parts.1 input.parts.2

theorem multiply_valid (width : Nat) (lhs rhs : List Bool)
    (leftWidth : lhs.length = width) (rightWidth : rhs.length = width) :
    (multiply width).meaning (.pair (encode lhs) (encode rhs)) =
      .right (encode (multiplyModel lhs rhs)) ∧
    (multiplyModel lhs rhs).length = 2 * width ∧
    value (multiplyModel lhs rhs) = value lhs * value rhs := by
  have model := checkedMultiplyModel_success width lhs rhs (multiplyModel lhs rhs)
    (checkedMultiplyModel_valid width lhs rhs leftWidth rightWidth)
  refine ⟨?_, model.2.2⟩
  rw [multiply_spec, checkedMultiplyModel_valid width lhs rhs leftWidth rightWidth]
  rfl

theorem multiply_invalid (width : Nat) (lhs rhs : List Bool)
    (invalid : lhs.length ≠ width ∨ rhs.length ≠ width) :
    (multiply width).meaning (.pair (encode lhs) (encode rhs)) = .left .unit := by
  rw [multiply_spec, checkedMultiplyModel_invalid width lhs rhs invalid]
  rfl

theorem zero_width_multiply :
    (multiply 0).meaning (.pair (encode []) (encode [])) = .right (encode []) := rfl

private theorem optional_word_some (result : Option (List Bool)) (expected : List Bool) :
    Library.optional (result.map encode) = Checked.right (encode expected) ↔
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
      have raw := congrArg Subtype.val equal
      have rawEqual : (encode actual).val = (encode expected).val := by injection raw
      exact congrArg some (encode_injective (Subtype.ext rawEqual))
    · intro equal
      cases equal
      rfl

/-- Width and ordinary Nat multiplication constrain the actual returned word. -/
theorem multiply_success_exact (width : Nat) (lhs rhs result : List Bool)
    (success : (multiply width).meaning (.pair (encode lhs) (encode rhs)) =
      .right (encode result)) :
    lhs.length = width ∧ rhs.length = width ∧ result.length = 2 * width ∧
      value result = value lhs * value rhs := by
  rw [multiply_spec, optional_word_some] at success
  exact checkedMultiplyModel_success width lhs rhs result success

theorem multiply_success_checked (width : Nat) (input : Checked (.product word word))
    (result : Checked word) (success : (multiply width).meaning input = .right result) :
    (decode input.parts.1).length = width ∧ (decode input.parts.2).length = width ∧
      (decode result).length = 2 * width ∧
      value (decode result) = value (decode input.parts.1) * value (decode input.parts.2) := by
  rw [multiply_checked_input, ← encode_decode result, optional_word_some] at success
  exact checkedMultiplyModel_success width _ _ _ success

/-- Exact logical CEK budgets, not a claim about native wall-clock costs. -/
theorem multiply_executes (width : Nat) (input : Checked (.product word word))
    (world : World [] .unit) :
    evaluate ((multiply width).steps input + extraSteps)
      ((multiply width).cells input + extraCells)
      (multiply width).code (Environment.empty.cons input) world =
      .success (Library.optional
        ((checkedMultiplyModel width (decode input.parts.1) (decode input.parts.2)).map encode))
        world extraSteps extraCells := by
  rw [← multiply_checked_input]
  exact ((multiply width).correct input world).execute

def definition (width : Nat) :
    Module.Definition (PureFunction (.product word word) (.option word)) :=
  ⟨⟨"binary-word.multiply-full", 1⟩, multiply width⟩

def specification (width : Nat) :
    Module.Specification (PureFunction (.product word word) (.option word)) :=
  ⟨⟨"binary-word.multiply-full-exact", 1⟩, fun function => ∀ input,
    function.meaning input = Library.optional
      ((checkedMultiplyModel width (decode input.parts.1) (decode input.parts.2)).map encode)⟩

theorem certificate (width : Nat) : Module.Certificate True (specification width) (definition width) :=
  ⟨fun _ => multiply_checked_input width⟩

def client (width : Nat) :=
  Module.importDefinition (definition width) (specification width) (certificate width) True.intro

theorem client_spec (width : Nat) (input : Checked (.product word word)) :
    (client width).val.meaning input = Library.optional
      ((checkedMultiplyModel width (decode input.parts.1) (decode input.parts.2)).map encode) :=
  (client width).property.2 input

theorem client_executes (width : Nat) (input : Checked (.product word word)) (world : World [] .unit) :
    evaluate ((client width).val.steps input + extraSteps) ((client width).val.cells input + extraCells)
      (client width).val.code (Environment.empty.cons input) world =
      .success (Library.optional
        ((checkedMultiplyModel width (decode input.parts.1) (decode input.parts.2)).map encode))
        world extraSteps extraCells := by
  rw [← client_spec]
  exact ((client width).val.correct input world).execute

end Ral.Library.BinaryMultiply
