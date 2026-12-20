import Ral.FixedWordData
import Ral.BinarySubtract
import Ral.Module

set_option backward.isDefEq.respectTransparency.types false

namespace Ral.Library.FixedWordSubtract

open PureTerm FixedWord

/-- Independent mathematical model; these lists never occur in the executable body. -/
def subtractModel (width : Nat) (lhs rhs : Checked (type width)) : Bool × List Bool :=
  BinarySubtract.subtractModel (pairs width lhs rhs)

theorem subtractModel_length (width : Nat) (lhs rhs : Checked (type width)) :
    (subtractModel width lhs rhs).2.length = width := by
  rw [subtractModel, BinarySubtract.subtractModel_length, pairs_length]

theorem subtractModel_conservation (width : Nat) (lhs rhs : Checked (type width)) :
    Binary.value (subtractModel width lhs rhs).2 + value width rhs =
      value width lhs + Binary.bitValue (subtractModel width lhs rhs).1 * 2 ^ width := by
  have projections := pairs_projections width lhs rhs
  simpa only [subtractModel, pairs_length, projections.1, projections.2, value] using
    BinarySubtract.subtractModel_conservation (pairs width lhs rhs)

theorem subtractModel_borrow_iff (width : Nat) (lhs rhs : Checked (type width)) :
    (subtractModel width lhs rhs).1 = true ↔ value width lhs < value width rhs := by
  have projections := pairs_projections width lhs rhs
  simpa only [subtractModel, projections.1, projections.2, value] using
    BinarySubtract.subtractModel_borrow_iff (pairs width lhs rhs)

theorem subtractModel_exact (width : Nat) (lhs rhs : Checked (type width))
    (noBorrow : (subtractModel width lhs rhs).1 = false) :
    Binary.value (subtractModel width lhs rhs).2 = value width lhs - value width rhs := by
  have projections := pairs_projections width lhs rhs
  simpa only [subtractModel, projections.1, projections.2, value] using
    BinarySubtract.subtractModel_exact (pairs width lhs rhs) noBorrow

/-- Direct MSB-first product traversal: the suffix supplies the incoming borrow.
    TRUE denotes borrow, not carry. No temporary zip, list, or width conversion. -/
def borrowSubtractBody : (width : Nat) →
    PureTerm [.product (type width) (type width)] (.product .boolean (type width))
  | 0 => literal (.pair (boolean false) .unit)
  | width + 1 =>
    bind (call (borrowSubtractBody width).toFunction
      (pair (second (first (ref .zero))) (second (second (ref .zero)))))
      (bind (call BinarySubtract.fullSubtractor
        (pair (first (first (ref (.successor .zero))))
          (pair (first (second (ref (.successor .zero)))) (first (ref .zero)))))
        (pair (first (ref .zero))
          (pair (second (ref .zero)) (second (ref (.successor .zero))))))

def borrowSubtract (width : Nat) :
    PureFunction (.product (type width) (type width)) (.product .boolean (type width)) :=
  (borrowSubtractBody width).toFunction

private theorem fullSubtractor_checked (a b borrow : Checked .boolean) :
    BinarySubtract.fullSubtractor.meaning (.pair a (.pair b borrow)) =
      Binary.encodePair (BinarySubtract.fullSubtractBit (Binary.decodeBit a) (Binary.decodeBit b)
        (Binary.decodeBit borrow)) := by
  simpa only [Binary.encodePair, Binary.boolean_decodeBit] using
    BinarySubtract.fullSubtractor_spec (Binary.decodeBit a) (Binary.decodeBit b)
      (Binary.decodeBit borrow)

private theorem borrowSubtractBody_succ (width : Nat) (lhs rhs : Checked (type (width + 1))) :
    ((borrowSubtractBody (width + 1)).run (Environment.empty.cons (.pair lhs rhs))).value =
      let tail := ((borrowSubtractBody width).run
        (Environment.empty.cons (.pair lhs.parts.2 rhs.parts.2))).value
      let next := BinarySubtract.fullSubtractor.meaning
        (.pair lhs.parts.1 (.pair rhs.parts.1 tail.parts.1))
      .pair next.parts.1 (.pair next.parts.2 tail.parts.2) := by
  simp only [borrowSubtractBody, bind_value, call_value, toFunction_meaning,
    pair_value, first_value, second_value, ref_value, type, Binary.bitPair,
    Environment.cons, Checked.parts_pair]

private theorem decode_pair (width : Nat) (head : Checked .boolean) (tail : Checked (type width)) :
    decode (width + 1) (.pair head tail) = Binary.decodeBit head :: decode width tail := rfl

/-- Both actual output projections agree with the independent subtraction model. -/
theorem borrowSubtractBody_parts (width : Nat) (lhs rhs : Checked (type width)) :
    let result := ((borrowSubtractBody width).run (Environment.empty.cons (.pair lhs rhs))).value
    Binary.decodeBit result.parts.1 = (subtractModel width lhs rhs).1 ∧
      decode width result.parts.2 = (subtractModel width lhs rhs).2 := by
  induction width with
  | zero => exact ⟨rfl, rfl⟩
  | succ width ih =>
    have tail := ih lhs.parts.2 rhs.parts.2
    simp only [borrowSubtractBody_succ, fullSubtractor_checked, Binary.encodePair,
      Checked.parts_pair, decode_pair, Binary.decodeBit_boolean]
    simp only [subtractModel, pairs, decode, List.zip_cons_cons, BinarySubtract.subtractModel,
      BinarySubtract.subtractBit] at tail ⊢
    rw [tail.1, tail.2]
    exact ⟨rfl, rfl⟩

theorem borrowSubtract_parts (width : Nat) (lhs rhs : Checked (type width)) :
    let result := (borrowSubtract width).meaning (.pair lhs rhs)
    Binary.decodeBit result.parts.1 = (subtractModel width lhs rhs).1 ∧
      decode width result.parts.2 = (subtractModel width lhs rhs).2 :=
  borrowSubtractBody_parts width lhs rhs

theorem borrowSubtract_conservation (width : Nat) (lhs rhs : Checked (type width)) :
    let result := (borrowSubtract width).meaning (.pair lhs rhs)
    value width result.parts.2 + value width rhs =
      value width lhs + Binary.bitValue (Binary.decodeBit result.parts.1) * 2 ^ width := by
  have parts := borrowSubtract_parts width lhs rhs
  dsimp only
  unfold value
  rw [parts.1, parts.2]
  exact subtractModel_conservation width lhs rhs

theorem borrowSubtract_underflow (width : Nat) (lhs rhs : Checked (type width)) :
    Binary.decodeBit ((borrowSubtract width).meaning (.pair lhs rhs)).parts.1 = true ↔
      value width lhs < value width rhs := by
  rw [(borrowSubtract_parts width lhs rhs).1]
  exact subtractModel_borrow_iff width lhs rhs

theorem borrowSubtract_exact (width : Nat) (lhs rhs : Checked (type width))
    (noBorrow : Binary.decodeBit ((borrowSubtract width).meaning (.pair lhs rhs)).parts.1 = false) :
    value width ((borrowSubtract width).meaning (.pair lhs rhs)).parts.2 =
      value width lhs - value width rhs := by
  have parts := borrowSubtract_parts width lhs rhs
  rw [parts.1] at noBorrow
  unfold value
  rw [parts.2]
  exact subtractModel_exact width lhs rhs noBorrow

/-- Checked mathematical semantics reject underflow instead of returning its residue. -/
def checkedSubtractModel (width : Nat) (lhs rhs : Checked (type width)) : Option (Checked (type width)) :=
  if (subtractModel width lhs rhs).1 then none else encode width (subtractModel width lhs rhs).2

theorem checkedSubtractModel_underflow (width : Nat) (lhs rhs : Checked (type width)) :
    checkedSubtractModel width lhs rhs = none ↔ value width lhs < value width rhs := by
  have length := subtractModel_length width lhs rhs
  have underflow := subtractModel_borrow_iff width lhs rhs
  cases borrow : (subtractModel width lhs rhs).1 with
  | false =>
    have safe : ¬ value width lhs < value width rhs := by
      intro h
      have impossible := underflow.mpr h
      rw [borrow] at impossible
      cases impossible
    simp only [checkedSubtractModel, borrow, Bool.false_eq_true, ↓reduceIte]
    rw [encode_none_iff]
    simp [length, safe]
  | true =>
    have bad := underflow.mp borrow
    simp [checkedSubtractModel, borrow, bad]

theorem checkedSubtractModel_exact (width : Nat) (lhs rhs result : Checked (type width))
    (success : checkedSubtractModel width lhs rhs = some result) :
    value width result = value width lhs - value width rhs := by
  cases borrow : (subtractModel width lhs rhs).1 with
  | true => simp [checkedSubtractModel, borrow] at success
  | false =>
    simp only [checkedSubtractModel, borrow, Bool.false_eq_true, ↓reduceIte] at success
    have decoded := decode_encode width _ result success
    simpa only [value, decoded] using subtractModel_exact width lhs rhs borrow

/-- One direct typed subtraction, followed by borrow rejection. A success never wraps. -/
def checkedSubtract (width : Nat) :
    PureFunction (.product (type width) (type width)) (.option (type width)) :=
  (bind (call (borrowSubtract width) (ref .zero))
    (cases (first (ref .zero)) (left (literal .unit))
      (right (second (ref (.successor .zero)))))).toFunction

theorem checkedSubtract_spec (width : Nat) (lhs rhs : Checked (type width)) :
    (checkedSubtract width).meaning (.pair lhs rhs) =
      Library.optional (checkedSubtractModel width lhs rhs) := by
  have parts := borrowSubtract_parts width lhs rhs
  have borrow : ((borrowSubtract width).meaning (.pair lhs rhs)).parts.1 =
      boolean (subtractModel width lhs rhs).1 := by
    calc
      _ = boolean (Binary.decodeBit ((borrowSubtract width).meaning (.pair lhs rhs)).parts.1) :=
        (Binary.boolean_decodeBit _).symm
      _ = _ := congrArg boolean parts.1
  have encoded : encode width (subtractModel width lhs rhs).2 =
      some ((borrowSubtract width).meaning (.pair lhs rhs)).parts.2 := by
    rw [← parts.2, encode_decode]
  simp only [checkedSubtract, toFunction_meaning, bind_value, call_value, ref_value, Environment.cons,
    cases_value, first_value, second_value, left_value, right_value, literal_value]
  simp only [Ty.boolean]
  erw [borrow]
  cases flag : (subtractModel width lhs rhs).1 <;>
    simp [checkedSubtractModel, flag, encoded, Library.optional, boolean,
      Checked.branch_left, Checked.branch_right] <;> rfl

private theorem pair_eta (input : Checked (.product a b)) :
    Checked.pair input.parts.1 input.parts.2 = input := by
  obtain ⟨raw, typed⟩ := input
  cases typed
  rfl

/-- Covers every checked product input, not only caller-supplied encoded literals. -/
theorem checkedSubtract_checked_input (width : Nat)
    (input : Checked (.product (type width) (type width))) :
    (checkedSubtract width).meaning input =
      Library.optional (checkedSubtractModel width input.parts.1 input.parts.2) := by
  simpa only [pair_eta] using checkedSubtract_spec width input.parts.1 input.parts.2

private theorem optional_none (result : Option (Checked a)) :
    Library.optional result = .left .unit ↔ result = none := by
  cases result with
  | none => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | some value =>
    constructor
    · intro equal
      have raw := congrArg Subtype.val equal
      cases raw
    · intro equal
      cases equal

theorem checkedSubtract_underflow (width : Nat) (lhs rhs : Checked (type width)) :
    (checkedSubtract width).meaning (.pair lhs rhs) = .left .unit ↔
      value width lhs < value width rhs := by
  rw [checkedSubtract_spec, optional_none]
  exact checkedSubtractModel_underflow width lhs rhs

theorem checkedSubtract_exact (width : Nat) (lhs rhs result : Checked (type width))
    (success : (checkedSubtract width).meaning (.pair lhs rhs) = .right result) :
    value width result = value width lhs - value width rhs := by
  rw [checkedSubtract_spec] at success
  cases h : checkedSubtractModel width lhs rhs with
  | none =>
    simp only [h, Library.optional] at success
    have raw := congrArg Subtype.val success
    cases raw
  | some y =>
    have same : y = result := by
      have raw := congrArg (fun z => z.val) success
      simp [h, Library.optional, Checked.right] at raw
      exact Subtype.ext raw
    subst y
    exact checkedSubtractModel_exact width lhs rhs result h

theorem checkedSubtract_success_iff (width : Nat) (lhs rhs : Checked (type width)) :
    (∃ result, (checkedSubtract width).meaning (.pair lhs rhs) = .right result ∧
      value width result = value width lhs - value width rhs) ↔
      value width rhs ≤ value width lhs := by
  constructor
  · rintro ⟨result, success, _⟩
    by_cases safe : value width rhs ≤ value width lhs
    · exact safe
    have underflow : value width lhs < value width rhs := by omega
    have rejected := (checkedSubtract_underflow width lhs rhs).mpr underflow
    rw [success] at rejected
    have raw := congrArg Subtype.val rejected
    cases raw
  · intro safe
    have notUnderflow : checkedSubtractModel width lhs rhs ≠ none := by
      intro h
      have := (checkedSubtractModel_underflow width lhs rhs).mp h
      omega
    cases h : checkedSubtractModel width lhs rhs with
    | none => exact False.elim (notUnderflow h)
    | some result =>
      refine ⟨result, ?_, checkedSubtractModel_exact width lhs rhs result h⟩
      rw [checkedSubtract_spec, h]
      rfl

theorem zero_width_borrowSubtract (lhs rhs : Checked (type 0)) :
    (borrowSubtract 0).meaning (.pair lhs rhs) = .pair (boolean false) .unit := rfl

theorem zero_width_checkedSubtract (lhs rhs : Checked (type 0)) :
    (checkedSubtract 0).meaning (.pair lhs rhs) = .right .unit := by
  rw [checkedSubtract_spec]
  rfl

/-- The pure execution preserves the world and returns all unused logical credits. -/
theorem borrowSubtract_executes (width : Nat)
    (input : Checked (.product (type width) (type width))) (world : World [] .unit) :
    evaluate ((borrowSubtract width).steps input + extraSteps)
      ((borrowSubtract width).cells input + extraCells)
      (borrowSubtract width).code (Environment.empty.cons input) world =
      .success ((borrowSubtract width).meaning input) world extraSteps extraCells :=
  ((borrowSubtract width).correct input world).execute

theorem checkedSubtract_executes (width : Nat)
    (input : Checked (.product (type width) (type width))) (world : World [] .unit) :
    evaluate ((checkedSubtract width).steps input + extraSteps)
      ((checkedSubtract width).cells input + extraCells)
      (checkedSubtract width).code (Environment.empty.cons input) world =
      .success (Library.optional (checkedSubtractModel width input.parts.1 input.parts.2))
        world extraSteps extraCells := by
  rw [← checkedSubtract_checked_input]
  exact ((checkedSubtract width).correct input world).execute

def definition (width : Nat) :
    Module.Definition (PureFunction (.product (type width) (type width)) (.option (type width))) :=
  ⟨⟨"fixed-word.direct-checked-subtract", 1⟩, checkedSubtract width⟩

def specification (width : Nat) :
    Module.Specification (PureFunction (.product (type width) (type width)) (.option (type width))) :=
  ⟨⟨"fixed-word.checked-subtract-exact", 1⟩, fun function => ∀ input,
    function.meaning input =
      Library.optional (checkedSubtractModel width input.parts.1 input.parts.2)⟩

theorem certificate (width : Nat) : Module.Certificate True (specification width) (definition width) :=
  ⟨fun _ => checkedSubtract_checked_input width⟩

def client (width : Nat) :=
  Module.importDefinition (definition width) (specification width) (certificate width) True.intro

theorem client_spec (width : Nat) (input : Checked (.product (type width) (type width))) :
    (client width).val.meaning input =
      Library.optional (checkedSubtractModel width input.parts.1 input.parts.2) :=
  (client width).property.2 input

theorem client_underflow (width : Nat) (input : Checked (.product (type width) (type width))) :
    (client width).val.meaning input = .left .unit ↔
      value width input.parts.1 < value width input.parts.2 := by
  rw [client_spec, optional_none]
  exact checkedSubtractModel_underflow width input.parts.1 input.parts.2

theorem client_exact (width : Nat) (input : Checked (.product (type width) (type width)))
    (result : Checked (type width))
    (success : (client width).val.meaning input = .right result) :
    value width result = value width input.parts.1 - value width input.parts.2 := by
  have same : (client width).val.meaning input =
      (checkedSubtract width).meaning (.pair input.parts.1 input.parts.2) := by
    rw [client_spec, checkedSubtract_spec]
  exact checkedSubtract_exact width input.parts.1 input.parts.2 result (same.symm.trans success)

theorem client_success_iff (width : Nat)
    (input : Checked (.product (type width) (type width))) :
    (∃ result, (client width).val.meaning input = .right result ∧
      value width result = value width input.parts.1 - value width input.parts.2) ↔
      value width input.parts.2 ≤ value width input.parts.1 := by
  have same : (client width).val.meaning input =
      (checkedSubtract width).meaning (.pair input.parts.1 input.parts.2) := by
    rw [client_spec, checkedSubtract_spec]
  rw [same]
  exact checkedSubtract_success_iff width input.parts.1 input.parts.2

theorem client_executes (width : Nat) (input : Checked (.product (type width) (type width)))
    (world : World [] .unit) :
    evaluate ((client width).val.steps input + extraSteps) ((client width).val.cells input + extraCells)
      (client width).val.code (Environment.empty.cons input) world =
      .success (Library.optional (checkedSubtractModel width input.parts.1 input.parts.2))
        world extraSteps extraCells := by
  rw [← client_spec]
  exact ((client width).val.correct input world).execute

end Ral.Library.FixedWordSubtract
