import Ral.FixedWordData
import Ral.BinaryWord
import Ral.FixedWordAdd
import Ral.Module

set_option backward.isDefEq.respectTransparency.types false

namespace Ral.Library.FixedWord

open PureTerm

def toWordBody : (width : Nat) → PureTerm [type width] Binary.word
  | 0 => literal (Binary.encode [])
  | width + 1 => sequenceCons (first (ref .zero))
      (call (toWordBody width).toFunction (second (ref .zero)))

def toWord (width : Nat) : PureFunction (type width) Binary.word :=
  (toWordBody width).toFunction

def fromWordBody : (width : Nat) → PureTerm [Binary.word] (.option (type width))
  | 0 => cases (unroll (ref .zero)) (right (literal .unit)) (left (literal .unit))
  | width + 1 => cases (unroll (ref .zero)) (left (literal .unit))
      (cases (call (fromWordBody width).toFunction (second (ref .zero)))
        (left (literal .unit))
        (right (pair (first (ref (.successor .zero))) (ref .zero))))

def fromWord (width : Nat) : PureFunction Binary.word (.option (type width)) :=
  (fromWordBody width).toFunction

/-- Direct structural zip: no temporary lhs/rhs word lists are constructed. -/
def zipBody : (width : Nat) →
    PureTerm [.product (type width) (type width)] (.list Binary.bitPair)
  | 0 => literal (Binary.encodePairs [])
  | width + 1 => sequenceCons
      (pair (first (first (ref .zero))) (first (second (ref .zero))))
      (call (zipBody width).toFunction
        (pair (second (first (ref .zero))) (second (second (ref .zero)))))

def zipPairs (width : Nat) :
    PureFunction (.product (type width) (type width)) (.list Binary.bitPair) :=
  (zipBody width).toFunction

set_option backward.isDefEq.respectTransparency.types false in
theorem toWordBody_spec (width : Nat) (x : Checked (type width)) :
    ((toWordBody width).run (Environment.empty.cons x)).value = Binary.encode (decode width x) := by
  induction width with
  | zero => rfl
  | succ width ih =>
    simp only [toWordBody, sequenceCons, call, toFunction, first, second, ref, roll,
      right, pair, Environment.cons]
    erw [ih]
    simp only [decode, Binary.encode, List.map, sequence, Binary.boolean_decodeBit]
    rfl

set_option backward.isDefEq.respectTransparency.types false in
theorem fromWordBody_spec (width : Nat) (bits : List Bool) :
    ((fromWordBody width).run (Environment.empty.cons (Binary.encode bits))).value =
      Library.optional (encode width bits) := by
  induction width generalizing bits with
  | zero => cases bits <;> rfl
  | succ width ih =>
    cases bits with
    | nil => rfl
    | cons b bs =>
      simp only [fromWordBody, PureTerm.cases, unroll, first, second, ref, call, toFunction,
        literal, left, right, pair, Environment.cons, Binary.encode, List.map,
        sequence, Checked.parts, Checked.unroll, Checked.branch, Checked.pair,
        Checked.roll, Checked.right, Binary.word, Ty.list, Ty.boolean, Ty.option,
        Desc.instantiate]
      erw [ih]
      change _ = Library.optional ((encode width bs).map (fun tail => .pair (boolean b) tail))
      cases encode width bs <;> rfl

set_option backward.isDefEq.respectTransparency.types false in
theorem zipBody_spec (width : Nat) (lhs rhs : Checked (type width)) :
    ((zipBody width).run (Environment.empty.cons (.pair lhs rhs))).value =
      Binary.encodePairs (pairs width lhs rhs) := by
  induction width with
  | zero => rfl
  | succ width ih =>
    simp only [zipBody, sequenceCons, call, toFunction, first, second, ref, roll,
      right, pair, Environment.cons]
    erw [ih]
    simp only [pairs, decode, List.zip_cons_cons, Binary.encodePairs, List.map,
      sequence, Binary.encodePair, Binary.boolean_decodeBit]
    rfl

theorem toWord_spec (width : Nat) (x : Checked (type width)) :
    (toWord width).meaning x = Binary.encode (decode width x) := toWordBody_spec width x

theorem fromWord_spec (width : Nat) (bits : List Bool) :
    (fromWord width).meaning (Binary.encode bits) = Library.optional (encode width bits) :=
  fromWordBody_spec width bits

theorem fromWord_checked (width : Nat) (x : Checked Binary.word) :
    (fromWord width).meaning x = Library.optional (encode width (Binary.decode x)) := by
  simpa only [Binary.encode_decode] using fromWord_spec width (Binary.decode x)

theorem fromWord_toWord (width : Nat) (x : Checked (type width)) :
    (fromWord width).meaning ((toWord width).meaning x) = .right x := by
  rw [toWord_spec, fromWord_spec, encode_decode]
  rfl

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

theorem fromWord_rejects (width : Nat) (x : Checked Binary.word) :
    (fromWord width).meaning x = .left .unit ↔ (Binary.decode x).length ≠ width := by
  rw [fromWord_checked, optional_none]
  exact encode_none_iff width (Binary.decode x)

theorem toWord_fromWord (width : Nat) (x : Checked Binary.word) (result : Checked (type width))
    (success : (fromWord width).meaning x = .right result) :
    (toWord width).meaning result = x := by
  rw [fromWord_checked] at success
  cases h : encode width (Binary.decode x) with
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
    rw [toWord_spec, decode_encode width _ result h, Binary.encode_decode]

theorem zipPairs_spec (width : Nat) (lhs rhs : Checked (type width)) :
    (zipPairs width).meaning (.pair lhs rhs) = Binary.encodePairs (pairs width lhs rhs) :=
  zipBody_spec width lhs rhs

def compare (width : Nat) :
    PureFunction (.product (type width) (type width)) Binary.ordering :=
  (zipPairs width).compose Binary.comparePairs

private def equalOrdering : PureFunction Binary.ordering .boolean :=
  (cases (ref .zero) (literal (boolean false))
    (cases (ref .zero) (literal (boolean true)) (literal (boolean false)))).toFunction

private def lessEqualOrdering : PureFunction Binary.ordering .boolean :=
  (cases (ref .zero) (literal (boolean true))
    (cases (ref .zero) (literal (boolean true)) (literal (boolean false)))).toFunction

def equal (width : Nat) : PureFunction (.product (type width) (type width)) .boolean :=
  (compare width).compose equalOrdering

def lessEqual (width : Nat) : PureFunction (.product (type width) (type width)) .boolean :=
  (compare width).compose lessEqualOrdering

/-- Direct typed addition rejects the carry; no temporary list or width conversion. -/
def checkedAdd (width : Nat) :
    PureFunction (.product (type width) (type width)) (.option (type width)) :=
  (bind (call (carryAdd width) (ref .zero))
    (cases (first (ref .zero)) (left (literal .unit))
      (right (second (ref (.successor .zero)))))).toFunction

theorem compare_spec (width : Nat) (lhs rhs : Checked (type width)) :
    (compare width).meaning (.pair lhs rhs) = Binary.encodeOrdering (compareModel width lhs rhs) := by
  rw [compare, PureFunction.compose_meaning, zipPairs_spec, Binary.comparePairs_spec]
  rfl

theorem compare_numeric (width : Nat) (lhs rhs : Checked (type width)) :
    (compareModel width lhs rhs = .lt ↔ value width lhs < value width rhs) ∧
    (compareModel width lhs rhs = .eq ↔ value width lhs = value width rhs) ∧
    (compareModel width lhs rhs = .gt ↔ value width rhs < value width lhs) :=
  compareModel_numeric width lhs rhs

theorem equal_spec (width : Nat) (lhs rhs : Checked (type width)) :
    (equal width).meaning (.pair lhs rhs) = boolean (decide (value width lhs = value width rhs)) := by
  rw [equal, PureFunction.compose_meaning, compare_spec]
  have numeric := compareModel_numeric width lhs rhs
  cases h : compareModel width lhs rhs <;> simp [h] at numeric <;>
    simp [equalOrdering, Binary.encodeOrdering, numeric] <;> rfl

theorem lessEqual_spec (width : Nat) (lhs rhs : Checked (type width)) :
    (lessEqual width).meaning (.pair lhs rhs) = boolean (decide (value width lhs ≤ value width rhs)) := by
  rw [lessEqual, PureFunction.compose_meaning, compare_spec]
  have numeric := compareModel_numeric width lhs rhs
  cases h : compareModel width lhs rhs with
  | lt =>
    have bound : value width lhs ≤ value width rhs := Nat.le_of_lt (numeric.1.mp h)
    simp [lessEqualOrdering, Binary.encodeOrdering, bound]; rfl
  | eq =>
    have bound : value width lhs ≤ value width rhs := Nat.le_of_eq (numeric.2.1.mp h)
    simp [lessEqualOrdering, Binary.encodeOrdering, bound]; rfl
  | gt =>
    have bound : ¬ value width lhs ≤ value width rhs := Nat.not_le_of_gt (numeric.2.2.mp h)
    simp [lessEqualOrdering, Binary.encodeOrdering, bound]; rfl

theorem checkedAdd_spec (width : Nat) (lhs rhs : Checked (type width)) :
    (checkedAdd width).meaning (.pair lhs rhs) = Library.optional (checkedAddModel width lhs rhs) := by
  have parts := carryAdd_parts width lhs rhs
  have carry :
      ((carryAdd width).meaning (.pair lhs rhs)).parts.1 = boolean (addModel width lhs rhs).1 := by
    calc
      _ = boolean (Binary.decodeBit ((carryAdd width).meaning (.pair lhs rhs)).parts.1) :=
        (Binary.boolean_decodeBit _).symm
      _ = _ := congrArg boolean parts.1
  have encoded : encode width (addModel width lhs rhs).2 =
      some ((carryAdd width).meaning (.pair lhs rhs)).parts.2 := by
    rw [← parts.2, encode_decode]
  simp only [checkedAdd, toFunction_meaning, bind_value, call_value, ref_value, Environment.cons,
    cases_value, first_value, second_value, left_value, right_value, literal_value]
  simp only [type, Ty.boolean]
  erw [carry]
  cases flag : (addModel width lhs rhs).1 <;>
    simp [checkedAddModel, flag, encoded, Library.optional, boolean,
      Checked.branch_left, Checked.branch_right] <;> rfl

theorem checkedAdd_overflow (width : Nat) (lhs rhs : Checked (type width)) :
    (checkedAdd width).meaning (.pair lhs rhs) = .left .unit ↔
      2 ^ width ≤ value width lhs + value width rhs := by
  rw [checkedAdd_spec, optional_none]
  exact checkedAddModel_overflow width lhs rhs

theorem checkedAdd_exact (width : Nat) (lhs rhs result : Checked (type width))
    (success : (checkedAdd width).meaning (.pair lhs rhs) = .right result) :
    value width result = value width lhs + value width rhs := by
  rw [checkedAdd_spec] at success
  cases h : checkedAddModel width lhs rhs with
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
    exact checkedAddModel_exact width lhs rhs result h

theorem checkedAdd_success_iff (width : Nat) (lhs rhs : Checked (type width)) :
    (∃ result, (checkedAdd width).meaning (.pair lhs rhs) = .right result ∧
      value width result = value width lhs + value width rhs) ↔
      value width lhs + value width rhs < 2 ^ width := by
  constructor
  · rintro ⟨result, success, exactValue⟩
    rw [← exactValue]
    exact value_bound width result
  · intro bound
    have notOverflow : checkedAddModel width lhs rhs ≠ none := by
      intro h
      have := (checkedAddModel_overflow width lhs rhs).mp h
      omega
    cases h : checkedAddModel width lhs rhs with
    | none => exact False.elim (notOverflow h)
    | some result =>
      refine ⟨result, ?_, checkedAddModel_exact width lhs rhs result h⟩
      rw [checkedAdd_spec, h]
      rfl

private theorem checked_unit (x : Checked (type 0)) : x = .unit := by
  obtain ⟨raw, typed⟩ := x
  cases typed
  rfl

theorem zero_width_compare (lhs rhs : Checked (type 0)) :
    (compare 0).meaning (.pair lhs rhs) = Binary.encodeOrdering .eq := by
  rw [compare_spec]
  rfl

theorem zero_width_add (lhs rhs : Checked (type 0)) :
    (checkedAdd 0).meaning (.pair lhs rhs) = .right .unit := by
  rw [checkedAdd_spec]
  rfl

theorem zero_width_equal (lhs rhs : Checked (type 0)) :
    (equal 0).meaning (.pair lhs rhs) = boolean true := by rw [equal_spec]; rfl

theorem zero_width_lessEqual (lhs rhs : Checked (type 0)) :
    (lessEqual 0).meaning (.pair lhs rhs) = boolean true := by rw [lessEqual_spec]; rfl

theorem toWord_executes (width : Nat) (input : Checked (type width)) (world : World [] .unit) :
    evaluate ((toWord width).steps input + extraSteps) ((toWord width).cells input + extraCells)
      (toWord width).code (Environment.empty.cons input) world =
      .success (Binary.encode (decode width input)) world extraSteps extraCells := by
  rw [← toWord_spec]
  exact ((toWord width).correct input world).execute

theorem fromWord_executes (width : Nat) (input : Checked Binary.word) (world : World [] .unit) :
    evaluate ((fromWord width).steps input + extraSteps) ((fromWord width).cells input + extraCells)
      (fromWord width).code (Environment.empty.cons input) world =
      .success (Library.optional (encode width (Binary.decode input))) world extraSteps extraCells := by
  rw [← fromWord_checked]
  exact ((fromWord width).correct input world).execute

/-- All public operators preserve the pure world and unused logical credits. -/
theorem operation_executes (function : PureFunction a b) (input : Checked a) (world : World [] .unit) :
    evaluate (function.steps input + extraSteps) (function.cells input + extraCells)
      function.code (Environment.empty.cons input) world =
      .success (function.meaning input) world extraSteps extraCells :=
  (function.correct input world).execute

/-- Arbitrary checked pair inputs are covered, not only a host constructor API. -/
theorem checkedAdd_checked_input (width : Nat)
    (input : Checked (.product (type width) (type width))) :
    (checkedAdd width).meaning input =
      Library.optional (checkedAddModel width input.parts.1 input.parts.2) := by
  have eta : Checked.pair input.parts.1 input.parts.2 = input := by
    obtain ⟨raw, typed⟩ := input
    cases typed
    rfl
  rw [← checkedAdd_spec, eta]

theorem checkedAdd_executes (width : Nat)
    (input : Checked (.product (type width) (type width))) (world : World [] .unit) :
    evaluate ((checkedAdd width).steps input + extraSteps)
      ((checkedAdd width).cells input + extraCells)
      (checkedAdd width).code (Environment.empty.cons input) world =
      .success (Library.optional (checkedAddModel width input.parts.1 input.parts.2))
        world extraSteps extraCells := by
  rw [← checkedAdd_checked_input]
  exact ((checkedAdd width).correct input world).execute

theorem compare_executes (width : Nat) (lhs rhs : Checked (type width)) (world : World [] .unit) :
    evaluate ((compare width).steps (.pair lhs rhs) + extraSteps)
      ((compare width).cells (.pair lhs rhs) + extraCells)
      (compare width).code (Environment.empty.cons (.pair lhs rhs)) world =
      .success (Binary.encodeOrdering (compareModel width lhs rhs)) world extraSteps extraCells := by
  rw [← compare_spec]
  exact ((compare width).correct (.pair lhs rhs) world).execute

theorem equal_executes (width : Nat) (lhs rhs : Checked (type width)) (world : World [] .unit) :
    evaluate ((equal width).steps (.pair lhs rhs) + extraSteps)
      ((equal width).cells (.pair lhs rhs) + extraCells)
      (equal width).code (Environment.empty.cons (.pair lhs rhs)) world =
      .success (boolean (decide (value width lhs = value width rhs))) world extraSteps extraCells := by
  rw [← equal_spec]
  exact ((equal width).correct (.pair lhs rhs) world).execute

theorem lessEqual_executes (width : Nat) (lhs rhs : Checked (type width)) (world : World [] .unit) :
    evaluate ((lessEqual width).steps (.pair lhs rhs) + extraSteps)
      ((lessEqual width).cells (.pair lhs rhs) + extraCells)
      (lessEqual width).code (Environment.empty.cons (.pair lhs rhs)) world =
      .success (boolean (decide (value width lhs ≤ value width rhs))) world extraSteps extraCells := by
  rw [← lessEqual_spec]
  exact ((lessEqual width).correct (.pair lhs rhs) world).execute

/-- These identities expose the single shared recursive run at each boundary. -/
theorem toWord_run_exact (width : Nat) (input : Checked (type width)) :
    ((toWord width).meaning input, (toWord width).steps input, (toWord width).cells input) =
      (let result := (toWordBody width).run (Environment.empty.cons input)
       (result.value, result.steps, result.cells)) := rfl

theorem fromWord_run_exact (width : Nat) (input : Checked Binary.word) :
    ((fromWord width).meaning input, (fromWord width).steps input, (fromWord width).cells input) =
      (let result := (fromWordBody width).run (Environment.empty.cons input)
       (result.value, result.steps, result.cells)) := rfl

theorem zipPairs_run_exact (width : Nat)
    (input : Checked (.product (type width) (type width))) :
    ((zipPairs width).meaning input, (zipPairs width).steps input, (zipPairs width).cells input) =
      (let result := (zipBody width).run (Environment.empty.cons input)
       (result.value, result.steps, result.cells)) := rfl

/-- A module carries the actual converters and arithmetic, not an abstract oracle. -/
structure Operations (width : Nat) where
  toWord : PureFunction (type width) Binary.word
  fromWord : PureFunction Binary.word (.option (type width))
  compare : PureFunction (.product (type width) (type width)) Binary.ordering
  equal : PureFunction (.product (type width) (type width)) .boolean
  lessEqual : PureFunction (.product (type width) (type width)) .boolean
  checkedAdd : PureFunction (.product (type width) (type width)) (.option (type width))

def implementation (width : Nat) : Operations width :=
  ⟨toWord width, fromWord width, compare width, equal width, lessEqual width, checkedAdd width⟩

def definition (width : Nat) : Module.Definition (Operations width) :=
  ⟨⟨"fixed-word.structural-operations", 1⟩, implementation width⟩

def specification (width : Nat) : Module.Specification (Operations width) :=
  ⟨⟨"fixed-word.exact-operations", 1⟩, fun ops =>
    (∀ x, ops.toWord.meaning x = Binary.encode (decode width x)) ∧
    (∀ x, ops.fromWord.meaning x = Library.optional (encode width (Binary.decode x))) ∧
    (∀ lhs rhs, ops.compare.meaning (.pair lhs rhs) = Binary.encodeOrdering (compareModel width lhs rhs)) ∧
    (∀ lhs rhs, ops.equal.meaning (.pair lhs rhs) = boolean (decide (value width lhs = value width rhs))) ∧
    (∀ lhs rhs, ops.lessEqual.meaning (.pair lhs rhs) = boolean (decide (value width lhs ≤ value width rhs))) ∧
    (∀ lhs rhs, ops.checkedAdd.meaning (.pair lhs rhs) = Library.optional (checkedAddModel width lhs rhs))⟩

theorem certificate (width : Nat) : Module.Certificate True (specification width) (definition width) :=
  ⟨fun _ => ⟨toWord_spec width, fromWord_checked width, compare_spec width,
    equal_spec width, lessEqual_spec width, checkedAdd_spec width⟩⟩

def client (width : Nat) :=
  Module.importDefinition (definition width) (specification width) (certificate width) True.intro

theorem client_lessEqual_spec (width : Nat) (lhs rhs : Checked (type width)) :
    (client width).val.lessEqual.meaning (.pair lhs rhs) =
      boolean (decide (value width lhs ≤ value width rhs)) :=
  (client width).property.2.2.2.2.2.1 lhs rhs

theorem client_checkedAdd_spec (width : Nat) (lhs rhs : Checked (type width)) :
    (client width).val.checkedAdd.meaning (.pair lhs rhs) =
      Library.optional (checkedAddModel width lhs rhs) :=
  (client width).property.2.2.2.2.2.2 lhs rhs

/-- Strict comparison derives from the imported non-strict comparison; no addition
    of one to a maximum-valued clock is needed. -/
def lessThan (width : Nat) : PureFunction (.product (type width) (type width)) .boolean :=
  (cases (call (client width).val.lessEqual
      (pair (second (ref .zero)) (first (ref .zero))))
    (literal (boolean false)) (literal (boolean true))).toFunction

theorem lessThan_spec (width : Nat) (lhs rhs : Checked (type width)) :
    (lessThan width).meaning (.pair lhs rhs) =
      boolean (decide (value width lhs < value width rhs)) := by
  simp only [lessThan, toFunction_meaning, cases_value, call_value, pair_value, first_value,
    second_value, ref_value, Environment.cons, Checked.parts_pair, client_lessEqual_spec,
    literal_value]
  by_cases bound : value width rhs ≤ value width lhs
  · have denied : ¬ value width lhs < value width rhs := by omega
    simp [bound, denied, boolean, Checked.branch_left]
  · have allowed : value width lhs < value width rhs := by omega
    simp [bound, allowed, boolean, Checked.branch_right]

end Ral.Library.FixedWord
