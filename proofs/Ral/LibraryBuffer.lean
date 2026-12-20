import Ral.LibrarySequence
import Ral.BinaryNaturalAdd

namespace Ral.Library

open PureTerm

def bufferType (item : Ty) : Ty := .product BinaryNatural.type (.list item)

def buffer (capacity : Nat) (values : List (Checked item)) : Checked (bufferType item) :=
  .pair (BinaryNatural.encode capacity) (sequence values)

def BufferFits (capacity : Nat) (values : List (Checked item)) : Prop := values.length ≤ capacity

def emptyBuffer (item : Ty) : PureFunction BinaryNatural.type (bufferType item) :=
  (pair (ref .zero) (literal (sequence []))).toFunction

theorem emptyBuffer_spec (capacity : Nat) :
    (emptyBuffer item).meaning (BinaryNatural.encode capacity) =
      buffer capacity ([] : List (Checked item)) := rfl

theorem emptyBuffer_fits (capacity : Nat) : BufferFits capacity ([] : List (Checked item)) := Nat.zero_le capacity

private def indexedLengthBody (item : Ty) (context : List Ty) :
    PureTerm (.sum .unit (.product item (.product .nat BinaryNatural.type)) :: context)
      (.product .nat BinaryNatural.type) :=
  cases (ref .zero) (literal (.pair (.nat 0) BinaryNatural.zero))
    (pair (successor (first (second (ref .zero))))
      (call BinaryNatural.successor (second (second (ref .zero)))))

private theorem indexedLength_loop (env : Environment context) (values : List (Checked item)) :
    (sequenceFoldRun (indexedLengthBody item context) env values).value =
      .pair (.nat values.length) (BinaryNatural.encode values.length) := by
  induction values with
  | nil => rfl
  | cons head tail ih =>
    change Checked.pair
      (.nat ((sequenceFoldRun (indexedLengthBody item context) env tail).value.parts.1.asNat + 1))
      (BinaryNatural.successor.meaning
        (sequenceFoldRun (indexedLengthBody item context) env tail).value.parts.2) = _
    rw [ih]
    simp only [Checked.parts_pair, Checked.asNat_nat, BinaryNatural.successor_spec,
      List.length_cons]

/-- One content traversal supplies the genuine Nat index and the binary capacity
    operand. Neither result is computed from the capacity. -/
def indexedLength (item : Ty) :
    PureFunction (.list item) (.product .nat BinaryNatural.type) :=
  (sequenceFold (ref .zero) (indexedLengthBody item [.list item])).toFunction

theorem indexedLength_spec (values : List (Checked item)) :
    (indexedLength item).meaning (sequence values) =
      .pair (.nat values.length) (BinaryNatural.encode values.length) := by
  change (sequenceFoldRun (indexedLengthBody item [.list item])
    (Environment.empty.cons (sequence values)) (sequenceValues (sequence values))).value = _
  rw [sequenceValues_sequence]
  exact indexedLength_loop _ _

/-- Inspect lengths before constructing the appended sequence. The successful
    branch validates even an input representation whose existing length is invalid. -/
def bufferAppendCheck (item : Ty) : PureTerm [.product (bufferType item) (.list item)] .boolean :=
  call BinaryNatural.lessEqual (pair
    (call BinaryNaturalAdd.add (pair
      (call (BinaryNatural.length item) (second (first (ref .zero))))
      (call (BinaryNatural.length item) (second (ref .zero)))))
    (first (first (ref .zero))))

def bufferAppend (item : Ty) : PureFunction (.product (bufferType item) (.list item)) (.option (bufferType item)) :=
  (cases (bufferAppendCheck item)
    (right (pair (first (first (ref (.successor .zero))))
      (call (append item) (pair (second (first (ref (.successor .zero)))) (second (ref (.successor .zero)))))))
    (literal (Checked.left (b := bufferType item) .unit))).toFunction

set_option backward.isDefEq.respectTransparency.types false in
set_option backward.isDefEq.respectTransparency false in
theorem bufferAppendCheck_spec (capacity : Nat) (old chunk : List (Checked item)) :
    ((bufferAppendCheck item).run (Environment.empty.cons (.pair (buffer capacity old) (sequence chunk)))).value =
      boolean (decide (old.length + chunk.length ≤ capacity)) := by
  unfold bufferAppendCheck
  dsimp only [bufferType, buffer]
  simp only [call_value, pair_value, first_value, second_value,
    ref_value, Environment.cons, Checked.parts_pair]
  rw [BinaryNatural.length_spec, BinaryNatural.length_spec,
    BinaryNaturalAdd.add_checked, BinaryNatural.value_encode, BinaryNatural.value_encode,
    BinaryNatural.lessEqual_spec]

set_option backward.isDefEq.respectTransparency.types false in
theorem bufferAppend_spec (capacity : Nat) (old chunk : List (Checked item)) :
    (bufferAppend item).meaning (.pair (buffer capacity old) (sequence chunk)) =
      if old.length + chunk.length ≤ capacity then .right (buffer capacity (old ++ chunk)) else .left .unit := by
  simp only [bufferAppend, toFunction_meaning, cases_value]
  rw [bufferAppendCheck_spec]
  by_cases fits : old.length + chunk.length ≤ capacity
  · rw [ite_eq_left fits, show decide (old.length + chunk.length ≤ capacity) = true from decide_eq_true fits]
    change Checked.right (Checked.pair (BinaryNatural.encode capacity)
      ((append item).meaning (.pair (sequence old) (sequence chunk)))) = _
    rw [append_spec]
    rfl
  · rw [ite_eq_right fits, show decide (old.length + chunk.length ≤ capacity) = false from decide_eq_false fits]
    rfl

set_option backward.isDefEq.respectTransparency.types false in
theorem bufferAppend_preserves_bound (capacity : Nat) (old chunk output : List (Checked item))
    (accepted : (bufferAppend item).meaning (.pair (buffer capacity old) (sequence chunk)) =
      .right (buffer capacity output)) : BufferFits capacity output := by
  rw [bufferAppend_spec] at accepted
  split at accepted
  · rename_i fits
    have raw := congrArg Subtype.val accepted
    have same : sequence (old ++ chunk) = sequence output := by
      apply Subtype.ext
      exact Value.pair.inj (Value.right.inj raw) |>.2
    have values := sequence_injective same
    unfold BufferFits
    rw [← values, List.length_append]
    exact fits
  · have raw := congrArg Subtype.val accepted
    cases raw

set_option backward.isDefEq.respectTransparency.types false in
theorem bufferAppend_rejects_invalid (capacity : Nat) (old chunk : List (Checked item))
    (invalid : capacity < old.length) :
    (bufferAppend item).meaning (.pair (buffer capacity old) (sequence chunk)) = .left .unit := by
  rw [bufferAppend_spec, ite_eq_right (by omega)]

def bufferRead (item : Ty) : PureFunction (.product .nat (bufferType item)) (.option item) :=
  (call (index item) (pair (first (ref .zero)) (second (second (ref .zero))))).toFunction

theorem bufferRead_spec (position capacity : Nat) (values : List (Checked item)) :
    (bufferRead item).meaning (.pair (.nat position) (buffer capacity values)) = optional values[position]? :=
  index_spec position values

theorem bufferRead_within_capacity (position capacity : Nat) (values : List (Checked item))
    (value : Checked item) (fits : BufferFits capacity values)
    (accepted : (bufferRead item).meaning (.pair (.nat position) (buffer capacity values)) = .right value) :
    position < capacity := by
  rw [bufferRead_spec] at accepted
  cases found : values[position]? with
  | none =>
    rw [found] at accepted
    have impossible := congrArg Subtype.val accepted
    cases impossible
  | some result =>
    have inside := (List.getElem?_eq_some_iff.mp found).1
    exact Nat.lt_of_lt_of_le inside fits

/-- Range validation is a library contract, not a new machine scalar primitive. -/
def boundedNat (maximum : Nat) : PureFunction .nat (.option .nat) :=
  (cases (call lessEqual (pair (ref .zero) (literal (.nat maximum))))
    (right (ref (.successor .zero))) (literal (Checked.left (b := .nat) .unit))).toFunction

set_option backward.isDefEq.respectTransparency.types false in
theorem boundedNat_spec (maximum value : Nat) : (boundedNat maximum).meaning (.nat value) =
    if value ≤ maximum then .right (.nat value) else .left .unit := by
  simp only [boundedNat, toFunction_meaning, cases_value, call_value, pair_value, ref_value, literal_value,
    Environment.cons]
  rw [lessEqual_spec]
  by_cases fits : value ≤ maximum
  · rw [ite_eq_left fits, show decide (value ≤ maximum) = true from decide_eq_true fits]; rfl
  · rw [ite_eq_right fits, show decide (value ≤ maximum) = false from decide_eq_false fits]; rfl

def byte : PureFunction .nat (.option .nat) := boundedNat 255

theorem byte_spec (value : Nat) : byte.meaning (.nat value) =
    if value ≤ 255 then .right (.nat value) else .left .unit :=
  boundedNat_spec 255 value

end Ral.Library
