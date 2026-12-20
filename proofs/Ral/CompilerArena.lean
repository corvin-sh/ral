import Ral.LibraryBuffer

namespace Ral.Library

open PureTerm

/-- Append-only indexed storage. One shared content scan supplies the fresh Nat
    identifier and binary capacity operand; no unchecked address is dereferenced. -/
def arenaAllocate (item : Ty) : PureFunction (.product (bufferType item) item)
    (.option (.product .nat (bufferType item))) :=
  (bind (call (indexedLength item) (second (first (ref .zero))))
    (cases (call BinaryNatural.lessEqual (pair
      (call BinaryNatural.successor (second (ref .zero)))
      (first (first (ref (.successor .zero))))))
      (right (pair (first (ref (.successor .zero)))
        (pair (first (first (ref (.successor (.successor .zero)))))
          (call (append item) (pair (second (first (ref (.successor (.successor .zero)))))
            (sequenceCons (second (ref (.successor (.successor .zero)))) (literal (sequence []))))))))
      (literal (Checked.left (b := .product .nat (bufferType item)) .unit)))).toFunction

set_option backward.isDefEq.respectTransparency.types false in
set_option backward.isDefEq.respectTransparency false in
theorem arenaAllocate_spec (capacity : Nat) (old : List (Checked item)) (value : Checked item) :
    (arenaAllocate item).meaning (.pair (buffer capacity old) value) =
      if old.length < capacity then .right (.pair (.nat old.length) (buffer capacity (old ++ [value]))) else .left .unit := by
  simp only [arenaAllocate, toFunction_meaning, bind_value, call_value, cases_value, pair_value, first_value,
    second_value, successor_value, ref_value, bufferType, Environment.cons, buffer, Checked.parts_pair,
    indexedLength_spec, BinaryNatural.successor_spec, BinaryNatural.lessEqual_spec]
  by_cases fits : old.length < capacity
  · have allowed : decide (old.length + 1 ≤ capacity) = true := decide_eq_true (by omega)
    rw [allowed, ite_eq_left fits]
    change Checked.right (Checked.pair (.nat old.length) (Checked.pair (BinaryNatural.encode capacity)
      ((append item).meaning (.pair (sequence old) (sequence [value]))))) = _
    rw [append_spec]
  · have rejected : decide (old.length + 1 ≤ capacity) = false := decide_eq_false (by omega)
    rw [rejected, ite_eq_right fits]
    rfl

theorem arenaAllocated_fits (capacity : Nat) (old : List (Checked item)) (value : Checked item)
    (space : old.length < capacity) : BufferFits capacity (old ++ [value]) := by
  unfold BufferFits
  simp only [List.length_append, List.length_singleton]
  omega

theorem arenaAllocated_read (capacity : Nat) (old : List (Checked item)) (value : Checked item) :
    (bufferRead item).meaning (.pair (.nat old.length) (buffer capacity (old ++ [value]))) = .right value := by
  rw [bufferRead_spec, List.getElem?_concat_length]
  rfl

theorem arenaAllocated_preserves (capacity position : Nat) (old : List (Checked item)) (value : Checked item)
    (existing : position < old.length) :
    (bufferRead item).meaning (.pair (.nat position) (buffer capacity (old ++ [value]))) =
      (bufferRead item).meaning (.pair (.nat position) (buffer capacity old)) := by
  rw [bufferRead_spec, bufferRead_spec, List.getElem?_append_left existing]

set_option backward.isDefEq.respectTransparency.types false in
theorem arenaAllocate_full (capacity : Nat) (old : List (Checked item)) (value : Checked item)
    (full : capacity ≤ old.length) :
    (arenaAllocate item).meaning (.pair (buffer capacity old) value) = .left .unit := by
  rw [arenaAllocate_spec, ite_eq_right (by omega)]

end Ral.Library
