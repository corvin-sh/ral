import Ral.PureSequenceFold
import Ral.LibraryArithmetic

namespace Ral.Library

open PureTerm

def sequenceCons (head : PureTerm context item) (tail : PureTerm context (.list item)) :
    PureTerm context (.list item) :=
  roll (d := .sum (.constant .unit) (.product (.constant item) .recursive)) (right (pair head tail))

theorem sequenceCons_value (head : PureTerm context item) (tail : PureTerm context (.list item))
    (env : Environment context) :
    ((sequenceCons head tail).run env).value =
      Checked.roll (d := .sum (.constant .unit) (.product (.constant item) .recursive))
        (Checked.right (Checked.pair (head.run env).value (tail.run env).value)) := rfl

def lengthBody (item : Ty) (context : List Ty) : PureTerm (.sum .unit (.product item .nat) :: context) .nat :=
  cases (ref .zero) (literal (.nat 0)) (successor (second (ref .zero)))

def length (item : Ty) : PureFunction (.list item) .nat :=
  (sequenceFold (ref .zero) (lengthBody item [.list item])).toFunction

theorem length_loop (env : Environment context) (values : List (Checked item)) :
    sequenceFoldRun (lengthBody item context) env values =
      ⟨.nat values.length, 17 * values.length + 9, 13 * values.length + 7⟩ := by
  induction values with
  | nil => rfl
  | cons head tail ih =>
    change (let previous := sequenceFoldRun (lengthBody item context) env tail
            ({ value := .nat (previous.value.asNat + 1), steps := previous.steps + 8 + 9,
               cells := previous.cells + 5 + 8 } : PureResult .nat)) = _
    rw [ih]
    dsimp only [Checked.asNat, Checked.nat]
    congr 1

theorem length_spec (values : List (Checked item)) : (length item).meaning (sequence values) = .nat values.length := by
  change (sequenceFoldRun (lengthBody item [.list item]) (Environment.empty.cons (sequence values))
    (sequenceValues (sequence values))).value = _
  rw [sequenceValues_sequence, length_loop]

theorem length_steps (values : List (Checked item)) : (length item).steps (sequence values) = 17 * values.length + 11 := by
  change 1 + (sequenceFoldRun (lengthBody item [.list item]) (Environment.empty.cons (sequence values))
    (sequenceValues (sequence values))).steps + 1 = _
  rw [sequenceValues_sequence, length_loop]
  dsimp only
  omega

theorem length_cells (values : List (Checked item)) : (length item).cells (sequence values) = 13 * values.length + 8 := by
  change 0 + (sequenceFoldRun (lengthBody item [.list item]) (Environment.empty.cons (sequence values))
    (sequenceValues (sequence values))).cells + 1 = _
  rw [sequenceValues_sequence, length_loop]
  dsimp only
  omega

def mapBody (function : PureFunction a b) (context : List Ty) :
    PureTerm (.sum .unit (.product a (.list b)) :: context) (.list b) :=
  cases (ref .zero) (literal (sequence []))
    (sequenceCons (call function (first (ref .zero))) (second (ref .zero)))

def map (function : PureFunction a b) : PureFunction (.list a) (.list b) :=
  (sequenceFold (ref .zero) (mapBody function [.list a])).toFunction

theorem map_loop (function : PureFunction a b) (env : Environment context) (values : List (Checked a)) :
    (sequenceFoldRun (mapBody function context) env values).value = sequence (values.map function.meaning) := by
  induction values with
  | nil => rfl
  | cons head tail ih =>
    change Checked.roll (d := .sum (.constant .unit) (.product (.constant b) .recursive))
      (Checked.right (Checked.pair (function.meaning head) (sequenceFoldRun (mapBody function context) env tail).value)) = _
    rw [ih]
    rfl

theorem map_spec (function : PureFunction a b) (values : List (Checked a)) :
    (map function).meaning (sequence values) = sequence (values.map function.meaning) := by
  change (sequenceFoldRun (mapBody function [.list a]) (Environment.empty.cons (sequence values))
    (sequenceValues (sequence values))).value = _
  rw [sequenceValues_sequence]
  exact map_loop _ _ _

def head (item : Ty) : PureFunction (.list item) (.option item) :=
  (cases (unroll (ref .zero)) (literal (Checked.left (b := item) .unit))
    (right (first (ref .zero)))).toFunction

def tail (item : Ty) : PureFunction (.list item) (.list item) :=
  (cases (unroll (ref .zero)) (literal (sequence [])) (second (ref .zero))).toFunction

theorem head_empty (item : Ty) : (head item).meaning (sequence []) = .left .unit := rfl

theorem head_cons (value : Checked item) (rest : List (Checked item)) :
    (head item).meaning (sequence (value :: rest)) = .right value := rfl

theorem tail_empty (item : Ty) : (tail item).meaning (sequence []) = sequence [] := rfl

theorem tail_cons (value : Checked item) (rest : List (Checked item)) :
    (tail item).meaning (sequence (value :: rest)) = sequence rest := rfl

def optional : Option (Checked item) → Checked (.option item)
  | none => .left .unit
  | some value => .right value

theorem head_spec (values : List (Checked item)) :
    (head item).meaning (sequence values) = optional values.head? := by
  cases values <;> rfl

def drop (item : Ty) : PureFunction (.product .nat (.list item)) (.list item) :=
  (natFold (first (ref .zero)) (second (ref .zero))
    (call (tail item) (ref (.successor .zero)))).toFunction

theorem drop_loop (env : Environment context) (count index : Nat) (values : List (Checked item)) :
    (natLoopRun (call (tail item) (ref (.successor .zero))) env count index (sequence values)).value =
      sequence (values.drop count) := by
  induction count generalizing index values with
  | zero => rfl
  | succ count ih =>
    change (natLoopRun (call (tail item) (ref (.successor .zero))) env count (index + 1)
      ((tail item).meaning (sequence values))).value = _
    cases values with
    | nil => rw [tail_empty, ih]; simp only [List.drop_nil]
    | cons value rest => rw [tail_cons, ih]; rfl

theorem drop_spec (count : Nat) (values : List (Checked item)) :
    (drop item).meaning (.pair (.nat count) (sequence values)) = sequence (values.drop count) := by
  change (natLoopRun (call (tail item) (ref (.successor .zero)))
    (Environment.empty.cons (.pair (.nat count) (sequence values))) count 0 (sequence values)).value = _
  exact drop_loop _ _ _ _

def index (item : Ty) : PureFunction (.product .nat (.list item)) (.option item) :=
  (drop item).compose (head item)

theorem index_spec (position : Nat) (values : List (Checked item)) :
    (index item).meaning (.pair (.nat position) (sequence values)) = optional values[position]? := by
  simp only [index, PureFunction.compose_meaning, drop_spec, head_spec, List.head?_drop]

theorem index_out_of_bounds (position : Nat) (values : List (Checked item))
    (outside : values.length ≤ position) :
    (index item).meaning (.pair (.nat position) (sequence values)) = .left .unit := by
  rw [index_spec, List.getElem?_eq_none outside]
  rfl

def appendBody (item : Ty) :
    PureTerm (.sum .unit (.product item (.list item)) :: [.product (.list item) (.list item)]) (.list item) :=
  cases (ref .zero) (second (ref (.successor (.successor .zero))))
    (sequenceCons (first (ref .zero)) (second (ref .zero)))

def append (item : Ty) : PureFunction (.product (.list item) (.list item)) (.list item) :=
  (sequenceFold (first (ref .zero)) (appendBody item)).toFunction

theorem append_loop (env : Environment [.product (.list item) (.list item)])
    (leftValues rightValues : List (Checked item)) (rightExact : (env .zero).parts.2 = sequence rightValues) :
    (sequenceFoldRun (appendBody item) env leftValues).value = sequence (leftValues ++ rightValues) := by
  induction leftValues with
  | nil => exact rightExact
  | cons value rest ih =>
    change Checked.roll (d := .sum (.constant .unit) (.product (.constant item) .recursive))
      (Checked.right (Checked.pair value (sequenceFoldRun (appendBody item) env rest).value)) = _
    rw [ih]
    rfl

theorem append_spec (leftValues rightValues : List (Checked item)) :
    (append item).meaning (.pair (sequence leftValues) (sequence rightValues)) =
      sequence (leftValues ++ rightValues) := by
  change (sequenceFoldRun (appendBody item)
    (Environment.empty.cons (.pair (sequence leftValues) (sequence rightValues)))
    (sequenceValues (sequence leftValues))).value = _
  rw [sequenceValues_sequence]
  exact append_loop _ _ _ rfl

end Ral.Library
