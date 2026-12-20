import Ral.LibraryEquality

namespace Ral.Library

open PureTerm

def indexValue : Option Nat → Checked (.option .nat)
  | none => .left .unit
  | some value => .right (.nat value)

def findIndexBody (equality : Equality item) :
    PureTerm [.sum .unit (.product item (.option .nat)), .product item (.list item)] (.option .nat) :=
  cases (ref .zero) (literal (indexValue none))
    (cases (call equality.compare (pair (first (ref .zero)) (first (ref (.successor (.successor .zero))))))
      (literal (indexValue (some 0)))
      (cases (second (ref (.successor .zero))) (literal (indexValue none)) (right (successor (ref .zero)))))

def findIndex (equality : Equality item) : PureFunction (.product item (.list item)) (.option .nat) :=
  (sequenceFold (second (ref .zero)) (findIndexBody equality)).toFunction

set_option backward.isDefEq.respectTransparency false in
theorem findIndex_loop (equality : Equality item) (env : Environment [.product item (.list item)])
    (query : Checked item) (queryExact : (env .zero).parts.1 = query) (values : List (Checked item)) :
    (sequenceFoldRun (findIndexBody equality) env values).value =
      indexValue (values.findIdx? (fun value => decide (value = query))) := by
  induction values with
  | nil => rfl
  | cons head rest ih =>
    change ((findIndexBody equality).run (env.cons (.right (.pair head
      (sequenceFoldRun (findIndexBody equality) env rest).value)))).value = _
    rw [ih]
    simp only [findIndexBody, cases_value, ref_value, Environment.cons, Checked.branch_right,
      call_value, pair_value, first_value, second_value, literal_value, right_value, successor_value,
      Checked.parts_pair, queryExact, equality.correct, List.findIdx?_cons]
    by_cases same : head = query
    · rw [show decide (head = query) = true from decide_eq_true same]
      rfl
    · rw [show decide (head = query) = false from decide_eq_false same]
      cases found : rest.findIdx? (fun value => decide (value = query)) <;> rfl

theorem findIndex_spec (equality : Equality item) (query : Checked item) (values : List (Checked item)) :
    (findIndex equality).meaning (.pair query (sequence values)) =
      indexValue (values.findIdx? (fun value => decide (value = query))) := by
  change (sequenceFoldRun (findIndexBody equality) (Environment.empty.cons (.pair query (sequence values)))
    (sequenceValues (sequence values))).value = _
  rw [sequenceValues_sequence]
  exact findIndex_loop equality _ query rfl values

theorem firstIndex_absent (query : Checked item) (values : List (Checked item)) :
    values.findIdx? (fun value => decide (value = query)) = none ↔ query ∉ values := by
  rw [List.findIdx?_eq_none_iff]
  simp only [decide_eq_false_iff_not]
  constructor
  · intro absent present
    exact absent query present rfl
  · intro absent value present same
    subst value
    exact absent present

theorem firstIndex_present (query : Checked item) (values : List (Checked item)) (index : Nat)
    (found : values.findIdx? (fun value => decide (value = query)) = some index) :
    values[index]? = some query := by
  obtain ⟨inside, selected, _⟩ := List.findIdx?_eq_some_iff_getElem.mp found
  have same : values[index] = query := of_decide_eq_true selected
  rw [List.getElem?_eq_getElem inside, same]

end Ral.Library
