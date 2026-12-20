import Ral.PureTerm

namespace Ral.Library

def sequence : List (Checked a) → Checked (.list a)
  | [] => .roll (.left .unit)
  | x :: xs => .roll (.right (.pair x (sequence xs)))

/-- Recursion follows raw data; typing is only used to certify extracted elements. -/
def sequenceValuesRaw : (value : Value) → HasType value (.list a) → List (Checked a)
  | .roll (.left .unit), _ => []
  | .roll (.right (.pair x xs)), h =>
    let hx : HasType x a := by
      cases h; rename_i h; cases h; rename_i h; cases h; assumption
    let hxs : HasType xs (.list a) := by
      cases h; rename_i h; cases h; rename_i h; cases h; assumption
    ⟨x, hx⟩ :: sequenceValuesRaw xs hxs

def sequenceValues (value : Checked (.list a)) : List (Checked a) :=
  sequenceValuesRaw value.val value.property

theorem sequenceValues_sequence (values : List (Checked a)) : sequenceValues (sequence values) = values := by
  induction values with
  | nil => rfl
  | cons x xs ih =>
    change x :: sequenceValues (sequence xs) = x :: xs
    rw [ih]

theorem sequence_sequenceValuesRaw (value : Value) (typed : HasType value (.list a)) :
    sequence (sequenceValuesRaw value typed) = (⟨value, typed⟩ : Checked (.list a)) := by
  match value, typed with
  | .roll (.left .unit), .roll (.left .unit) => rfl
  | .roll (.right (.pair x xs)), .roll (.right (.pair hx hxs)) =>
    have tail := sequence_sequenceValuesRaw xs hxs
    have tailValue := congrArg Subtype.val tail
    apply Subtype.ext
    change Value.roll (.right (.pair x (sequence (sequenceValuesRaw xs hxs)).val)) = _
    rw [tailValue]
termination_by sizeOf value

theorem sequence_sequenceValues (value : Checked (.list a)) : sequence (sequenceValues value) = value :=
  sequence_sequenceValuesRaw value.val value.property

theorem sequence_injective {xs ys : List (Checked a)} (equal : sequence xs = sequence ys) : xs = ys := by
  simpa only [sequenceValues_sequence] using congrArg sequenceValues equal

end Ral.Library
