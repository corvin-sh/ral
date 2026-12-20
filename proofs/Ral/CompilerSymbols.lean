import Ral.CompilerArena
import Ral.LibraryFind

namespace Ral.Library

open PureTerm

/-- Reuse the first matching identifier; allocate only for a missing value.
    BufferFits is the representation precondition for bound preservation, as it
    is for reads. Empty initialization and successful allocation establish it. -/
def intern (equality : Equality item) : PureFunction (.product (bufferType item) item)
    (.option (.product .nat (bufferType item))) :=
  (cases (call (findIndex equality) (pair (second (ref .zero)) (second (first (ref .zero)))))
    (call (arenaAllocate item) (ref (.successor .zero)))
    (right (pair (ref .zero) (first (ref (.successor .zero)))))).toFunction

def internModel (capacity : Nat) (old : List (Checked item)) (value : Checked item) :
    Option (Nat × List (Checked item)) :=
  match old.findIdx? (fun entry => decide (entry = value)) with
  | some index => some (index, old)
  | none => if old.length < capacity then some (old.length, old ++ [value]) else none

def internValue (capacity : Nat) : Option (Nat × List (Checked item)) → Checked (.option (.product .nat (bufferType item)))
  | none => .left .unit
  | some (index, values) => .right (.pair (.nat index) (buffer capacity values))

set_option backward.isDefEq.respectTransparency false in
theorem intern_spec (equality : Equality item) (capacity : Nat) (old : List (Checked item)) (value : Checked item) :
    (intern equality).meaning (.pair (buffer capacity old) value) = internValue capacity (internModel capacity old value) := by
  simp only [intern, toFunction_meaning, cases_value, call_value, pair_value, first_value, second_value,
    ref_value, bufferType, Environment.cons, buffer, Checked.parts_pair, findIndex_spec]
  cases found : old.findIdx? (fun entry => decide (entry = value)) with
  | none =>
    change (arenaAllocate item).meaning (.pair (buffer capacity old) value) = _
    rw [arenaAllocate_spec]
    simp only [internModel, found]
    by_cases space : old.length < capacity <;> simp only [space, ↓reduceIte, internValue]
  | some index =>
    simp only [internModel, found, indexValue, Checked.branch_right, right_value, pair_value,
      ref_value, first_value, Environment.cons, internValue, buffer]
    rfl

set_option backward.isDefEq.respectTransparency false in
theorem intern_existing (equality : Equality item) (capacity index : Nat) (old : List (Checked item))
    (value : Checked item) (found : old.findIdx? (fun entry => decide (entry = value)) = some index) :
    (intern equality).meaning (.pair (buffer capacity old) value) = .right (.pair (.nat index) (buffer capacity old)) := by
  rw [intern_spec]
  simp only [internModel, found, internValue]

set_option backward.isDefEq.respectTransparency false in
theorem intern_full_absent (equality : Equality item) (capacity : Nat) (old : List (Checked item))
    (value : Checked item) (absent : value ∉ old) (full : capacity ≤ old.length) :
    (intern equality).meaning (.pair (buffer capacity old) value) = .left .unit := by
  rw [intern_spec]
  have missing := (firstIndex_absent value old).mpr absent
  simp only [internModel, missing, ite_eq_right (show ¬old.length < capacity by omega), internValue]

theorem internModel_sound (capacity index : Nat) (old values : List (Checked item)) (value : Checked item)
    (fits : BufferFits capacity old) (accepted : internModel capacity old value = some (index, values)) :
    BufferFits capacity values ∧ index < values.length ∧ values[index]? = some value ∧ old.IsPrefix values := by
  cases found : old.findIdx? (fun entry => decide (entry = value)) with
  | some existing =>
    simp only [internModel, found] at accepted
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj accepted)
    have selected := firstIndex_present value old _ found
    exact ⟨fits, (List.getElem?_eq_some_iff.mp selected).1, selected, ⟨[], List.append_nil old⟩⟩
  | none =>
    simp only [internModel, found] at accepted
    split at accepted
    · rename_i space
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj accepted)
      refine ⟨arenaAllocated_fits capacity old value space, ?_, List.getElem?_concat_length, ⟨[value], rfl⟩⟩
      simp only [List.length_append, List.length_singleton]
      omega
    · cases accepted

theorem internModel_preserves_unique (capacity index : Nat) (old values : List (Checked item)) (value : Checked item)
    (unique : old.Nodup) (accepted : internModel capacity old value = some (index, values)) : values.Nodup := by
  cases found : old.findIdx? (fun entry => decide (entry = value)) with
  | some existing =>
    simp only [internModel, found] at accepted
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj accepted)
    exact unique
  | none =>
    simp only [internModel, found] at accepted
    split at accepted
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj accepted)
      apply List.nodup_append.mpr
      refine ⟨unique, by simp, ?_⟩
      intro x present y singleton same
      have isValue : y = value := List.mem_singleton.mp singleton
      subst y
      subst x
      exact (firstIndex_absent value old).mp found present
    · cases accepted

theorem internValue_some_injective (capacity leftId rightId : Nat) (leftValues rightValues : List (Checked item))
    (same : internValue capacity (some (leftId, leftValues)) = internValue capacity (some (rightId, rightValues))) :
    leftId = rightId ∧ leftValues = rightValues := by
  have raw := congrArg Subtype.val same
  change Value.right (.pair (.nat leftId) (.pair (BinaryNatural.encode capacity).val (sequence leftValues).val)) =
    Value.right (.pair (.nat rightId) (.pair (BinaryNatural.encode capacity).val (sequence rightValues).val)) at raw
  have fields := Value.pair.inj (Value.right.inj raw)
  exact ⟨Value.nat.inj fields.1, sequence_injective (Subtype.ext (Value.pair.inj fields.2).2)⟩

theorem intern_success_model (equality : Equality item) (capacity identifier : Nat)
    (old values : List (Checked item)) (value : Checked item)
    (accepted : (intern equality).meaning (.pair (buffer capacity old) value) =
      .right (.pair (.nat identifier) (buffer capacity values))) :
    internModel capacity old value = some (identifier, values) := by
  rw [intern_spec] at accepted
  cases result : internModel capacity old value with
  | none =>
    rw [result] at accepted
    have impossible := congrArg Subtype.val accepted
    cases impossible
  | some produced =>
    obtain ⟨actualId, actualValues⟩ := produced
    rw [result] at accepted
    have fields := internValue_some_injective capacity actualId identifier actualValues values accepted
    obtain ⟨rfl, rfl⟩ := fields
    rfl

theorem intern_valid_handle (equality : Equality item) (capacity identifier : Nat)
    (old values : List (Checked item)) (value : Checked item) (fits : BufferFits capacity old)
    (accepted : (intern equality).meaning (.pair (buffer capacity old) value) =
      .right (.pair (.nat identifier) (buffer capacity values))) :
    BufferFits capacity values ∧ identifier < values.length ∧ values[identifier]? = some value ∧ old.IsPrefix values :=
  internModel_sound capacity identifier old values value fits (intern_success_model equality capacity identifier old values value accepted)

theorem intern_preserves_unique (equality : Equality item) (capacity identifier : Nat)
    (old values : List (Checked item)) (value : Checked item) (unique : old.Nodup)
    (accepted : (intern equality).meaning (.pair (buffer capacity old) value) =
      .right (.pair (.nat identifier) (buffer capacity values))) : values.Nodup :=
  internModel_preserves_unique capacity identifier old values value unique
    (intern_success_model equality capacity identifier old values value accepted)

end Ral.Library
