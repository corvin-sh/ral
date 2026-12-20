import Ral.LibrarySequence

namespace Ral.Library

open PureTerm

abbrev Entries (item : Ty) := List (Nat × Checked item)

def entry (value : Nat × Checked item) : Checked (.product .nat item) := .pair (.nat value.1) value.2

def entries (values : Entries item) : Checked (.list (.product .nat item)) := sequence (values.map entry)

def entryValue (value : Checked (.product .nat item)) : Nat × Checked item :=
  (value.parts.1.asNat, value.parts.2)

theorem entryValue_entry (value : Nat × Checked item) : entryValue (entry value) = value := rfl

theorem entry_entryValue (value : Checked (.product .nat item)) : entry (entryValue value) = value := by
  obtain ⟨raw, typed⟩ := value
  cases typed with
  | pair leftTyped rightTyped =>
    cases leftTyped
    rfl

def entriesValues (value : Checked (.list (.product .nat item))) : Entries item :=
  (sequenceValues value).map entryValue

theorem entriesValues_entries (values : Entries item) : entriesValues (entries values) = values := by
  simp [entriesValues, entries, sequenceValues_sequence, List.map_map, Function.comp_def, entryValue_entry]

theorem entries_entriesValues (value : Checked (.list (.product .nat item))) : entries (entriesValues value) = value := by
  simp [entries, entriesValues, List.map_map, Function.comp_def, entry_entryValue, sequence_sequenceValues]

theorem entries_injective {leftValues rightValues : Entries item}
    (same : entries leftValues = entries rightValues) : leftValues = rightValues := by
  simpa only [entriesValues_entries] using congrArg entriesValues same

/-- Finite association-map interpretation: the first binding wins. Shadowed
    bindings are retained by put; erase removes every binding for its key. -/
def lookupModel (key : Nat) : Entries item → Option (Checked item)
  | [] => none
  | (name, value) :: rest => if name = key then some value else lookupModel key rest

def lookupBody (item : Ty) : PureTerm
    (.sum .unit (.product (.product .nat item) (.option item)) :: [.product .nat (.list (.product .nat item))])
    (.option item) :=
  cases (ref .zero) (literal (Checked.left (b := item) .unit))
    (cases (call equal (pair (first (first (ref .zero))) (first (ref (.successor (.successor .zero))))))
      (right (second (first (ref (.successor .zero))))) (second (ref (.successor .zero))))

def mapLookup (item : Ty) : PureFunction (.product .nat (.list (.product .nat item))) (.option item) :=
  (sequenceFold (second (ref .zero)) (lookupBody item)).toFunction

set_option backward.isDefEq.respectTransparency.types false in
theorem lookup_loop (key : Nat) (env : Environment [.product .nat (.list (.product .nat item))])
    (keyExact : (env .zero).parts.1 = .nat key) (values : Entries item) :
    (sequenceFoldRun (lookupBody item) env (values.map entry)).value = optional (lookupModel key values) := by
  induction values with
  | nil => rfl
  | cons current rest ih =>
    obtain ⟨name, value⟩ := current
    change ((lookupBody item).run (env.cons (.right (.pair (entry (name, value))
      (sequenceFoldRun (lookupBody item) env (rest.map entry)).value)))).value = _
    rw [ih]
    simp only [lookupBody, cases_value, ref_value, Environment.cons, Checked.branch_right,
      call_value, pair_value, first_value, second_value, right_value, Checked.parts_pair, entry, keyExact]
    rw [equal_spec]
    by_cases same : name = key
    · rw [show (name == key) = true from beq_iff_eq.mpr same]
      simp only [boolean_true, Checked.branch_left, lookupModel, ite_eq_left same, optional]
    · rw [show (name == key) = false from beq_eq_false_iff_ne.mpr same]
      simp only [boolean_false, Checked.branch_right, lookupModel, ite_eq_right same]

theorem mapLookup_spec (key : Nat) (values : Entries item) :
    (mapLookup item).meaning (.pair (.nat key) (entries values)) = optional (lookupModel key values) := by
  change (sequenceFoldRun (lookupBody item) (Environment.empty.cons (.pair (.nat key) (entries values)))
    (sequenceValues (sequence (values.map entry)))).value = _
  rw [sequenceValues_sequence]
  exact lookup_loop key _ rfl values

def mapPut (item : Ty) : PureFunction
    (.product .nat (.product item (.list (.product .nat item)))) (.list (.product .nat item)) :=
  (sequenceCons (pair (first (ref .zero)) (first (second (ref .zero))))
    (second (second (ref .zero)))).toFunction

theorem mapPut_spec (key : Nat) (value : Checked item) (old : Entries item) :
    (mapPut item).meaning (.pair (.nat key) (.pair value (entries old))) = entries ((key, value) :: old) := rfl

set_option backward.isDefEq.respectTransparency.types false in
theorem mapLookup_put (key query : Nat) (value : Checked item) (old : Entries item) :
    (mapLookup item).meaning (.pair (.nat query)
      ((mapPut item).meaning (.pair (.nat key) (.pair value (entries old))))) =
      if query = key then .right value else (mapLookup item).meaning (.pair (.nat query) (entries old)) := by
  rw [mapPut_spec, mapLookup_spec, mapLookup_spec]
  by_cases same : query = key
  · simp only [lookupModel, ite_eq_left same.symm, ite_eq_left same, optional]
  · have reverse : key ≠ query := Ne.symm same
    simp only [lookupModel, ite_eq_right reverse, ite_eq_right same]

def eraseModel (key : Nat) : Entries item → Entries item
  | [] => []
  | (name, value) :: rest =>
    if name = key then eraseModel key rest else (name, value) :: eraseModel key rest

def eraseBody (item : Ty) : PureTerm
    (.sum .unit (.product (.product .nat item) (.list (.product .nat item))) ::
      [.product .nat (.list (.product .nat item))]) (.list (.product .nat item)) :=
  cases (ref .zero) (literal (entries []))
    (cases (call equal (pair (first (first (ref .zero))) (first (ref (.successor (.successor .zero))))))
      (second (ref (.successor .zero)))
      (sequenceCons (first (ref (.successor .zero))) (second (ref (.successor .zero)))))

def mapErase (item : Ty) : PureFunction (.product .nat (.list (.product .nat item))) (.list (.product .nat item)) :=
  (sequenceFold (second (ref .zero)) (eraseBody item)).toFunction

set_option backward.isDefEq.respectTransparency.types false in
theorem erase_loop (key : Nat) (env : Environment [.product .nat (.list (.product .nat item))])
    (keyExact : (env .zero).parts.1 = .nat key) (values : Entries item) :
    (sequenceFoldRun (eraseBody item) env (values.map entry)).value = entries (eraseModel key values) := by
  induction values with
  | nil => rfl
  | cons current rest ih =>
    obtain ⟨name, value⟩ := current
    change ((eraseBody item).run (env.cons (.right (.pair (entry (name, value))
      (sequenceFoldRun (eraseBody item) env (rest.map entry)).value)))).value = _
    rw [ih]
    simp only [eraseBody, cases_value, ref_value, Environment.cons, Checked.branch_right,
      call_value, pair_value, first_value, second_value, Checked.parts_pair, entry, keyExact]
    rw [equal_spec]
    by_cases same : name = key
    · rw [show (name == key) = true from beq_iff_eq.mpr same]
      simp only [boolean_true, Checked.branch_left, eraseModel, ite_eq_left same]
    · rw [show (name == key) = false from beq_eq_false_iff_ne.mpr same]
      simp only [boolean_false, Checked.branch_right, eraseModel, ite_eq_right same]
      rfl

theorem mapErase_spec (key : Nat) (values : Entries item) :
    (mapErase item).meaning (.pair (.nat key) (entries values)) = entries (eraseModel key values) := by
  change (sequenceFoldRun (eraseBody item) (Environment.empty.cons (.pair (.nat key) (entries values)))
    (sequenceValues (sequence (values.map entry)))).value = _
  rw [sequenceValues_sequence]
  exact erase_loop key _ rfl values

theorem lookupModel_erase (key query : Nat) (values : Entries item) :
    lookupModel query (eraseModel key values) = if query = key then none else lookupModel query values := by
  induction values with
  | nil => simp [eraseModel, lookupModel]
  | cons current rest ih =>
    obtain ⟨name, value⟩ := current
    by_cases removed : name = key <;> by_cases found : name = query <;>
      by_cases same : query = key <;> simp_all [eraseModel, lookupModel]

set_option backward.isDefEq.respectTransparency.types false in
theorem mapLookup_erase (key query : Nat) (values : Entries item) :
    (mapLookup item).meaning (.pair (.nat query) ((mapErase item).meaning (.pair (.nat key) (entries values)))) =
      if query = key then .left .unit else (mapLookup item).meaning (.pair (.nat query) (entries values)) := by
  rw [mapErase_spec, mapLookup_spec, lookupModel_erase, mapLookup_spec]
  by_cases same : query = key <;> simp only [same, ↓reduceIte, optional]

end Ral.Library
