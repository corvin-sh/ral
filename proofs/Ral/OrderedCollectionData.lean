import Ral.LibraryMap

namespace Ral.OrderedCollection

open Library

/-- Strict ascending order includes uniqueness; checked typing alone does not. -/
def Canonical (values : Entries item) : Prop :=
  values.Pairwise (fun x y => x.1 < y.1)

def Unique (values : Entries item) : Prop :=
  values.Pairwise (fun x y => x.1 ≠ y.1)

def Supports (key : Nat) (values : Entries item) : Prop :=
  ∃ value, (key, value) ∈ values

/-- On raw unsorted inputs, stop at the first key at least the requested key;
    replace that entry when equal, otherwise insert immediately before it.
    Later duplicates are not repaired. On canonical inputs this is replacement,
    not shadowing, and retains strict ascending order. -/
def putModel (key : Nat) (value : Checked item) : Entries item → Entries item
  | [] => [(key, value)]
  | (name, old) :: rest =>
    if key ≤ name then
      if name = key then (key, value) :: rest else (key, value) :: (name, old) :: rest
    else (name, old) :: putModel key value rest

theorem canonical_unique (values : Entries item) (valid : Canonical values) : Unique values := by
  exact valid.imp (by intro x y h; exact Nat.ne_of_lt h)

theorem put_lookup (key query : Nat) (value : Checked item) (values : Entries item) :
    lookupModel query (putModel key value values) =
      if query = key then some value else lookupModel query values := by
  induction values with
  | nil => by_cases same : query = key <;> simp [putModel, lookupModel, same, Ne.symm]
  | cons head rest ih =>
    obtain ⟨name, old⟩ := head
    by_cases before : key ≤ name
    · rw [putModel, if_pos before]
      by_cases replaced : name = key
      · rw [if_pos replaced]
        subst name
        by_cases same : query = key
        · subst query; simp [lookupModel]
        · simp only [lookupModel, if_neg (Ne.symm same), if_neg same]
      · rw [if_neg replaced]
        by_cases same : key = query
        · subst query; simp [lookupModel]
        · simp only [lookupModel, if_neg same, if_neg (Ne.symm same)]
    · rw [putModel, if_neg before]
      have different : name ≠ key := by omega
      by_cases same : query = key
      · subst query
        simp only [lookupModel, if_neg different, ih, if_pos rfl]
      · by_cases found : name = query
        · simp only [lookupModel, if_pos found, if_neg same]
        · simp only [lookupModel, if_neg found, ih, if_neg same]

theorem put_member (key : Nat) (value : Checked item) (values : Entries item)
    (entry : Nat × Checked item) (member : entry ∈ putModel key value values) :
    entry = (key, value) ∨ entry ∈ values := by
  induction values with
  | nil => simpa [putModel] using member
  | cons head rest ih =>
    obtain ⟨name, old⟩ := head
    by_cases before : key ≤ name
    · by_cases same : name = key
      · simp only [putModel, before, same, Nat.le_refl, ↓reduceIte, List.mem_cons] at member
        exact member.elim Or.inl (fun h => Or.inr (List.mem_cons_of_mem _ h))
      · simpa only [putModel, before, same, ↓reduceIte, List.mem_cons] using member
    · simp only [putModel, before, ↓reduceIte, List.mem_cons] at member
      rcases member with equal | inserted
      · exact Or.inr (List.mem_cons.mpr (Or.inl equal))
      · rcases ih inserted with equal | present
        · exact Or.inl equal
        · exact Or.inr (List.mem_cons_of_mem _ present)

theorem support_lookup (key : Nat) (values : Entries item) :
    Supports key values ↔ ∃ value, lookupModel key values = some value := by
  induction values with
  | nil => simp [Supports, lookupModel]
  | cons head rest ih =>
    obtain ⟨name, old⟩ := head
    by_cases same : name = key
    · subst name
      simp [Supports, lookupModel]
    · simp only [lookupModel, same, ↓reduceIte]
      rw [← ih]
      constructor
      · rintro ⟨value, member⟩
        rcases List.mem_cons.mp member with equal | present
        · have h := congrArg Prod.fst equal
          exact False.elim (same h.symm)
        · exact ⟨value, present⟩
      · rintro ⟨value, present⟩
        exact ⟨value, List.mem_cons_of_mem _ present⟩

theorem put_support (key query : Nat) (value : Checked item) (values : Entries item) :
    Supports query (putModel key value values) ↔ query = key ∨ Supports query values := by
  rw [support_lookup, support_lookup, put_lookup]
  by_cases same : query = key <;> simp [same]

theorem replacement_support (key : Nat) (value : Checked item) (values : Entries item)
    (present : Supports key values) (query : Nat) :
    Supports query (putModel key value values) ↔ Supports query values := by
  rw [put_support]
  constructor
  · rintro (same | old)
    · simpa [same] using present
    · exact old
  · exact Or.inr

theorem put_canonical (key : Nat) (value : Checked item) (values : Entries item)
    (valid : Canonical values) : Canonical (putModel key value values) := by
  induction values with
  | nil => exact .cons (by simp) .nil
  | cons head rest ih =>
    obtain ⟨name, old⟩ := head
    obtain ⟨beforeRest, restValid⟩ := List.pairwise_cons.mp valid
    by_cases before : key ≤ name
    · by_cases same : name = key
      · simp only [putModel, before, same, Nat.le_refl, ↓reduceIte]
        apply List.Pairwise.cons ?_ restValid
        intro other member
        have h := beforeRest other member
        simpa only [same] using h
      · simp only [putModel, before, same, ↓reduceIte]
        apply List.Pairwise.cons ?_ valid
        intro other member
        rcases List.mem_cons.mp member with equal | present
        · subst other; dsimp; omega
        · have h := beforeRest other present
          dsimp at h ⊢
          omega
    · simp only [putModel, before, ↓reduceIte]
      apply List.Pairwise.cons ?_ (ih restValid)
      intro other member
      rcases put_member key value rest other member with equal | present
      · subst other; dsimp; omega
      · exact beforeRest other present

theorem erase_member (key : Nat) (values : Entries item) (entry : Nat × Checked item) :
    entry ∈ eraseModel key values ↔ entry ∈ values ∧ entry.1 ≠ key := by
  induction values with
  | nil => simp [eraseModel]
  | cons head rest ih =>
    obtain ⟨name, value⟩ := head
    by_cases same : name = key
    · simp only [eraseModel, same, ↓reduceIte, ih, List.mem_cons]
      constructor
      · rintro ⟨member, different⟩; exact ⟨Or.inr member, different⟩
      · rintro ⟨equal | member, different⟩
        · subst entry; exact False.elim (different rfl)
        · exact ⟨member, different⟩
    · simp only [eraseModel, same, ↓reduceIte, List.mem_cons, ih]
      constructor
      · rintro (equal | ⟨member, different⟩)
        · subst entry; exact ⟨Or.inl rfl, same⟩
        · exact ⟨Or.inr member, different⟩
      · rintro ⟨equal | member, different⟩
        · exact Or.inl equal
        · exact Or.inr ⟨member, different⟩

theorem erase_support (key query : Nat) (values : Entries item) :
    Supports query (eraseModel key values) ↔ Supports query values ∧ query ≠ key := by
  simp only [Supports, erase_member]
  constructor
  · rintro ⟨value, present, different⟩; exact ⟨⟨value, present⟩, different⟩
  · rintro ⟨⟨value, present⟩, different⟩; exact ⟨value, present, different⟩

theorem erase_canonical (key : Nat) (values : Entries item) (valid : Canonical values) :
    Canonical (eraseModel key values) := by
  induction values with
  | nil => exact .nil
  | cons head rest ih =>
    obtain ⟨name, value⟩ := head
    obtain ⟨beforeRest, restValid⟩ := List.pairwise_cons.mp valid
    by_cases same : name = key
    · simpa only [eraseModel, same, ↓reduceIte] using ih restValid
    · simp only [eraseModel, same, ↓reduceIte]
      apply List.Pairwise.cons ?_ (ih restValid)
      intro other member
      exact beforeRest other ((erase_member key rest other).mp member).1

theorem put_length_le (key : Nat) (value : Checked item) (values : Entries item) :
    (putModel key value values).length ≤ values.length + 1 := by
  induction values with
  | nil => simp [putModel]
  | cons head rest ih =>
    obtain ⟨name, old⟩ := head
    by_cases before : key ≤ name <;> by_cases same : name = key <;>
      simp only [putModel, before, same, Nat.le_refl, ↓reduceIte, List.length_cons] <;> omega

/-- Replacement in a canonical map neither grows nor shrinks its storage. -/
theorem replacement_length (key : Nat) (value : Checked item) (values : Entries item)
    (valid : Canonical values) (present : Supports key values) :
    (putModel key value values).length = values.length := by
  induction values with
  | nil => obtain ⟨v, h⟩ := present; cases h
  | cons head rest ih =>
    obtain ⟨name, old⟩ := head
    obtain ⟨beforeRest, restValid⟩ := List.pairwise_cons.mp valid
    obtain ⟨v, member⟩ := present
    by_cases same : name = key
    · simp [putModel, same]
    · have inRest : (key, v) ∈ rest := by
        rcases List.mem_cons.mp member with equal | h
        · have h := congrArg Prod.fst equal
          exact False.elim (same h.symm)
        · exact h
      have lt := beforeRest (key, v) inRest
      have notBefore : ¬ key ≤ name := by dsimp at lt; omega
      simp only [putModel, notBefore, ↓reduceIte, List.length_cons]
      rw [ih restValid ⟨v, inRest⟩]

theorem erase_length_le (key : Nat) (values : Entries item) :
    (eraseModel key values).length ≤ values.length := by
  induction values with
  | nil => simp [eraseModel]
  | cons head rest ih =>
    obtain ⟨name, old⟩ := head
    by_cases same : name = key <;> simp_all [eraseModel] <;> omega

/-- A second update at the same key replaces the first payload, not its support. -/
theorem put_overwrite (key : Nat) (new old : Checked item) (values : Entries item) :
    putModel key new (putModel key old values) = putModel key new values := by
  induction values with
  | nil => simp [putModel]
  | cons head rest ih =>
    obtain ⟨name, value⟩ := head
    by_cases before : key ≤ name <;> by_cases same : name = key <;>
      simp only [putModel, before, same, Nat.le_refl, ↓reduceIte, ih]

end Ral.OrderedCollection
