import Ral.OrderedCollectionData
import Ral.LibrarySort
import Ral.Module

namespace Ral.OrderedCollection

open Library PureTerm

abbrev Collection (item : Ty) : Ty := .list (.product .nat item)
abbrev Input (item : Ty) : Ty := .product (.product .nat item) (Collection item)
abbrev Query (item : Ty) : Ty := .product .nat (Collection item)
abbrev Carry (item : Ty) : Ty := .product (Collection item) (Collection item)
abbrev Layer (item : Ty) : Ty := .sum .unit (.product (.product .nat item) (Carry item))

/-- One structural right fold retains the original and updated suffixes. The
    reconstructed original spine is bound once and shared by both outputs.
    Equality replaces rather than prepends; no shadowing put is called. -/
def putCons (item : Ty) :
    PureTerm [.product (.product .nat item) (Carry item), Layer item, Input item] (Carry item) :=
  bind (sequenceCons (first (ref .zero)) (first (second (ref .zero))))
    (pair (ref .zero)
      (cases (call lessEqual (pair
        (first (first (ref (.successor (.successor (.successor .zero))))))
        (first (first (ref (.successor .zero))))))
        (cases (call equal (pair
          (first (first (ref (.successor (.successor .zero)))))
          (first (first (ref (.successor (.successor (.successor (.successor .zero)))))))))
          (sequenceCons
            (first (ref (.successor (.successor (.successor (.successor (.successor .zero)))))))
            (first (second (ref (.successor (.successor (.successor .zero)))))))
          (sequenceCons
            (first (ref (.successor (.successor (.successor (.successor (.successor .zero)))))))
            (ref (.successor (.successor .zero)))))
        (sequenceCons (first (ref (.successor (.successor .zero))))
          (second (second (ref (.successor (.successor .zero))))))))

def putBody (item : Ty) : PureTerm [Layer item, Input item] (Carry item) :=
  cases (ref .zero)
    (pair (literal (entries []))
      (sequenceCons (first (ref (.successor (.successor .zero)))) (literal (entries []))))
    (putCons item)

def put (item : Ty) : PureFunction (Input item) (Collection item) :=
  (second (sequenceFold (second (ref .zero)) (putBody item))).toFunction

/-- Lookup scans the whole structural fold. It is not binary search and does not
    assume canonical input: the first matching binding wins on raw inputs. -/
def lookup (item : Ty) : PureFunction (Query item) (.option item) :=
  (sequenceFold (second (ref .zero)) (lookupBody item)).toFunction

/-- Deletion removes all matches, even from noncanonical raw lists. -/
def erase (item : Ty) : PureFunction (Query item) (Collection item) :=
  (sequenceFold (second (ref .zero)) (eraseBody item)).toFunction

set_option backward.isDefEq.respectTransparency.types false in
theorem put_loop (env : Environment [Input item]) (key : Nat) (value : Checked item)
    (inputExact : (env .zero).parts.1 = entry (key, value)) (values : Entries item) :
    (sequenceFoldRun (putBody item) env (values.map entry)).value =
      .pair (entries values) (entries (putModel key value values)) := by
  induction values with
  | nil =>
    change Checked.pair (entries []) (sequence [(env .zero).parts.1]) = _
    rw [inputExact]
    rfl
  | cons head rest ih =>
    obtain ⟨name, old⟩ := head
    change ((putBody item).run (env.cons (.right (.pair (entry (name, old))
      (sequenceFoldRun (putBody item) env (rest.map entry)).value)))).value = _
    rw [ih]
    simp only [putBody, putCons, cases_value, bind_value, call_value, pair_value,
      first_value, second_value, sequenceCons_value, ref_value, Environment.cons,
      Checked.parts_pair, Checked.branch_right, inputExact, entry, lessEqual_spec, equal_spec]
    by_cases before : key ≤ name
    · rw [show decide (key ≤ name) = true from decide_eq_true before]
      simp only [boolean_true, Checked.branch_left]
      by_cases same : name = key
      · rw [show (name == key) = true from beq_iff_eq.mpr same]
        simp only [boolean_true, Checked.branch_left, putModel, same, Nat.le_refl, ↓reduceIte]
        rfl
      · rw [show (name == key) = false from beq_eq_false_iff_ne.mpr same]
        simp only [boolean_false, Checked.branch_right, putModel, before, same, ↓reduceIte]
        rfl
    · rw [show decide (key ≤ name) = false from decide_eq_false before]
      simp only [boolean_false, Checked.branch_right, putModel, before, ↓reduceIte]
      rfl

theorem put_spec (key : Nat) (value : Checked item) (values : Entries item) :
    (put item).meaning (.pair (entry (key, value)) (entries values)) =
      entries (putModel key value values) := by
  change (sequenceFoldRun (putBody item)
    (Environment.empty.cons (.pair (entry (key, value)) (entries values)))
    (sequenceValues (sequence (values.map entry)))).value.parts.2 = _
  rw [sequenceValues_sequence, put_loop _ key value rfl]
  rfl

theorem lookup_spec (key : Nat) (values : Entries item) :
    (lookup item).meaning (.pair (.nat key) (entries values)) = Library.optional (lookupModel key values) :=
  mapLookup_spec key values

theorem erase_spec (key : Nat) (values : Entries item) :
    (erase item).meaning (.pair (.nat key) (entries values)) = entries (eraseModel key values) :=
  mapErase_spec key values

private theorem nat_eta (value : Checked .nat) : Checked.nat value.asNat = value := by
  obtain ⟨raw, typed⟩ := value; cases typed; rfl

private theorem pair_eta (value : Checked (.product a b)) :
    Checked.pair value.parts.1 value.parts.2 = value := by
  obtain ⟨raw, typed⟩ := value; cases typed; rfl

/-- These three meanings quantify over every checked input, not just examples
    or canonical encodings. Representation roundtrips are the standard library roundtrips. -/
theorem put_checked (input : Checked (Input item)) :
    (put item).meaning input = entries
      (putModel input.parts.1.parts.1.asNat input.parts.1.parts.2 (entriesValues input.parts.2)) := by
  have law := put_spec input.parts.1.parts.1.asNat input.parts.1.parts.2 (entriesValues input.parts.2)
  simpa only [entry, entries_entriesValues, nat_eta, pair_eta] using law

theorem lookup_checked (input : Checked (Query item)) :
    (lookup item).meaning input = Library.optional
      (lookupModel input.parts.1.asNat (entriesValues input.parts.2)) := by
  have law := lookup_spec input.parts.1.asNat (entriesValues input.parts.2)
  simpa only [entries_entriesValues, nat_eta, pair_eta] using law

theorem erase_checked (input : Checked (Query item)) :
    (erase item).meaning input = entries
      (eraseModel input.parts.1.asNat (entriesValues input.parts.2)) := by
  have law := erase_spec input.parts.1.asNat (entriesValues input.parts.2)
  simpa only [entries_entriesValues, nat_eta, pair_eta] using law

theorem lookup_put (key query : Nat) (value : Checked item) (values : Entries item) :
    (lookup item).meaning (.pair (.nat query)
      ((put item).meaning (.pair (entry (key, value)) (entries values)))) =
      if query = key then .right value else
        (lookup item).meaning (.pair (.nat query) (entries values)) := by
  rw [put_spec, lookup_spec, put_lookup, lookup_spec]
  by_cases same : query = key <;> simp only [same, ↓reduceIte, Library.optional] <;> rfl

theorem lookup_erase (key query : Nat) (values : Entries item) :
    (lookup item).meaning (.pair (.nat query)
      ((erase item).meaning (.pair (.nat key) (entries values)))) =
      if query = key then .left .unit else
        (lookup item).meaning (.pair (.nat query) (entries values)) := by
  rw [erase_spec, lookup_spec, lookupModel_erase, lookup_spec]
  by_cases same : query = key <;> simp only [same, ↓reduceIte, Library.optional] <;> rfl

theorem put_preserves_canonical (input : Checked (Input item))
    (valid : Canonical (entriesValues input.parts.2)) :
    Canonical (entriesValues ((put item).meaning input)) := by
  rw [put_checked, entriesValues_entries]
  exact put_canonical _ _ _ valid

theorem erase_preserves_canonical (input : Checked (Query item))
    (valid : Canonical (entriesValues input.parts.2)) :
    Canonical (entriesValues ((erase item).meaning input)) := by
  rw [erase_checked, entriesValues_entries]
  exact erase_canonical _ _ valid

theorem put_exact_support (input : Checked (Input item)) (query : Nat) :
    Supports query (entriesValues ((put item).meaning input)) ↔
      query = input.parts.1.parts.1.asNat ∨ Supports query (entriesValues input.parts.2) := by
  rw [put_checked, entriesValues_entries]
  exact put_support _ _ _ _

theorem erase_exact_support (input : Checked (Query item)) (query : Nat) :
    Supports query (entriesValues ((erase item).meaning input)) ↔
      Supports query (entriesValues input.parts.2) ∧ query ≠ input.parts.1.asNat := by
  rw [erase_checked, entriesValues_entries]
  exact erase_support _ _ _

theorem put_replacement_length (input : Checked (Input item))
    (valid : Canonical (entriesValues input.parts.2))
    (present : Supports input.parts.1.parts.1.asNat (entriesValues input.parts.2)) :
    (entriesValues ((put item).meaning input)).length = (entriesValues input.parts.2).length := by
  rw [put_checked, entriesValues_entries]
  exact replacement_length _ _ _ valid present

theorem put_preserves_unique (input : Checked (Input item))
    (valid : Canonical (entriesValues input.parts.2)) :
    Unique (entriesValues ((put item).meaning input)) :=
  canonical_unique _ (put_preserves_canonical input valid)

theorem erase_preserves_unique (input : Checked (Query item))
    (valid : Canonical (entriesValues input.parts.2)) :
    Unique (entriesValues ((erase item).meaning input)) :=
  canonical_unique _ (erase_preserves_canonical input valid)

theorem put_replacement_support (input : Checked (Input item))
    (present : Supports input.parts.1.parts.1.asNat (entriesValues input.parts.2))
    (query : Nat) :
    Supports query (entriesValues ((put item).meaning input)) ↔
      Supports query (entriesValues input.parts.2) := by
  rw [put_checked, entriesValues_entries]
  exact replacement_support _ _ _ present _

theorem put_capacity (input : Checked (Input item)) (capacity : Nat)
    (room : (entriesValues input.parts.2).length + 1 ≤ capacity) :
    (entriesValues ((put item).meaning input)).length ≤ capacity := by
  rw [put_checked, entriesValues_entries]
  exact Nat.le_trans (put_length_le _ _ _) room

theorem erase_capacity (input : Checked (Query item)) (capacity : Nat)
    (fits : (entriesValues input.parts.2).length ≤ capacity) :
    (entriesValues ((erase item).meaning input)).length ≤ capacity := by
  rw [erase_checked, entriesValues_entries]
  exact Nat.le_trans (erase_length_le _ _) fits

/-- Derived set: a map with Unit payload, using exactly the map implementation. -/
abbrev Set := Collection .unit

def setInsert : PureFunction (Query .unit) Set :=
  (call (put .unit) (pair (pair (first (ref .zero)) (literal .unit))
    (second (ref .zero)))).toFunction

def setErase : PureFunction (Query .unit) Set := erase .unit
def setLookup : PureFunction (Query .unit) (.option .unit) := lookup .unit

set_option backward.isDefEq.respectTransparency.types false in
theorem setInsert_spec (key : Nat) (values : Entries .unit) :
    setInsert.meaning (.pair (.nat key) (entries values)) = entries (putModel key .unit values) := by
  change (put .unit).meaning (.pair (entry (key, .unit)) (entries values)) = _
  exact put_spec _ _ _

theorem setInsert_checked (input : Checked (Query .unit)) :
    setInsert.meaning input =
      entries (putModel input.parts.1.asNat .unit (entriesValues input.parts.2)) := by
  have law := setInsert_spec input.parts.1.asNat (entriesValues input.parts.2)
  simpa only [entries_entriesValues, nat_eta, pair_eta] using law

theorem setErase_checked (input : Checked (Query .unit)) :
    setErase.meaning input =
      entries (eraseModel input.parts.1.asNat (entriesValues input.parts.2)) :=
  erase_checked input

theorem setLookup_checked (input : Checked (Query .unit)) :
    setLookup.meaning input =
      Library.optional (lookupModel input.parts.1.asNat (entriesValues input.parts.2)) :=
  lookup_checked input

theorem setInsert_canonical (key : Nat) (values : Entries .unit) (valid : Canonical values) :
    Canonical (entriesValues (setInsert.meaning (.pair (.nat key) (entries values)))) := by
  rw [setInsert_spec, entriesValues_entries]
  exact put_canonical _ _ _ valid

theorem setInsert_support (key query : Nat) (values : Entries .unit) :
    Supports query (entriesValues (setInsert.meaning (.pair (.nat key) (entries values)))) ↔
      query = key ∨ Supports query values := by
  rw [setInsert_spec, entriesValues_entries]
  exact put_support _ _ _ _

theorem setInsert_idempotent (key : Nat) (values : Entries .unit) :
    setInsert.meaning (.pair (.nat key)
      (setInsert.meaning (.pair (.nat key) (entries values)))) =
      setInsert.meaning (.pair (.nat key) (entries values)) := by
  simp only [setInsert_spec, put_overwrite]

theorem setInsert_idempotent_support (key query : Nat) (values : Entries .unit) :
    Supports query (entriesValues (setInsert.meaning (.pair (.nat key)
      (setInsert.meaning (.pair (.nat key) (entries values)))))) ↔
    Supports query (entriesValues (setInsert.meaning (.pair (.nat key) (entries values)))) := by
  rw [setInsert_idempotent]

/-- Exact input-dependent CEK credits, from the same executable code and its
    PureFunction.correct proof. All folds visit all entries; comparisons use
    Nat-fold arithmetic and are magnitude-dependent. These are neither fixed
    production operation charges nor physical heap/time bounds. -/
theorem put_executes (input : Checked (Input item)) (world : World [] .unit) :
    evaluate ((put item).steps input + extraSteps) ((put item).cells input + extraCells)
      (put item).code (Environment.empty.cons input) world =
      .success (entries (putModel input.parts.1.parts.1.asNat input.parts.1.parts.2
        (entriesValues input.parts.2))) world extraSteps extraCells := by
  simpa only [put_checked] using (put item).executes input world

theorem lookup_executes (input : Checked (Query item)) (world : World [] .unit) :
    evaluate ((lookup item).steps input + extraSteps) ((lookup item).cells input + extraCells)
      (lookup item).code (Environment.empty.cons input) world =
      .success (Library.optional (lookupModel input.parts.1.asNat (entriesValues input.parts.2)))
        world extraSteps extraCells := by
  simpa only [lookup_checked] using (lookup item).executes input world

theorem erase_executes (input : Checked (Query item)) (world : World [] .unit) :
    evaluate ((erase item).steps input + extraSteps) ((erase item).cells input + extraCells)
      (erase item).code (Environment.empty.cons input) world =
      .success (entries (eraseModel input.parts.1.asNat (entriesValues input.parts.2)))
        world extraSteps extraCells := by
  simpa only [erase_checked] using (erase item).executes input world

structure Implementation (item : Ty) where
  put : PureFunction (Input item) (Collection item)
  lookup : PureFunction (Query item) (.option item)
  erase : PureFunction (Query item) (Collection item)

structure Laws (functions : Implementation item) : Prop where
  put : ∀ input, functions.put.meaning input = entries
    (putModel input.parts.1.parts.1.asNat input.parts.1.parts.2 (entriesValues input.parts.2))
  lookup : ∀ input, functions.lookup.meaning input = Library.optional
    (lookupModel input.parts.1.asNat (entriesValues input.parts.2))
  erase : ∀ input, functions.erase.meaning input = entries
    (eraseModel input.parts.1.asNat (entriesValues input.parts.2))

def definition (item : Ty) : Module.Definition (Implementation item) :=
  ⟨⟨"ordered-collection", 1⟩, ⟨put item, lookup item, erase item⟩⟩

def specification (item : Ty) : Module.Specification (Implementation item) :=
  ⟨⟨"ordered-collection-exact", 1⟩, Laws⟩

theorem certificate (item : Ty) : Module.Certificate True (specification item) (definition item) :=
  ⟨fun _ => ⟨put_checked, lookup_checked, erase_checked⟩⟩

def client (item : Ty) :=
  Module.importDefinition (definition item) (specification item) (certificate item) True.intro

/-- This client obtains its canonical guarantee through the imported contract,
    rather than unfolding the provider's code. -/
theorem client_canonical (input : Checked (Input item))
    (valid : Canonical (entriesValues input.parts.2)) :
    Canonical (entriesValues ((client item).val.put.meaning input)) := by
  rw [(client item).property.2.put input, entriesValues_entries]
  exact put_canonical _ _ _ valid

/-- Native signed/heterogeneous key order, bounded-vector encoding, ownership,
    capacities, native allocation/charging, and Rust/SQLite correspondence are
    separate adapter obligations. No such adapter is asserted by this library.
    Raw unsorted input is not rejected or normalized; canonical preservation
    requires Canonical explicitly. Payloads remain arbitrary checked Ty. -/
structure AdapterPremises (KeyOrder Encoding Capacity Ownership Charging NativeRefinement : Prop) : Prop where
  keyOrder : KeyOrder
  encoding : Encoding
  capacity : Capacity
  ownership : Ownership
  charging : Charging
  nativeRefinement : NativeRefinement

end Ral.OrderedCollection
