import Ral.FiniteHistory
import Ral.LibraryMap

/-!
Total representations for the finite keyed model. State and results remain
arbitrary checked P0 types; only keys and complete request identities are Nat.
A production adapter must separately justify that its Nat identity represents
the complete request injectively. These encodings do not establish that premise.
-/
namespace Ral.Domain.FiniteHistoryCore

open Library

abbrev EntryType (result : Ty) : Ty := .product .nat result
abbrev HistoryType (result : Ty) : Ty := .list (.product .nat (EntryType result))
abbrev DurableType (state result : Ty) : Ty := .product state (HistoryType result)
abbrev OutcomeType (result : Ty) : Ty := .sum (.sum result result) (.sum .unit .unit)
abbrev InputType (state result : Ty) : Ty := .product (DurableType state result) (.product .nat .nat)
abbrev OutputType (state result : Ty) : Ty := .product (DurableType state result) (OutcomeType result)
abbrev History (result : Ty) := FiniteHistory.History Nat Nat (Checked result)
abbrev Durable (state result : Ty) := FiniteHistory.Durable Nat Nat (Checked state) (Checked result)
abbrev Outcome (result : Ty) := Keyed.Outcome (Checked result)
abbrev Business (state result : Ty) := PureFunction (.product state .nat) (.option (.product state result))

theorem pair_eta (value : Checked (.product a b)) :
    Checked.pair value.parts.1 value.parts.2 = value := by
  obtain ⟨raw, typed⟩ := value
  cases typed
  rfl

theorem nat_eta (value : Checked .nat) : Checked.nat value.asNat = value := by
  obtain ⟨raw, typed⟩ := value
  cases typed
  rfl

theorem unit_eta (value : Checked .unit) : value = Checked.unit := by
  obtain ⟨raw, typed⟩ := value
  cases typed
  rfl

theorem sum_cases (value : Checked (.sum a b)) :
    (∃ left, value = Checked.left left) ∨ (∃ right, value = Checked.right right) := by
  obtain ⟨raw, typed⟩ := value
  cases typed with
  | left h => exact Or.inl ⟨⟨_, h⟩, rfl⟩
  | right h => exact Or.inr ⟨⟨_, h⟩, rfl⟩

def encodeEntry (value : Keyed.Entry Nat (Checked result)) : Checked (EntryType result) :=
  .pair (.nat value.request) value.result

def decodeEntry (value : Checked (EntryType result)) : Keyed.Entry Nat (Checked result) :=
  ⟨value.parts.1.asNat, value.parts.2⟩

@[simp] theorem decodeEntry_encodeEntry (value : Keyed.Entry Nat (Checked result)) :
    decodeEntry (encodeEntry value) = value := by cases value; rfl

@[simp] theorem encodeEntry_decodeEntry (value : Checked (EntryType result)) :
    encodeEntry (decodeEntry value) = value := by
  simp only [encodeEntry, decodeEntry, nat_eta, pair_eta]

def historyEntries (history : History result) : Entries (EntryType result) :=
  history.map fun binding => (binding.1, encodeEntry binding.2)

def encodeHistory (history : History result) : Checked (HistoryType result) :=
  entries (historyEntries history)

def decodeHistory (value : Checked (HistoryType result)) : History result :=
  (entriesValues value).map fun binding => (binding.1, decodeEntry binding.2)

@[simp] theorem decodeHistory_encodeHistory (history : History result) :
    decodeHistory (encodeHistory history) = history := by
  simp [decodeHistory, encodeHistory, historyEntries, entriesValues_entries,
    List.map_map, Function.comp_def]

@[simp] theorem encodeHistory_decodeHistory (value : Checked (HistoryType result)) :
    encodeHistory (decodeHistory value) = value := by
  simp [encodeHistory, decodeHistory, historyEntries, List.map_map,
    Function.comp_def, entries_entriesValues]

def encodeDurable (value : Durable state result) : Checked (DurableType state result) :=
  .pair value.state (encodeHistory value.history)

def decodeDurable (value : Checked (DurableType state result)) : Durable state result :=
  ⟨value.parts.1, decodeHistory value.parts.2⟩

@[simp] theorem decodeDurable_encodeDurable (value : Durable state result) :
    decodeDurable (encodeDurable value) = value := by
  cases value
  simp only [decodeDurable, encodeDurable, Checked.parts_pair, decodeHistory_encodeHistory]

@[simp] theorem encodeDurable_decodeDurable (value : Checked (DurableType state result)) :
    encodeDurable (decodeDurable value) = value := by
  simp only [encodeDurable, decodeDurable, encodeHistory_decodeHistory, pair_eta]

/-- The four constructors are disjoint: fresh, replay, conflict, rejected. -/
def encodeOutcome : Outcome result → Checked (OutcomeType result)
  | .fresh value => .left (.left value)
  | .replay value => .left (.right value)
  | .conflict => .right (.left .unit)
  | .rejected => .right (.right .unit)

def decodeOutcome (value : Checked (OutcomeType result)) : Outcome result :=
  match value.branch with
  | .inl delivered => match delivered.branch with
    | .inl fresh => .fresh fresh
    | .inr replay => .replay replay
  | .inr refused => match refused.branch with
    | .inl _ => .conflict
    | .inr _ => .rejected

@[simp] theorem decodeOutcome_encodeOutcome (value : Outcome result) :
    decodeOutcome (encodeOutcome value) = value := by cases value <;> rfl

@[simp] theorem encodeOutcome_decodeOutcome (value : Checked (OutcomeType result)) :
    encodeOutcome (decodeOutcome value) = value := by
  rcases sum_cases value with ⟨delivered, rfl⟩ | ⟨refused, rfl⟩
  · rcases sum_cases delivered with ⟨fresh, rfl⟩ | ⟨replay, rfl⟩ <;> rfl
  · rcases sum_cases refused with ⟨conflict, rfl⟩ | ⟨rejected, rfl⟩
    · rw [unit_eta conflict]; rfl
    · rw [unit_eta rejected]; rfl

def encodeInput (before : Durable state result) (key request : Nat) : Checked (InputType state result) :=
  .pair (encodeDurable before) (.pair (.nat key) (.nat request))

def decodeInput (value : Checked (InputType state result)) : Durable state result × (Nat × Nat) :=
  (decodeDurable value.parts.1, value.parts.2.parts.1.asNat, value.parts.2.parts.2.asNat)

@[simp] theorem decodeInput_encodeInput (before : Durable state result) (key request : Nat) :
    decodeInput (encodeInput before key request) = (before, key, request) := by
  simp only [decodeInput, encodeInput, Checked.parts_pair, Checked.asNat_nat,
    decodeDurable_encodeDurable]

@[simp] theorem encodeInput_decodeInput (value : Checked (InputType state result)) :
    encodeInput (decodeInput value).1 (decodeInput value).2.1 (decodeInput value).2.2 = value := by
  simp only [encodeInput, decodeInput, encodeDurable_decodeDurable, nat_eta, pair_eta]

def encodeOutput (value : Durable state result × Outcome result) : Checked (OutputType state result) :=
  .pair (encodeDurable value.1) (encodeOutcome value.2)

def decodeOutput (value : Checked (OutputType state result)) : Durable state result × Outcome result :=
  (decodeDurable value.parts.1, decodeOutcome value.parts.2)

@[simp] theorem decodeOutput_encodeOutput (value : Durable state result × Outcome result) :
    decodeOutput (encodeOutput value) = value := by
  simp only [decodeOutput, encodeOutput, Checked.parts_pair, decodeDurable_encodeDurable,
    decodeOutcome_encodeOutcome]

@[simp] theorem encodeOutput_decodeOutput (value : Checked (OutputType state result)) :
    encodeOutput (decodeOutput value) = value := by
  simp only [encodeOutput, decodeOutput, encodeDurable_decodeDurable,
    encodeOutcome_decodeOutcome, pair_eta]

/-- The supplied certified function, not a precomputed outcome, determines the
    deterministic partial business step. -/
def businessStep (business : Business state result) (before : Checked state) (request : Nat) :
    Option (Checked state × Checked result) :=
  match (business.meaning (.pair before (.nat request))).branch with
  | .inl _ => none
  | .inr accepted => some accepted.parts

theorem businessStep_spec (business : Business state result) (before : Checked state) (request : Nat) :
    business.meaning (.pair before (.nat request)) =
      Library.optional ((businessStep business before request).map fun value => Checked.pair value.1 value.2) := by
  unfold businessStep
  rcases sum_cases (business.meaning (.pair before (.nat request))) with ⟨rejected, h⟩ | ⟨accepted, h⟩
  · rw [h, unit_eta rejected]; rfl
  · rw [h]
    simp only [Checked.branch_right, Option.map_some, Library.optional, pair_eta]
    rfl

theorem lookup_encoding (history : History result) (key : Nat) :
    lookupModel key (historyEntries history) = (FiniteHistory.lookup history key).map encodeEntry := by
  induction history with
  | nil => rfl
  | cons binding rest ih =>
    obtain ⟨name, entry⟩ := binding
    by_cases same : key = name
    · simp [historyEntries, lookupModel, FiniteHistory.lookup, same]
    · simp [historyEntries, lookupModel, FiniteHistory.lookup, same, Ne.symm same,
        historyEntries] at ih ⊢
      exact ih

theorem lookup_encoded (history : History result) (key : Nat) :
    (mapLookup (EntryType result)).meaning (.pair (.nat key) (encodeHistory history)) =
      Library.optional ((FiniteHistory.lookup history key).map encodeEntry) := by
  rw [encodeHistory, mapLookup_spec, lookup_encoding]

theorem put_encoded (before : Durable state result) (key request : Nat)
    (next : Checked state) (value : Checked result) :
    (mapPut (EntryType result)).meaning
      (.pair (.nat key) (.pair (encodeEntry ⟨request, value⟩) (encodeHistory before.history))) =
      encodeHistory (FiniteHistory.commit before key request next value).history := rfl

end Ral.Domain.FiniteHistoryCore
