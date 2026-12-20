import Keyed
import Ral.Module

/-!
Finite, list-backed realization of the original sequential `Keyed` model.
The abstraction theorem concerns Lean operations and the original function
ledger. It is not a P0 implementation, a cost certificate, a Rust/SQLite
refinement, or a claim about concurrent publication. The original model's
complete request identity, deterministic partial step, and atomic publication
interpretation remain unchanged. No capacity truncation is performed.

Lookup is first-match. Raw `commit` can shadow a key, exactly like the legacy
function update; its uniqueness theorem therefore explicitly requires absence.
`applyAtomic` calls it only on absence. Starting with unique keys preserves
uniqueness. The trace constructors below permit only these operations and
ordinary state changes: deletion, outside ledger writes, and backup restore
are not silently included in the no-deletion/history theorems.
-/

namespace Ral.Domain.FiniteHistory

abbrev History (Key Identity Result : Type) := List (Key × Keyed.Entry Identity Result)

variable {Key Identity State Result : Type}
variable [DecidableEq Key] [DecidableEq Identity]

def lookup (history : History Key Identity Result) (candidate : Key) :
    Option (Keyed.Entry Identity Result) :=
  match history with
  | [] => none
  | (key, entry) :: rest => if candidate = key then some entry else lookup rest candidate

def support (history : History Key Identity Result) : List Key := history.map Prod.fst

/-- Explicit unique-key invariant, independent of request identity equality. -/
def Unique : History Key Identity Result → Prop
  | [] => True
  | (key, _) :: rest => lookup rest key = none ∧ Unique rest

structure Durable (Key Identity State Result : Type) where
  state : State
  history : History Key Identity Result

def empty (state : State) : Durable Key Identity State Result := ⟨state, []⟩

def abstract (before : Durable Key Identity State Result) :
    Keyed.Durable Key Identity State Result :=
  ⟨before.state, lookup before.history⟩

/-- Total raw update; fresh operational commits additionally require absence. -/
def commit (before : Durable Key Identity State Result) (key : Key)
    (request : Identity) (next : State) (result : Result) :
    Durable Key Identity State Result :=
  ⟨next, (key, ⟨request, result⟩) :: before.history⟩

def applyAtomic (step : State → Identity → Option (State × Result))
    (before : Durable Key Identity State Result) (key : Key) (request : Identity) :
    Durable Key Identity State Result × Keyed.Outcome Result :=
  match lookup before.history key with
  | some old =>
    if old.request = request then (before, .replay old.result)
    else (before, .conflict)
  | none =>
    match step before.state request with
    | none => (before, .rejected)
    | some (next, result) => (commit before key request next result, .fresh result)

@[simp] theorem lookup_empty (key : Key) :
    lookup ([] : History Key Identity Result) key = none := rfl

@[simp] theorem empty_unique (state : State) :
    Unique (empty (Key := Key) (Identity := Identity) (Result := Result) state).history :=
  True.intro

theorem lookup_none_iff_not_mem (history : History Key Identity Result) (candidate : Key) :
    lookup history candidate = none ↔ candidate ∉ support history := by
  induction history with
  | nil => simp [lookup, support]
  | cons pair rest ih =>
    rcases pair with ⟨key, entry⟩
    by_cases same : candidate = key
    · subst candidate
      simp [lookup, support]
    · simp [lookup, support, same, ih]

theorem unique_iff_nodup (history : History Key Identity Result) :
    Unique history ↔ (support history).Nodup := by
  induction history with
  | nil => simp [Unique, support]
  | cons pair rest ih =>
    rcases pair with ⟨key, entry⟩
    simp only [Unique, support, List.map_cons, List.nodup_cons]
    exact and_congr (lookup_none_iff_not_mem rest key) ih

theorem support_iff_recorded (history : History Key Identity Result) (candidate : Key) :
    candidate ∈ support history ↔ ∃ entry, lookup history candidate = some entry := by
  constructor
  · intro member
    cases found : lookup history candidate with
    | none => exact False.elim ((lookup_none_iff_not_mem history candidate).mp found member)
    | some entry => exact ⟨entry, rfl⟩
  · rintro ⟨entry, recorded⟩
    by_cases member : candidate ∈ support history
    · exact member
    · have absent := (lookup_none_iff_not_mem history candidate).mpr member
      rw [absent] at recorded
      cases recorded

/-- Only represented ledgers are asserted to have finite support. -/
theorem abstraction_finite_support (before : Durable Key Identity State Result) :
    ∃ keys : List Key, ∀ key,
      (abstract before).ledger key ≠ none ↔ key ∈ keys := by
  refine ⟨support before.history, ?_⟩
  intro key
  change lookup before.history key ≠ none ↔ key ∈ support before.history
  constructor
  · intro present
    by_cases member : key ∈ support before.history
    · exact member
    · exact False.elim (present ((lookup_none_iff_not_mem before.history key).mpr member))
  · intro member absent
    exact (lookup_none_iff_not_mem before.history key).mp absent member

@[simp] theorem lookup_commit (before : Durable Key Identity State Result)
    (key candidate : Key) (request : Identity) (next : State) (result : Result) :
    lookup (commit before key request next result).history candidate =
      if candidate = key then some ⟨request, result⟩ else lookup before.history candidate := rfl

@[simp] theorem commit_records (before : Durable Key Identity State Result)
    (key : Key) (request : Identity) (next : State) (result : Result) :
    lookup (commit before key request next result).history key = some ⟨request, result⟩ := by
  simp

theorem commit_other (before : Durable Key Identity State Result)
    (key candidate : Key) (request : Identity) (next : State) (result : Result)
    (different : candidate ≠ key) :
    lookup (commit before key request next result).history candidate =
      lookup before.history candidate := by
  simp [different]

theorem commit_unique (before : Durable Key Identity State Result)
    (key : Key) (request : Identity) (next : State) (result : Result)
    (unique : Unique before.history) (absent : lookup before.history key = none) :
    Unique (commit before key request next result).history := ⟨absent, unique⟩

theorem abstract_commit (before : Durable Key Identity State Result)
    (key : Key) (request : Identity) (next : State) (result : Result) :
    abstract (commit before key request next result) =
      Keyed.commit (abstract before) key request next result := rfl

/-- Exact simulation, including unchanged-state refusal and historical replay.
    Simulation itself needs no uniqueness hypothesis: both lookups shadow. -/
theorem apply_simulation (step : State → Identity → Option (State × Result))
    (before : Durable Key Identity State Result) (key : Key) (request : Identity) :
    (abstract (applyAtomic step before key request).1, (applyAtomic step before key request).2) =
      Keyed.applyAtomic step (abstract before) key request := by
  cases found : lookup before.history key with
  | some old =>
    by_cases same : old.request = request <;>
      simp [applyAtomic, Keyed.applyAtomic, abstract, found, same]
  | none =>
    cases accepted : step before.state request with
    | none => simp [applyAtomic, Keyed.applyAtomic, abstract, found, accepted]
    | some pair =>
      rcases pair with ⟨next, result⟩
      simp [applyAtomic, Keyed.applyAtomic, abstract, commit, Keyed.commit,
        lookup, found, accepted]

theorem fresh_application (step : State → Identity → Option (State × Result))
    (before : Durable Key Identity State Result) (key : Key) (request : Identity)
    (next : State) (result : Result) (absent : lookup before.history key = none)
    (accepted : step before.state request = some (next, result)) :
    applyAtomic step before key request = (commit before key request next result, .fresh result) ∧
    lookup (commit before key request next result).history key = some ⟨request, result⟩ ∧
    (commit before key request next result).state = next := by
  simp [applyAtomic, absent, accepted, commit, lookup]

theorem identical_replay (step : State → Identity → Option (State × Result))
    (before : Durable Key Identity State Result) (key : Key) (request : Identity)
    (result : Result) (recorded : lookup before.history key = some ⟨request, result⟩) :
    applyAtomic step before key request = (before, .replay result) := by
  simp [applyAtomic, recorded]

theorem differing_identity_conflicts (step : State → Identity → Option (State × Result))
    (before : Durable Key Identity State Result) (key : Key) (request : Identity)
    (old : Keyed.Entry Identity Result) (recorded : lookup before.history key = some old)
    (different : old.request ≠ request) :
    applyAtomic step before key request = (before, .conflict) := by
  simp [applyAtomic, recorded, different]

theorem rejected_unchanged (step : State → Identity → Option (State × Result))
    (before : Durable Key Identity State Result) (key : Key) (request : Identity)
    (absent : lookup before.history key = none) (rejected : step before.state request = none) :
    applyAtomic step before key request = (before, .rejected) := by
  simp [applyAtomic, absent, rejected]

theorem apply_preserves_unique (step : State → Identity → Option (State × Result))
    (before : Durable Key Identity State Result) (key : Key) (request : Identity)
    (unique : Unique before.history) : Unique (applyAtomic step before key request).1.history := by
  cases found : lookup before.history key with
  | some old =>
    by_cases same : old.request = request <;> simpa [applyAtomic, found, same] using unique
  | none =>
    cases accepted : step before.state request with
    | none => simpa [applyAtomic, found, accepted] using unique
    | some pair =>
      rcases pair with ⟨next, result⟩
      simpa [applyAtomic, found, accepted] using
        commit_unique before key request next result unique found

theorem atomic_preserves_record (step : State → Identity → Option (State × Result))
    (before : Durable Key Identity State Result) (key : Key) (request : Identity)
    (observed : Key) (entry : Keyed.Entry Identity Result)
    (present : lookup before.history observed = some entry) :
    lookup (applyAtomic step before key request).1.history observed = some entry := by
  have preserved := Keyed.atomic_preserves_record step (abstract before) key request observed entry present
  have simulated := congrArg (fun pair => pair.1.ledger observed)
    (apply_simulation step before key request)
  exact simulated.trans preserved

/-- Concrete append-only storage, not merely preservation of the abstract map. -/
def Extends (initial final : History Key Identity Result) : Prop :=
  ∃ added, final = added ++ initial

theorem extends_refl (history : History Key Identity Result) : Extends history history :=
  ⟨[], rfl⟩

theorem extends_trans {first middle last : History Key Identity Result}
    (left : Extends first middle) (right : Extends middle last) : Extends first last := by
  rcases left with ⟨p, hp⟩
  rcases right with ⟨q, hq⟩
  refine ⟨q ++ p, ?_⟩
  rw [hq, hp, List.append_assoc]

theorem apply_extends (step : State → Identity → Option (State × Result))
    (before : Durable Key Identity State Result) (key : Key) (request : Identity) :
    Extends before.history (applyAtomic step before key request).1.history := by
  cases found : lookup before.history key with
  | some old =>
    by_cases same : old.request = request <;>
      simpa [applyAtomic, found, same] using extends_refl before.history
  | none =>
    cases accepted : step before.state request with
    | none => simpa [applyAtomic, found, accepted] using extends_refl before.history
    | some pair =>
      rcases pair with ⟨next, result⟩
      refine ⟨[(key, ⟨request, result⟩)], ?_⟩
      simp [applyAtomic, found, accepted, commit]

theorem apply_support_preserved (step : State → Identity → Option (State × Result))
    (before : Durable Key Identity State Result) (key : Key) (request : Identity)
    (observed : Key) (member : observed ∈ support before.history) :
    observed ∈ support (applyAtomic step before key request).1.history := by
  rcases (support_iff_recorded before.history observed).mp member with ⟨entry, recorded⟩
  exact (support_iff_recorded _ observed).mpr
    ⟨entry, atomic_preserves_record step before key request observed entry recorded⟩

/-- Successful fresh publication allocates exactly one entry; all other paths
    retain the exact list. There is no capacity-bound eviction. -/
theorem apply_storage_cases (step : State → Identity → Option (State × Result))
    (before : Durable Key Identity State Result) (key : Key) (request : Identity) :
    (applyAtomic step before key request).1.history = before.history ∨
      ∃ result, (applyAtomic step before key request).1.history =
        (key, ⟨request, result⟩) :: before.history := by
  cases found : lookup before.history key with
  | some old =>
    left
    by_cases same : old.request = request <;> simp [applyAtomic, found, same]
  | none =>
    cases accepted : step before.state request with
    | none => exact Or.inl (by simp [applyAtomic, found, accepted])
    | some pair =>
      rcases pair with ⟨next, result⟩
      exact Or.inr ⟨result, by simp [applyAtomic, found, accepted, commit]⟩

/-- No deletion/outside-ledger mutation constructor is available. Ordinary
    state changes intentionally need not preserve the mutable application state. -/
inductive Trace (step : State → Identity → Option (State × Result)) :
    Durable Key Identity State Result → Durable Key Identity State Result →
      List (Key × Keyed.Outcome Result) → Prop where
  | nil (durable) : Trace step durable durable []
  | cons {before after final : Durable Key Identity State Result}
      {key : Key} {request : Identity} {outcome : Keyed.Outcome Result}
      {events : List (Key × Keyed.Outcome Result)}
      (applied : applyAtomic step before key request = (after, outcome))
      (tail : Trace step after final events) :
      Trace step before final ((key, outcome) :: events)
  | ordinary {before final : Durable Key Identity State Result}
      (next : State) {events : List (Key × Keyed.Outcome Result)}
      (tail : Trace step { before with state := next } final events) :
      Trace step before final events

theorem trace_simulation (step : State → Identity → Option (State × Result))
    {initial final : Durable Key Identity State Result} {events : List (Key × Keyed.Outcome Result)}
    (trace : Trace step initial final events) :
    Keyed.Trace step (abstract initial) (abstract final) events := by
  induction trace with
  | nil durable => exact Keyed.Trace.nil (abstract durable)
  | @cons before after final key request outcome events applied tail ih =>
    apply Keyed.Trace.cons (key := key) (request := request) (tail := ih)
    have simulated := apply_simulation step before key request
    rw [applied] at simulated
    exact simulated.symm
  | @ordinary before final next events tail ih =>
    exact Keyed.Trace.ordinary next ih

theorem trace_preserves_history (step : State → Identity → Option (State × Result))
    {initial final : Durable Key Identity State Result} {events : List (Key × Keyed.Outcome Result)}
    (trace : Trace step initial final events) (observed : Key) (entry : Keyed.Entry Identity Result)
    (recorded : lookup initial.history observed = some entry) :
    lookup final.history observed = some entry :=
  Keyed.trace_preserves_history step (trace_simulation step trace) observed entry recorded

theorem trace_preserves_unique (step : State → Identity → Option (State × Result))
    {initial final : Durable Key Identity State Result} {events : List (Key × Keyed.Outcome Result)}
    (trace : Trace step initial final events) : Unique initial.history → Unique final.history := by
  induction trace with
  | nil durable => exact id
  | @cons before after final key request outcome events applied tail ih =>
    intro unique
    have preserved := apply_preserves_unique step before key request unique
    rw [applied] at preserved
    exact ih preserved
  | @ordinary before final next events tail ih => exact ih

theorem trace_extends (step : State → Identity → Option (State × Result))
    {initial final : Durable Key Identity State Result} {events : List (Key × Keyed.Outcome Result)}
    (trace : Trace step initial final events) : Extends initial.history final.history := by
  induction trace with
  | nil durable => exact extends_refl durable.history
  | @cons before after final key request outcome events applied tail ih =>
    have extended := apply_extends step before key request
    rw [applied] at extended
    exact extends_trans extended ih
  | @ordinary before final next events tail ih => exact ih

theorem trace_support_preserved (step : State → Identity → Option (State × Result))
    {initial final : Durable Key Identity State Result} {events : List (Key × Keyed.Outcome Result)}
    (trace : Trace step initial final events) (observed : Key)
    (member : observed ∈ support initial.history) : observed ∈ support final.history := by
  rcases (support_iff_recorded initial.history observed).mp member with ⟨entry, recorded⟩
  exact (support_iff_recorded final.history observed).mpr
    ⟨entry, trace_preserves_history step trace observed entry recorded⟩

theorem at_most_one_committed_fresh_per_key
    (step : State → Identity → Option (State × Result))
    {initial final : Durable Key Identity State Result} {events : List (Key × Keyed.Outcome Result)}
    (trace : Trace step initial final events) (observed : Key) :
    Keyed.committedCount observed events ≤ 1 :=
  Keyed.at_most_one_committed_fresh_per_key step (trace_simulation step trace) observed

theorem replay_after_arbitrary_interleaving
    (step : State → Identity → Option (State × Result))
    {initial final : Durable Key Identity State Result} {events : List (Key × Keyed.Outcome Result)}
    (trace : Trace step initial final events) (key : Key) (request : Identity)
    (historical : Result) (recorded : lookup initial.history key = some ⟨request, historical⟩) :
    applyAtomic step final key request = (final, .replay historical) :=
  identical_replay step final key request historical
    (trace_preserves_history step trace key ⟨request, historical⟩ recorded)

def observe (step : State → Identity → Option (State × Result))
    (before : Durable Key Identity State Result) (key : Key) (request : Identity) :
    Keyed.Delivery → Durable Key Identity State Result × Option (Keyed.Outcome Result)
  | .normal =>
    let applied := applyAtomic step before key request
    (applied.1, some applied.2)
  | .abortBeforeCommit => (before, none)
  | .loseResponseAfterCommit => ((applyAtomic step before key request).1, none)

theorem observe_simulation (step : State → Identity → Option (State × Result))
    (before : Durable Key Identity State Result) (key : Key) (request : Identity)
    (delivery : Keyed.Delivery) :
    (abstract (observe step before key request delivery).1,
      (observe step before key request delivery).2) =
      Keyed.observe step (abstract before) key request delivery := by
  have simulated := apply_simulation step before key request
  cases delivery with
  | normal =>
    exact congrArg (fun pair => (pair.1, some pair.2)) simulated
  | abortBeforeCommit => rfl
  | loseResponseAfterCommit =>
    exact congrArg (fun pair => (pair.1, (none : Option (Keyed.Outcome Result)))) simulated

theorem abort_before_commit_unchanged (step : State → Identity → Option (State × Result))
    (before : Durable Key Identity State Result) (key : Key) (request : Identity) :
    observe step before key request .abortBeforeCommit = (before, none) := rfl

theorem lost_response_retry_is_replay (step : State → Identity → Option (State × Result))
    (before : Durable Key Identity State Result) (key : Key) (request : Identity)
    (next : State) (result : Result) (absent : lookup before.history key = none)
    (accepted : step before.state request = some (next, result)) :
    let durable := (observe step before key request .loseResponseAfterCommit).1
    lookup durable.history key = some ⟨request, result⟩ ∧
      applyAtomic step durable key request = (durable, .replay result) := by
  simp only [observe, applyAtomic, absent, accepted]
  constructor
  · exact commit_records before key request next result
  · exact identical_replay step (commit before key request next result) key request result
      (commit_records before key request next result)

/-- The package binds the actual finite operation, not a name or source hash.
    The implementation type is a Lean operation, deliberately not PureFunction. -/
abbrev Implementation (Key Identity State Result : Type) :=
  (State → Identity → Option (State × Result)) → Durable Key Identity State Result →
    Key → Identity → Durable Key Identity State Result × Keyed.Outcome Result

structure OperationalLaw (operation : Implementation Key Identity State Result) : Prop where
  simulation : ∀ step before key request,
    (abstract (operation step before key request).1, (operation step before key request).2) =
      Keyed.applyAtomic step (abstract before) key request
  unique : ∀ step before key request, Unique before.history →
    Unique (operation step before key request).1.history
  noDeletion : ∀ step before key request,
    Extends before.history (operation step before key request).1.history
  record : ∀ step before key request observed entry,
    lookup before.history observed = some entry →
      lookup (operation step before key request).1.history observed = some entry
  replay : ∀ step before key request result,
    lookup before.history key = some ⟨request, result⟩ →
      operation step before key request = (before, .replay result)
  conflict : ∀ step before key request old,
    lookup before.history key = some old → old.request ≠ request →
      operation step before key request = (before, .conflict)
  rejected : ∀ step before key request,
    lookup before.history key = none → step before.state request = none →
      operation step before key request = (before, .rejected)
  fresh : ∀ step before key request next result,
    lookup before.history key = none → step before.state request = some (next, result) →
      operation step before key request = (commit before key request next result, .fresh result)

def definition : Module.Definition (Implementation Key Identity State Result) :=
  ⟨⟨"Ral.Domain.FiniteHistory.applyAtomic", 1⟩, applyAtomic⟩

def specification : Module.Specification (Implementation Key Identity State Result) :=
  ⟨⟨"Ral.Domain.FiniteHistory.operationalLaw", 1⟩, OperationalLaw⟩

theorem certificate : Module.Certificate True
    (specification (Key := Key) (Identity := Identity) (State := State) (Result := Result))
    definition := by
  refine ⟨fun _ => ?_⟩
  exact {
    simulation := apply_simulation
    unique := apply_preserves_unique
    noDeletion := apply_extends
    record := atomic_preserves_record
    replay := identical_replay
    conflict := differing_identity_conflicts
    rejected := rejected_unchanged
    fresh := fun step before key request next result absent accepted =>
      (fresh_application step before key request next result absent accepted).1
  }

/-- Any definition with this specification and an explicit certificate is
    accepted; there is no library-name whitelist or hidden premise discharge. -/
theorem generic_import_client {Premises : Prop}
    (provider : Module.Definition (Implementation Key Identity State Result))
    (proof : Module.Certificate Premises specification provider) (premises : Premises) :
    OperationalLaw (Module.importDefinition provider specification proof premises).val :=
  Module.import_sound provider specification proof premises

theorem imported_law : OperationalLaw
    (Module.importDefinition
      (definition (Key := Key) (Identity := Identity) (State := State) (Result := Result))
      specification certificate True.intro).val :=
  generic_import_client definition certificate True.intro

/-- A client obtains replay from the imported law, not by unfolding the provider. -/
theorem imported_replay {Premises : Prop}
    (provider : Module.Definition (Implementation Key Identity State Result))
    (proof : Module.Certificate Premises specification provider) (premises : Premises)
    (step : State → Identity → Option (State × Result))
    (before : Durable Key Identity State Result) (key : Key) (request : Identity)
    (result : Result) (recorded : lookup before.history key = some ⟨request, result⟩) :
    (Module.importDefinition provider specification proof premises).val step before key request =
      (before, .replay result) :=
  (generic_import_client provider proof premises).replay step before key request result recorded

end Ral.Domain.FiniteHistory
