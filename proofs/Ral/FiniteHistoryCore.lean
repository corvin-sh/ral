import Ral.HistoryData

/-!
Actual P0 preparation of a finite keyed transition. The business callback is a
certified pure function; its output is evaluated only on a missing key. All
construction uses the existing P0 combinators and LibraryMap. The exact CEK
certificate includes lookup, identity comparison, the selected branch, and
(only when selected) the callback's own certified credits.

This prepares a complete durable successor but does not publish it. Serialized
atomic publication, SQLite durability, native codecs, complete-request identity,
current authorization and global key allocation are separate adapter premises.
No inbox ordering, concurrent linearizability, external exactly-once effects,
retention or backup-restore claim is made. Trace laws below have precisely the
original sequential model's operations and ordinary state changes.
-/
namespace Ral.Domain.FiniteHistoryCore

open PureTerm Library

/-- Both historical branches are independent of the business implementation. -/
def presentBody (state result : Ty) :
    PureTerm [EntryType result, InputType state result] (OutputType state result) :=
  cases (call equal (pair (first (ref .zero)) (second (second (ref (.successor .zero))))))
    (pair (first (ref (.successor (.successor .zero))))
      (left (right (second (ref (.successor .zero))))))
    (pair (first (ref (.successor (.successor .zero))))
      (right (left (literal Checked.unit))))

/-- The only call of the business function is inside the absent-key branch. -/
def missingBody (business : Business state result) :
    PureTerm [.unit, InputType state result] (OutputType state result) :=
  cases (call business (pair
      (first (first (ref (.successor .zero))))
      (second (second (ref (.successor .zero))))))
    (pair (first (ref (.successor (.successor .zero))))
      (right (right (literal Checked.unit))))
    (pair
      (pair (first (ref .zero))
        (call (mapPut (EntryType result))
          (pair (first (second (ref (.successor (.successor .zero)))))
            (pair
              (pair (second (second (ref (.successor (.successor .zero))))) (second (ref .zero)))
              (second (first (ref (.successor (.successor .zero)))))))))
      (left (left (second (ref .zero)))))

def applyBody (business : Business state result) :
    PureTerm [InputType state result] (OutputType state result) :=
  cases (call (mapLookup (EntryType result))
      (pair (first (second (ref .zero))) (second (first (ref .zero)))))
    (missingBody business) (presentBody state result)

def prepare (business : Business state result) :
    PureFunction (InputType state result) (OutputType state result) :=
  (applyBody business).toFunction

set_option backward.isDefEq.respectTransparency.types false in
theorem prepare_encoded (business : Business state result)
    (before : Durable state result) (key request : Nat) :
    (prepare business).meaning (encodeInput before key request) =
      encodeOutput (FiniteHistory.applyAtomic (businessStep business) before key request) := by
  change ((applyBody business).run (Environment.empty.cons (encodeInput before key request))).value = _
  simp only [applyBody, cases_value, call_value, pair_value, first_value, second_value,
    ref_value, Environment.cons, encodeInput, encodeDurable, Checked.parts_pair]
  rw [lookup_encoded]
  cases found : FiniteHistory.lookup before.history key with
  | none =>
    simp only [Option.map_none, Library.optional, Checked.branch_left]
    simp only [missingBody, cases_value, call_value, pair_value, first_value, second_value,
      ref_value, Environment.cons, Checked.parts_pair, left_value, right_value, literal_value]
    rw [businessStep_spec]
    cases accepted : businessStep business before.state request with
    | none =>
      simp [Option.map_none, Library.optional, Checked.branch_left, FiniteHistory.applyAtomic,
        found, accepted, encodeOutput, encodeDurable, encodeOutcome]
    | some pair =>
      obtain ⟨next, value⟩ := pair
      simp [Option.map_some, Library.optional, Checked.branch_right, Checked.parts_pair,
        FiniteHistory.applyAtomic, found, accepted, encodeOutput, encodeDurable,
        encodeOutcome, FiniteHistory.commit, encodeHistory, historyEntries, mapPut_spec,
        encodeEntry]
  | some old =>
    simp only [Option.map_some, Library.optional, Checked.branch_right]
    simp only [presentBody, cases_value, call_value, pair_value, first_value, second_value,
      ref_value, Environment.cons, Checked.parts_pair, encodeEntry, left_value, right_value,
      literal_value]
    rw [equal_spec]
    by_cases same : old.request = request
    · rw [show (old.request == request) = true from beq_iff_eq.mpr same]
      simp [boolean_true, Checked.branch_left, FiniteHistory.applyAtomic, found, same,
        encodeOutput, encodeDurable, encodeOutcome]
    · rw [show (old.request == request) = false from beq_eq_false_iff_ne.mpr same]
      simp [boolean_false, Checked.branch_right, FiniteHistory.applyAtomic, found, same,
        encodeOutput, encodeDurable, encodeOutcome]

/-- Universal over all checked inputs, not merely a distinguished encoded subset. -/
theorem prepare_spec (business : Business state result) (input : Checked (InputType state result)) :
    (prepare business).meaning input = encodeOutput
      (FiniteHistory.applyAtomic (businessStep business) (decodeInput input).1
        (decodeInput input).2.1 (decodeInput input).2.2) := by
  have law := prepare_encoded business (decodeInput input).1
    (decodeInput input).2.1 (decodeInput input).2.2
  rw [encodeInput_decodeInput] at law
  exact law

theorem prepare_refines (business : Business state result) (input : Checked (InputType state result)) :
    decodeOutput ((prepare business).meaning input) =
      FiniteHistory.applyAtomic (businessStep business) (decodeInput input).1
        (decodeInput input).2.1 (decodeInput input).2.2 := by
  rw [prepare_spec, decodeOutput_encodeOutput]

/-- The unchanged original Keyed operation is reached transitively, not replaced. -/
theorem prepare_keyed_simulation (business : Business state result)
    (input : Checked (InputType state result)) :
    (FiniteHistory.abstract (decodeOutput ((prepare business).meaning input)).1,
      (decodeOutput ((prepare business).meaning input)).2) =
      Keyed.applyAtomic (businessStep business) (FiniteHistory.abstract (decodeInput input).1)
        (decodeInput input).2.1 (decodeInput input).2.2 := by
  rw [prepare_refines]
  exact FiniteHistory.apply_simulation _ _ _ _

/-- Exact, input-dependent credits from the real CEK derivation. These are not
    a constant-time Nat comparison claim or native allocation measurements. -/
theorem prepare_exact (business : Business state result) (input : Checked (InputType state result))
    (world : World [] .unit) :
    Reaches (.evaluate (prepare business).code (Environment.empty.cons input) .done) world
      (.returning (encodeOutput
        (FiniteHistory.applyAtomic (businessStep business) (decodeInput input).1
          (decodeInput input).2.1 (decodeInput input).2.2)) .done) world
      ((prepare business).steps input) ((prepare business).cells input) := by
  rw [← prepare_spec]
  exact (prepare business).correct input world

theorem prepare_executes (business : Business state result) (input : Checked (InputType state result))
    (world : World [] .unit) (extraSteps extraCells : Nat) :
    evaluate ((prepare business).steps input + extraSteps) ((prepare business).cells input + extraCells)
      (prepare business).code (Environment.empty.cons input) world =
      .success (encodeOutput
        (FiniteHistory.applyAtomic (businessStep business) (decodeInput input).1
          (decodeInput input).2.1 (decodeInput input).2.2)) world extraSteps extraCells :=
  (prepare_exact business input world).execute

set_option backward.isDefEq.respectTransparency.types false in
/-- On a recorded key, even the entire exact run result (value, steps, cells)
    is independent of the callback. The unselected call is not evaluated. -/
theorem recorded_run_independent (business replacement : Business state result)
    (before : Durable state result) (key request : Nat) (old : Keyed.Entry Nat (Checked result))
    (recorded : FiniteHistory.lookup before.history key = some old) :
    (applyBody business).run (Environment.empty.cons (encodeInput before key request)) =
      (applyBody replacement).run (Environment.empty.cons (encodeInput before key request)) := by
  simp only [applyBody, PureTerm.cases, call_value, pair_value, first_value, second_value,
    ref_value, Environment.cons, encodeInput, encodeDurable, Checked.parts_pair,
    lookup_encoded, recorded, Option.map_some, Library.optional, Checked.branch_right]

theorem prepare_fresh (business : Business state result) (before : Durable state result)
    (key request : Nat) (next : Checked state) (value : Checked result)
    (absent : FiniteHistory.lookup before.history key = none)
    (accepted : businessStep business before.state request = some (next, value)) :
    (prepare business).meaning (encodeInput before key request) =
      encodeOutput (FiniteHistory.commit before key request next value, .fresh value) := by
  rw [prepare_encoded, (FiniteHistory.fresh_application _ _ _ _ _ _ absent accepted).1]

theorem prepare_replay (business : Business state result) (before : Durable state result)
    (key request : Nat) (value : Checked result)
    (recorded : FiniteHistory.lookup before.history key = some ⟨request, value⟩) :
    (prepare business).meaning (encodeInput before key request) = encodeOutput (before, .replay value) := by
  rw [prepare_encoded, FiniteHistory.identical_replay _ _ _ _ _ recorded]

theorem prepare_conflict (business : Business state result) (before : Durable state result)
    (key request : Nat) (old : Keyed.Entry Nat (Checked result))
    (recorded : FiniteHistory.lookup before.history key = some old) (different : old.request ≠ request) :
    (prepare business).meaning (encodeInput before key request) = encodeOutput (before, .conflict) := by
  rw [prepare_encoded, FiniteHistory.differing_identity_conflicts _ _ _ _ _ recorded different]

theorem prepare_rejected (business : Business state result) (before : Durable state result)
    (key request : Nat) (absent : FiniteHistory.lookup before.history key = none)
    (rejected : businessStep business before.state request = none) :
    (prepare business).meaning (encodeInput before key request) = encodeOutput (before, .rejected) := by
  rw [prepare_encoded, FiniteHistory.rejected_unchanged _ _ _ _ absent rejected]

theorem prepare_unique (business : Business state result) (input : Checked (InputType state result))
    (unique : FiniteHistory.Unique (decodeInput input).1.history) :
    FiniteHistory.Unique (decodeOutput ((prepare business).meaning input)).1.history := by
  rw [prepare_refines]
  exact FiniteHistory.apply_preserves_unique _ _ _ _ unique

theorem prepare_nodup (business : Business state result) (input : Checked (InputType state result))
    (unique : (FiniteHistory.support (decodeInput input).1.history).Nodup) :
    (FiniteHistory.support (decodeOutput ((prepare business).meaning input)).1.history).Nodup :=
  (FiniteHistory.unique_iff_nodup _).mp
    (prepare_unique business input ((FiniteHistory.unique_iff_nodup _).mpr unique))

theorem prepare_extends (business : Business state result) (input : Checked (InputType state result)) :
    FiniteHistory.Extends (decodeInput input).1.history
      (decodeOutput ((prepare business).meaning input)).1.history := by
  rw [prepare_refines]
  exact FiniteHistory.apply_extends _ _ _ _

theorem prepare_preserves_record (business : Business state result) (input : Checked (InputType state result))
    (observed : Nat) (entry : Keyed.Entry Nat (Checked result))
    (recorded : FiniteHistory.lookup (decodeInput input).1.history observed = some entry) :
    FiniteHistory.lookup (decodeOutput ((prepare business).meaning input)).1.history observed = some entry := by
  rw [prepare_refines]
  exact FiniteHistory.atomic_preserves_record _ _ _ _ _ _ recorded

theorem prepare_storage_cases (business : Business state result) (input : Checked (InputType state result)) :
    (decodeOutput ((prepare business).meaning input)).1.history = (decodeInput input).1.history ∨
      ∃ value, (decodeOutput ((prepare business).meaning input)).1.history =
        ((decodeInput input).2.1, ⟨(decodeInput input).2.2, value⟩) :: (decodeInput input).1.history := by
  rw [prepare_refines]
  exact FiniteHistory.apply_storage_cases _ _ _ _

/-- Only actual calls of the certified preparation function produce events.
    The adapter is assumed to publish exactly the decoded prepared successor.
    Ordinary state changes are retained from the original model; no deletion
    or outside history mutation constructor is provided. -/
inductive Trace (business : Business state result) :
    Durable state result → Durable state result → List (Nat × Outcome result) → Prop where
  | nil (durable) : Trace business durable durable []
  | cons {before after final : Durable state result} {key request : Nat}
      {outcome : Outcome result} {events : List (Nat × Outcome result)}
      (prepared : (prepare business).meaning (encodeInput before key request) = encodeOutput (after, outcome))
      (tail : Trace business after final events) :
      Trace business before final ((key, outcome) :: events)
  | ordinary {before final : Durable state result} (next : Checked state)
      {events : List (Nat × Outcome result)}
      (tail : Trace business { before with state := next } final events) :
      Trace business before final events

theorem trace_finite_simulation (business : Business state result)
    {initial final : Durable state result} {events : List (Nat × Outcome result)}
    (trace : Trace business initial final events) :
    FiniteHistory.Trace (businessStep business) initial final events := by
  induction trace with
  | nil durable => exact FiniteHistory.Trace.nil durable
  | @cons before after final key request outcome events prepared tail ih =>
    apply FiniteHistory.Trace.cons (key := key) (request := request) (tail := ih)
    have decoded := congrArg decodeOutput prepared
    simpa only [prepare_encoded, decodeOutput_encodeOutput] using decoded
  | @ordinary before final next events tail ih => exact FiniteHistory.Trace.ordinary next ih

theorem trace_keyed_simulation (business : Business state result)
    {initial final : Durable state result} {events : List (Nat × Outcome result)}
    (trace : Trace business initial final events) :
    Keyed.Trace (businessStep business) (FiniteHistory.abstract initial) (FiniteHistory.abstract final) events :=
  FiniteHistory.trace_simulation _ (trace_finite_simulation business trace)

theorem trace_preserves_unique (business : Business state result)
    {initial final : Durable state result} {events : List (Nat × Outcome result)}
    (trace : Trace business initial final events) (unique : FiniteHistory.Unique initial.history) :
    FiniteHistory.Unique final.history :=
  FiniteHistory.trace_preserves_unique _ (trace_finite_simulation business trace) unique

theorem trace_extends (business : Business state result)
    {initial final : Durable state result} {events : List (Nat × Outcome result)}
    (trace : Trace business initial final events) : FiniteHistory.Extends initial.history final.history :=
  FiniteHistory.trace_extends _ (trace_finite_simulation business trace)

theorem trace_preserves_history (business : Business state result)
    {initial final : Durable state result} {events : List (Nat × Outcome result)}
    (trace : Trace business initial final events) (key : Nat) (entry : Keyed.Entry Nat (Checked result))
    (recorded : FiniteHistory.lookup initial.history key = some entry) :
    FiniteHistory.lookup final.history key = some entry :=
  FiniteHistory.trace_preserves_history _ (trace_finite_simulation business trace) key entry recorded

theorem at_most_one_committed_fresh_per_key (business : Business state result)
    {initial final : Durable state result} {events : List (Nat × Outcome result)}
    (trace : Trace business initial final events) (key : Nat) : Keyed.committedCount key events ≤ 1 :=
  FiniteHistory.at_most_one_committed_fresh_per_key _ (trace_finite_simulation business trace) key

theorem replay_after_arbitrary_interleaving (business : Business state result)
    {initial final : Durable state result} {events : List (Nat × Outcome result)}
    (trace : Trace business initial final events) (key request : Nat) (historical : Checked result)
    (recorded : FiniteHistory.lookup initial.history key = some ⟨request, historical⟩) :
    (prepare business).meaning (encodeInput final key request) = encodeOutput (final, .replay historical) :=
  prepare_replay business final key request historical
    (trace_preserves_history business trace key ⟨request, historical⟩ recorded)

/-- Delivery is an observation of publication, not another execution of the
    callback. Lose-response retains the actual prepared successor. -/
def observe (business : Business state result) (before : Durable state result) (key request : Nat) :
    Keyed.Delivery → Durable state result × Option (Outcome result)
  | .normal =>
    let prepared := decodeOutput ((prepare business).meaning (encodeInput before key request))
    (prepared.1, some prepared.2)
  | .abortBeforeCommit => (before, none)
  | .loseResponseAfterCommit =>
    ((decodeOutput ((prepare business).meaning (encodeInput before key request))).1, none)

theorem observe_finite_simulation (business : Business state result) (before : Durable state result)
    (key request : Nat) (delivery : Keyed.Delivery) :
    observe business before key request delivery =
      FiniteHistory.observe (businessStep business) before key request delivery := by
  cases delivery <;> simp only [observe, FiniteHistory.observe, prepare_encoded, decodeOutput_encodeOutput]

theorem observe_keyed_simulation (business : Business state result) (before : Durable state result)
    (key request : Nat) (delivery : Keyed.Delivery) :
    (FiniteHistory.abstract (observe business before key request delivery).1,
      (observe business before key request delivery).2) =
      Keyed.observe (businessStep business) (FiniteHistory.abstract before) key request delivery := by
  rw [observe_finite_simulation]
  exact FiniteHistory.observe_simulation _ _ _ _ _

theorem abort_before_commit_unchanged (business : Business state result) (before : Durable state result)
    (key request : Nat) : observe business before key request .abortBeforeCommit = (before, none) := rfl

theorem lost_response_retry_is_replay (business : Business state result) (before : Durable state result)
    (key request : Nat) (next : Checked state) (value : Checked result)
    (absent : FiniteHistory.lookup before.history key = none)
    (accepted : businessStep business before.state request = some (next, value)) :
    let durable := (observe business before key request .loseResponseAfterCommit).1
    FiniteHistory.lookup durable.history key = some ⟨request, value⟩ ∧
      (prepare business).meaning (encodeInput durable key request) = encodeOutput (durable, .replay value) := by
  dsimp only
  rw [observe_finite_simulation]
  have recovery := FiniteHistory.lost_response_retry_is_replay
    (businessStep business) before key request next value absent accepted
  exact ⟨recovery.1, prepare_replay business _ key request value recovery.1⟩

/-- Binding a universal interpretation to the actual PureFunction also retains
    that function's exact CEK execution certificate. -/
def Refines (business : Business state result)
    (implementation : PureFunction (InputType state result) (OutputType state result)) : Prop :=
  ∀ input, implementation.meaning input = encodeOutput
    (FiniteHistory.applyAtomic (businessStep business) (decodeInput input).1
      (decodeInput input).2.1 (decodeInput input).2.2)

def definition (business : Business state result) :
    Module.Definition (PureFunction (InputType state result) (OutputType state result)) :=
  ⟨⟨"Ral.Domain.FiniteHistoryCore.prepare", 1⟩, prepare business⟩

def specification (business : Business state result) :
    Module.Specification (PureFunction (InputType state result) (OutputType state result)) :=
  ⟨⟨"Ral.Domain.FiniteHistoryCore.refines", 1⟩, Refines business⟩

theorem certificate (business : Business state result) :
    Module.Certificate True (specification business) (definition business) :=
  ⟨fun _ => prepare_spec business⟩

def imported (business : Business state result) :
    PureFunction (InputType state result) (OutputType state result) :=
  (Module.importDefinition (definition business) (specification business) (certificate business) True.intro).val

/-- A real client call, through the module import rather than a model alias. -/
def client (business : Business state result) :
    PureFunction (InputType state result) (OutputType state result) :=
  (call (imported business) (ref .zero)).toFunction

theorem imported_law (business : Business state result) : Refines business (imported business) :=
  Module.import_sound (definition business) (specification business) (certificate business) True.intro

theorem client_spec (business : Business state result) (input : Checked (InputType state result)) :
    (client business).meaning input = encodeOutput
      (FiniteHistory.applyAtomic (businessStep business) (decodeInput input).1
        (decodeInput input).2.1 (decodeInput input).2.2) :=
  imported_law business input

theorem client_executes (business : Business state result) (input : Checked (InputType state result))
    (world : World [] .unit) (extraSteps extraCells : Nat) :
    evaluate ((client business).steps input + extraSteps) ((client business).cells input + extraCells)
      (client business).code (Environment.empty.cons input) world =
      .success (encodeOutput
        (FiniteHistory.applyAtomic (businessStep business) (decodeInput input).1
          (decodeInput input).2.1 (decodeInput input).2.2)) world extraSteps extraCells := by
  rw [← client_spec]
  exact (client business).executes input world

/-- No provider-name whitelist: arbitrary certified implementations expose the
    same law, with all additional premises supplied explicitly by the client. -/
theorem generic_imported_replay {Premises : Prop} (business : Business state result)
    (provider : Module.Definition (PureFunction (InputType state result) (OutputType state result)))
    (proof : Module.Certificate Premises (specification business) provider) (premises : Premises)
    (before : Durable state result) (key request : Nat) (value : Checked result)
    (recorded : FiniteHistory.lookup before.history key = some ⟨request, value⟩) :
    (Module.importDefinition provider (specification business) proof premises).val.meaning
      (encodeInput before key request) = encodeOutput (before, .replay value) := by
  have law := Module.import_sound provider (specification business) proof premises
  have applied := law (encodeInput before key request)
  rw [decodeInput_encodeInput] at applied
  simpa only [FiniteHistory.identical_replay _ _ _ _ _ recorded] using applied

end Ral.Domain.FiniteHistoryCore
