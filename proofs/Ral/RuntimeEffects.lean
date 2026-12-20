import Ral.Native

namespace Ral.Native.External

inductive Reply where
  | accepted
  | failed (code : Nat)
  deriving Repr, DecidableEq

/-- An I/O failure means delivery is unknown. Only acknowledged publications enter
`world.eventsRev`; in particular a partial byte write is not a typed event. -/
inductive Outcome where
  | language (outcome : Native.Outcome)
  | ioFailure (code : Nat) (attempted : Value) (world : Native.World) (steps cells : Nat)
  deriving Repr, DecidableEq

namespace Outcome

def world : Outcome → Native.World
  | .language (.success _ w _ _) | .language (.failure _ w _ _)
  | .language (.resource _ w _ _) | .language (.stuck w _ _)
  | .ioFailure _ _ w _ _ => w

def stepsLeft : Outcome → Nat
  | .language (.success _ _ s _) | .language (.failure _ _ s _)
  | .language (.resource _ _ s _) | .language (.stuck _ s _)
  | .ioFailure _ _ _ s _ => s

def cellsLeft : Outcome → Nat
  | .language (.success _ _ _ c) | .language (.failure _ _ _ c)
  | .language (.resource _ _ _ c) | .language (.stuck _ _ c)
  | .ioFailure _ _ _ _ c => c

def successful : Outcome → Bool
  | .language (.success _ _ _ _) => true
  | _ => false

/-- Replace only memory; this also preserves the exact failure constructor and payload. -/
def withMemory (memory : List Value) : Outcome → Outcome
  | .language (.success v w s c) => .language (.success v { w with memory } s c)
  | .language (.failure e w s c) => .language (.failure e { w with memory } s c)
  | .language (.resource k w s c) => .language (.resource k { w with memory } s c)
  | .language (.stuck w s c) => .language (.stuck { w with memory } s c)
  | .ioFailure e v w s c => .ioFailure e v { w with memory } s c

end Outcome

/-- The only publication point, after evaluating the complete value. -/
def publication : Control → Option Value
  | .returning value (.emit _) => some value
  | _ => none

/-- Finite actual-step execution. Admission and debit precede the schedule lookup.
The schedule is indexed by publication attempts, not by machine transitions. It is
not a fairness, durability, atomic-byte-write, or concurrent-environment model. -/
def drive (replies : Nat → Reply) (cursor steps cells : Nat)
    (control : Control) (world : Native.World) : Outcome :=
  match terminal control with
  | some value => .language (.success value world steps cells)
  | none =>
    match steps with
    | 0 => .language (.resource .steps world 0 cells)
    | remaining + 1 =>
      match Native.step control world with
      | .success value final => .language (.success value final remaining cells)
      | .failure code final => .language (.failure code final remaining cells)
      | .stuck final => .language (.stuck final remaining cells)
      | .next next final cost =>
        if cost ≤ cells then
          match publication control with
          | none => drive replies cursor remaining (cells - cost) next final
          | some value =>
            match replies cursor with
            | .accepted => drive replies (cursor + 1) remaining (cells - cost) next final
            | .failed code => .ioFailure code value world remaining (cells - cost)
        else .language (.resource .cells world remaining cells)

@[simp] theorem drive_terminal (replies : Nat → Reply) (cursor steps cells : Nat)
    (value : Value) (world : Native.World) :
    drive replies cursor steps cells (.returning value .done) world =
      .language (.success value world steps cells) := by
  cases steps <;> rfl

theorem drive_emit_accepted (replies : Nat → Reply) (cursor steps cells : Nat)
    (value : Value) (rest : Continuation) (world : Native.World)
    (admitted : 2 ≤ cells) (accepted : replies cursor = .accepted) :
    drive replies cursor (steps + 1) cells (.returning value (.emit rest)) world =
      drive replies (cursor + 1) steps (cells - 2) (.returning .unit rest)
        { world with eventsRev := value :: world.eventsRev } := by
  simp [drive, terminal, Native.step, publication, admitted, accepted]

theorem drive_emit_failed (replies : Nat → Reply) (cursor steps cells code : Nat)
    (value : Value) (rest : Continuation) (world : Native.World)
    (admitted : 2 ≤ cells) (failed : replies cursor = .failed code) :
    drive replies cursor (steps + 1) cells (.returning value (.emit rest)) world =
      .ioFailure code value world steps (cells - 2) := by
  simp [drive, terminal, Native.step, publication, admitted, failed]

/-- Rejected allocation never consults or records a publication reply. -/
theorem drive_emit_cells_refused (replies : Nat → Reply) (cursor steps cells : Nat)
    (value : Value) (rest : Continuation) (world : Native.World) (short : cells < 2) :
    drive replies cursor (steps + 1) cells (.returning value (.emit rest)) world =
      .language (.resource .cells world steps cells) := by
  simp [drive, terminal, Native.step, Nat.not_le.mpr short]

theorem drive_emit_steps_refused (replies : Nat → Reply) (cursor cells : Nat)
    (value : Value) (rest : Continuation) (world : Native.World) :
    drive replies cursor 0 cells (.returning value (.emit rest)) world =
      .language (.resource .steps world 0 cells) := rfl

/-- This is correspondence to the existing evaluator, not a second P0 semantics. -/
theorem drive_all_accepted (replies : Nat → Reply) (accepted : ∀ n, replies n = .accepted)
    (cursor steps cells : Nat) (control : Control) (world : Native.World) :
    drive replies cursor steps cells control world =
      .language (Native.execute steps cells control world) := by
  induction steps generalizing cursor cells control world with
  | zero =>
    rw [Native.execute_zero]
    cases ht : terminal control <;> simp [drive, ht]
  | succ steps ih =>
    rw [Native.execute_succ]
    cases ht : terminal control with
    | some value => simp [drive, ht]
    | none =>
      simp only [drive, ht]
      cases hs : Native.step control world with
      | success value final => rfl
      | failure code final => rfl
      | stuck final => rfl
      | next next final cost =>
        by_cases hc : cost ≤ cells
        · simp only [hc, ite_true]
          cases hp : publication control <;> simp [accepted, ih]
        · simp [hc]

theorem drive_budgets (replies : Nat → Reply) (cursor steps cells : Nat)
    (control : Control) (world : Native.World) :
    (drive replies cursor steps cells control world).stepsLeft ≤ steps ∧
    (drive replies cursor steps cells control world).cellsLeft ≤ cells := by
  induction steps generalizing cursor cells control world with
  | zero =>
    cases ht : terminal control <;> simp [drive, ht, Outcome.stepsLeft, Outcome.cellsLeft]
  | succ steps ih =>
    cases ht : terminal control with
    | some value => simp [drive, ht, Outcome.stepsLeft, Outcome.cellsLeft]
    | none =>
      simp only [drive, ht]
      cases hs : Native.step control world with
      | success value final => simp [Outcome.stepsLeft, Outcome.cellsLeft]
      | failure code final => simp [Outcome.stepsLeft, Outcome.cellsLeft]
      | stuck final => simp [Outcome.stepsLeft, Outcome.cellsLeft]
      | next next final cost =>
        by_cases hc : cost ≤ cells
        · simp only [hc, ite_true]
          cases hp : publication control with
          | none =>
            exact ⟨Nat.le_trans (ih cursor (cells - cost) next final).1 (Nat.le_succ _),
              Nat.le_trans (ih cursor (cells - cost) next final).2 (Nat.sub_le _ _)⟩
          | some value =>
            cases hr : replies cursor with
            | accepted =>
              exact ⟨Nat.le_trans (ih (cursor + 1) (cells - cost) next final).1 (Nat.le_succ _),
                Nat.le_trans (ih (cursor + 1) (cells - cost) next final).2 (Nat.sub_le _ _)⟩
            | failed code => simp [Outcome.stepsLeft, Outcome.cellsLeft, Nat.sub_le]
        · simp [hc, Outcome.stepsLeft, Outcome.cellsLeft]

/-- Every ordinary step preserves the trace; the sole emit transition proposes
one event. This lemma inspects the actual Native.step, including malformed code. -/
theorem step_trace (control : Control) (world : Native.World) :
    match Native.step control world with
    | .next _ final _ =>
      final.eventsRev = (publication control).toList ++ world.eventsRev
    | .success _ final | .failure _ final | .stuck final =>
      final.eventsRev = world.eventsRev := by
  cases control with
  | evaluate code env rest =>
    cases code <;> try rfl
    case load index => cases h : lookupValue env index <;> simp [Native.step, h, publication]
    case get index => cases h : lookupValue world.memory index <;> simp [Native.step, h, publication]
  | returning value rest =>
    cases rest with
    | put index next => cases h : updateValue world.memory index value <;> simp [Native.step, h, publication]
    | _ => cases value <;> rfl
  | natLoop remaining index value env body rest =>
    cases remaining <;> rfl
  | map root description value env body rest =>
    cases description <;> cases value <;> rfl

/-- Chronological finite acknowledged publications beginning at a schedule cursor.
No assertion about unacknowledged byte delivery is made by this relation. -/
inductive Acknowledged (replies : Nat → Reply) : Nat → List Value → Prop where
  | nil (cursor : Nat) : Acknowledged replies cursor []
  | cons {cursor : Nat} {value : Value} {rest : List Value}
      (accepted : replies cursor = .accepted)
      (later : Acknowledged replies (cursor + 1) rest) :
      Acknowledged replies cursor (value :: rest)

/-- The initial logical trace is a prefix, and every new complete event has an
acknowledgement in order. Refusal never adds the attempted value to that trace. -/
theorem drive_acknowledged_trace (replies : Nat → Reply) (cursor steps cells : Nat)
    (control : Control) (world : Native.World) :
    ∃ added : List Value, Acknowledged replies cursor added ∧
      (drive replies cursor steps cells control world).world.eventsRev =
        added.reverse ++ world.eventsRev := by
  induction steps generalizing cursor cells control world with
  | zero =>
    cases ht : terminal control <;>
      exact ⟨[], .nil cursor, by simp [drive, ht, Outcome.world]⟩
  | succ steps ih =>
    cases ht : terminal control with
    | some value => exact ⟨[], .nil cursor, by simp [drive, ht, Outcome.world]⟩
    | none =>
      have trace := step_trace control world
      simp only [drive, ht]
      cases hs : Native.step control world with
      | success value final =>
        exact ⟨[], .nil cursor, by simpa [Outcome.world, hs] using trace⟩
      | failure code final =>
        exact ⟨[], .nil cursor, by simpa [Outcome.world, hs] using trace⟩
      | stuck final =>
        exact ⟨[], .nil cursor, by simpa [Outcome.world, hs] using trace⟩
      | next next final cost =>
        by_cases hc : cost ≤ cells
        · simp only [hc, ite_true]
          cases hp : publication control with
          | none =>
            obtain ⟨added, acknowledged, reached⟩ := ih cursor (cells - cost) next final
            refine ⟨added, acknowledged, ?_⟩
            have same : final.eventsRev = world.eventsRev := by simpa [hs, hp] using trace
            simpa [same] using reached
          | some value =>
            cases hr : replies cursor with
            | accepted =>
              obtain ⟨added, acknowledged, reached⟩ := ih (cursor + 1) (cells - cost) next final
              refine ⟨value :: added, .cons hr acknowledged, ?_⟩
              have emitted : final.eventsRev = value :: world.eventsRev := by
                simpa [hs, hp] using trace
              simpa [emitted, List.reverse_cons, List.append_assoc] using reached
            | failed code => exact ⟨[], .nil cursor, by simp [Outcome.world]⟩
        · exact ⟨[], .nil cursor, by simp [hc, Outcome.world]⟩

theorem acknowledged_trace_prefix (replies : Nat → Reply) (cursor steps cells : Nat)
    (control : Control) (world : Native.World) :
    ∃ added : List Value, Acknowledged replies cursor added ∧
      (drive replies cursor steps cells control world).world.eventsRev.reverse =
        world.eventsRev.reverse ++ added := by
  obtain ⟨added, acknowledged, trace⟩ :=
    drive_acknowledged_trace replies cursor steps cells control world
  exact ⟨added, acknowledged, by simp [trace]⟩

inductive MemoryPolicy where
  | keepReached
  | rollbackOnFailure
  deriving Repr, DecidableEq

/-- An explicit outer policy, not a change to P0 fail. Only local memory rolls
back: events and I/O uncertainty remain visible. There is no isolation/durability claim. -/
def applyPolicy (policy : MemoryPolicy) (initial : Native.World) (outcome : Outcome) : Outcome :=
  match policy with
  | .keepReached => outcome
  | .rollbackOnFailure =>
    if outcome.successful then outcome else outcome.withMemory initial.memory

def run (policy : MemoryPolicy) (replies : Nat → Reply) (cursor steps cells : Nat)
    (control : Control) (world : Native.World) : Outcome :=
  applyPolicy policy world (drive replies cursor steps cells control world)

@[simp] theorem policy_keep (initial : Native.World) (outcome : Outcome) :
    applyPolicy .keepReached initial outcome = outcome := rfl

@[simp] theorem policy_success (policy : MemoryPolicy) (initial reached : Native.World)
    (value : Value) (steps cells : Nat) :
    applyPolicy policy initial (.language (.success value reached steps cells)) =
      .language (.success value reached steps cells) := by
  cases policy <;> rfl

theorem policy_unsuccessful (initial : Native.World) (outcome : Outcome)
    (unsuccessful : outcome.successful = false) :
    applyPolicy .rollbackOnFailure initial outcome = outcome.withMemory initial.memory := by
  simp [applyPolicy, unsuccessful]

/-- `initial` is the drive-entry snapshot, not the last acknowledgement snapshot.
The reached world is immediately before the failing publication: earlier writes
and acknowledgements remain until this explicit memory-only policy is applied. -/
@[simp] theorem policy_io_failure (initial reached : Native.World)
    (code steps cells : Nat) (attempted : Value) :
    applyPolicy .rollbackOnFailure initial (.ioFailure code attempted reached steps cells) =
      .ioFailure code attempted { reached with memory := initial.memory } steps cells := rfl

@[simp] theorem policy_language_failure (initial reached : Native.World)
    (code steps cells : Nat) :
    applyPolicy .rollbackOnFailure initial (.language (.failure code reached steps cells)) =
      .language (.failure code { reached with memory := initial.memory } steps cells) := rfl

theorem run_io_failure (replies : Nat → Reply) (cursor steps cells : Nat)
    (control : Control) (initial reached : Native.World)
    (code stepsLeft cellsLeft : Nat) (attempted : Value)
    (failed : drive replies cursor steps cells control initial =
      .ioFailure code attempted reached stepsLeft cellsLeft) :
    run .rollbackOnFailure replies cursor steps cells control initial =
      .ioFailure code attempted { reached with memory := initial.memory } stepsLeft cellsLeft := by
  simp only [run, failed, policy_io_failure]

/-- Erasing memory yields the identical constructor, code/value, trace and credits. -/
theorem policy_preserves_observation (policy : MemoryPolicy) (initial : Native.World)
    (outcome : Outcome) :
    (applyPolicy policy initial outcome).withMemory [] = outcome.withMemory [] := by
  cases policy <;> cases outcome with
  | language result => cases result <;> rfl
  | ioFailure => rfl

theorem policy_preserves_events (policy : MemoryPolicy) (initial : Native.World)
    (outcome : Outcome) :
    (applyPolicy policy initial outcome).world.eventsRev = outcome.world.eventsRev := by
  cases policy <;> cases outcome with
  | language result => cases result <;> rfl
  | ioFailure => rfl

theorem policy_preserves_budgets (policy : MemoryPolicy) (initial : Native.World)
    (outcome : Outcome) :
    (applyPolicy policy initial outcome).stepsLeft = outcome.stepsLeft ∧
    (applyPolicy policy initial outcome).cellsLeft = outcome.cellsLeft := by
  cases policy <;> cases outcome with
  | language result => cases result <;> exact ⟨rfl, rfl⟩
  | ioFailure => exact ⟨rfl, rfl⟩

theorem policy_preserves_successful (policy : MemoryPolicy) (initial : Native.World)
    (outcome : Outcome) :
    (applyPolicy policy initial outcome).successful = outcome.successful := by
  cases policy <;> cases outcome with
  | language result => cases result <;> rfl
  | ioFailure => rfl

theorem policy_restores_memory (initial : Native.World) (outcome : Outcome)
    (unsuccessful : outcome.successful = false) :
    (applyPolicy .rollbackOnFailure initial outcome).world.memory = initial.memory := by
  rw [policy_unsuccessful initial outcome unsuccessful]
  cases outcome with
  | language result => cases result <;> rfl
  | ioFailure => rfl

theorem run_budgets (policy : MemoryPolicy) (replies : Nat → Reply)
    (cursor steps cells : Nat) (control : Control) (world : Native.World) :
    (run policy replies cursor steps cells control world).stepsLeft ≤ steps ∧
    (run policy replies cursor steps cells control world).cellsLeft ≤ cells := by
  unfold run
  rw [(policy_preserves_budgets policy world _).1,
    (policy_preserves_budgets policy world _).2]
  exact drive_budgets replies cursor steps cells control world

/-- After an acknowledged publication, failure restores memory but cannot erase
that event. This family uses the actual emit, bind and fail transitions. -/
theorem publication_then_failure (world : Native.World) (value : Value)
    (code steps cells : Nat) :
    run .rollbackOnFailure (fun _ => .accepted) 0 (steps + 3) (cells + 3)
      (.returning value (.emit (.bind [] (.fail code) .done))) world =
      .language (.failure code { world with eventsRev := value :: world.eventsRev }
        steps cells) := by
  simp [run, drive, terminal, Native.step, publication, applyPolicy,
    Outcome.successful, Outcome.withMemory]

/-- Full-world rollback is false even for a single-threaded, finite execution. -/
theorem publication_prevents_full_world_rollback (world : Native.World) (value : Value)
    (code steps cells : Nat) :
    (run .rollbackOnFailure (fun _ => .accepted) 0 (steps + 3) (cells + 3)
      (.returning value (.emit (.bind [] (.fail code) .done))) world).world ≠ world := by
  rw [publication_then_failure]
  intro same
  have lengths := congrArg (fun w : Native.World => w.eventsRev.length) same
  simp only [Outcome.world, List.length_cons] at lengths
  omega

end Ral.Native.External
