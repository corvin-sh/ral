import Ral.EffectPermissions
import Ral.RuntimeEffects
import Ral.RuntimeEffectPrograms

namespace Ral.RuntimeEffectContracts
open Native.Effects Native.External

/-- Permissions survive external refusal too: an unacknowledged proposal is not committed. -/
theorem drive_safe (p : Permissions) (replies : Nat → Reply) (cursor steps cells : Nat)
    (control : Native.Control) (world : Native.World)
    (allowed : controlAllowed p control = true) :
    WorldSafe p world (drive replies cursor steps cells control world).world := by
  induction steps generalizing cursor cells control world with
  | zero =>
    cases ht : Native.terminal control <;> simp [drive, ht, Outcome.world]
  | succ steps ih =>
    cases ht : Native.terminal control with
    | some value => simp [drive, ht, Outcome.world]
    | none =>
      simp only [drive, ht]
      have safe := step_safe p control world allowed
      cases hs : Native.step control world with
      | success value final =>
        rw [hs] at safe
        exact ⟨safe.frame, safe.silent⟩
      | failure code final =>
        rw [hs] at safe
        exact ⟨safe.frame, safe.silent⟩
      | stuck final =>
        rw [hs] at safe
        exact ⟨safe.frame, safe.silent⟩
      | next next final cost =>
        rw [hs] at safe
        by_cases admitted : cost ≤ cells
        · simp only [admitted, ite_true]
          cases hp : publication control with
          | none =>
            exact worldSafe_trans ⟨safe.frame, safe.silent⟩
              (ih cursor (cells - cost) next final safe.allowed)
          | some value =>
            cases replies cursor with
            | accepted =>
              exact worldSafe_trans ⟨safe.frame, safe.silent⟩
                (ih (cursor + 1) (cells - cost) next final safe.allowed)
            | failed code => exact worldSafe_refl p world
        · simp only [admitted, ite_false, Outcome.world]
          exact worldSafe_refl p world

theorem policy_safe (p : Permissions) (policy : MemoryPolicy) (initial : Native.World)
    (outcome : Native.External.Outcome) (safe : WorldSafe p initial outcome.world) :
    WorldSafe p initial (applyPolicy policy initial outcome).world := by
  cases policy <;> cases outcome with
  | language result =>
    cases result <;> first | exact safe | exact ⟨frame_refl p initial, safe.2⟩
  | ioFailure => first | exact safe | exact ⟨frame_refl p initial, safe.2⟩

theorem run_safe (p : Permissions) (policy : MemoryPolicy) (replies : Nat → Reply)
    (cursor steps cells : Nat) (control : Native.Control) (world : Native.World)
    (allowed : controlAllowed p control = true) :
    WorldSafe p world (run policy replies cursor steps cells control world).world :=
  policy_safe p policy world _ (drive_safe p replies cursor steps cells control world allowed)

/-- A silent component cannot consult even a failing external publication schedule. -/
theorem silent_publication (p : Permissions) (control : Native.Control)
    (allowed : controlAllowed p control = true) (silent : p.publish = false) :
    publication control = none := by
  cases control with
  | returning value rest =>
    cases rest <;> simp_all [publication, controlAllowed, continuationAllowed]
  | evaluate => rfl
  | natLoop => rfl
  | map => rfl

theorem drive_silent (p : Permissions) (replies : Nat → Reply) (cursor steps cells : Nat)
    (control : Native.Control) (world : Native.World)
    (allowed : controlAllowed p control = true) (silent : p.publish = false) :
    drive replies cursor steps cells control world =
      .language (Native.execute steps cells control world) := by
  induction steps generalizing cursor cells control world with
  | zero =>
    rw [Native.execute_zero]
    cases ht : Native.terminal control <;> simp [drive, ht]
  | succ steps ih =>
    rw [Native.execute_succ]
    cases ht : Native.terminal control with
    | some value => simp [drive, ht]
    | none =>
      simp only [drive, ht]
      have safe := step_safe p control world allowed
      cases hs : Native.step control world with
      | success => rfl
      | failure => rfl
      | stuck => rfl
      | next next final cost =>
        rw [hs] at safe
        by_cases admitted : cost ≤ cells
        · simp only [admitted, ite_true, silent_publication p control allowed silent]
          exact ih cursor (cells - cost) next final safe.allowed
        · simp [admitted]

/-- The original typed source, not a parallel effect evaluator, supplies the computation. -/
theorem compiled_silent (p : Permissions) (term : Term store event [] result)
    (world : Ral.World store event) (replies : Nat → Reply) (cursor steps cells : Nat)
    (allowed : codeAllowed p (Native.compile term) = true) (silent : p.publish = false) :
    run .keepReached replies cursor steps cells
      (.evaluate (Native.compile term) [] .done) (Native.eraseWorld world) =
      .language (Native.eraseOutcome (Ral.evaluate steps cells term Environment.empty world)) := by
  rw [run, policy_keep, drive_silent p replies cursor steps cells _ _
    (by simpa [controlAllowed, continuationAllowed] using allowed) silent]
  exact congrArg Native.External.Outcome.language
    (Native.evaluate_preservation steps cells term Environment.empty world)

theorem compiled_safe (p : Permissions) (term : Term store event [] result)
    (world : Ral.World store event) (policy : MemoryPolicy) (replies : Nat → Reply)
    (cursor steps cells : Nat) (allowed : codeAllowed p (Native.compile term) = true) :
    WorldSafe p (Native.eraseWorld world)
      (run policy replies cursor steps cells
        (.evaluate (Native.compile term) [] .done) (Native.eraseWorld world)).world :=
  run_safe p policy replies cursor steps cells _ _
    (by simpa [controlAllowed, continuationAllowed] using allowed)

/-- A complete immutable value becomes visible at one admitted local store transition.
This is sequential local atomicity, not isolation, cross-slot atomicity, or atomic file I/O. -/
theorem put_admitted (replies : Nat → Reply) (cursor steps cells address : Nat)
    (value : Value) (rest : Native.Continuation) (world : Native.World) (memory : List Value)
    (updated : Native.updateValue world.memory address value = some memory)
    (admitted : address + 2 ≤ cells) :
    drive replies cursor (steps + 1) cells (.returning value (.put address rest)) world =
      drive replies cursor steps (cells - (address + 2)) (.returning .unit rest)
        { world with memory } := by
  simp [drive, Native.terminal, Native.step, updated, admitted, publication]

theorem put_refused (replies : Nat → Reply) (cursor steps cells address : Nat)
    (value : Value) (rest : Native.Continuation) (world : Native.World) (memory : List Value)
    (updated : Native.updateValue world.memory address value = some memory)
    (refused : cells < address + 2) :
    drive replies cursor (steps + 1) cells (.returning value (.put address rest)) world =
      .language (.resource .cells world steps cells) := by
  simp [drive, Native.terminal, Native.step, updated, Nat.not_le.mpr refused]

/-- For an append-only, exclusive-writer adapter, a failed acknowledgement permits
any prefix of the attempted bytes. This conservative environment contract does not
assert that every such prefix is attainable for every specific OS error. -/
def FailedAppend (encode : Value → List α) (attempted : Value) (written : List α) : Prop :=
  ∃ suffix, written ++ suffix = encode attempted

theorem failedAppend_empty (encode : Value → List α) (attempted : Value) :
    FailedAppend encode attempted [] := ⟨encode attempted, rfl⟩

theorem failedAppend_complete (encode : Value → List α) (attempted : Value) :
    FailedAppend encode attempted (encode attempted) := ⟨[], by simp⟩

theorem failedAppend_not_absence (encode : Value → List α) (attempted : Value)
    (nonempty : encode attempted ≠ []) :
    ¬ (∀ written, FailedAppend encode attempted written → written = []) := by
  intro absent
  exact nonempty (absent _ (failedAppend_complete encode attempted))

def publisher : Permissions := ⟨[], [1], true⟩
def owner : Permissions := ⟨[], [1, 2], false⟩
def loan : Permissions × Permissions := sharedBorrow owner 1 (by decide)
def packedOwner : Permissions := ⟨[], [0], false⟩

theorem success_allowed : codeAllowed publisher (Native.compile RuntimeEffectPrograms.success) = true := by decide
theorem failure_allowed : codeAllowed publisher (Native.compile RuntimeEffectPrograms.failure) = true := by decide
theorem twice_allowed : codeAllowed publisher (Native.compile RuntimeEffectPrograms.twice) = true := by decide
theorem borrowed_allowed : codeAllowed loan.1 (Native.compile RuntimeEffectPrograms.borrowed) = true := by decide
theorem readonly_allowed : codeAllowed loan.2 (Native.compile RuntimeEffectPrograms.readonly) = true := by decide
theorem packed_allowed : codeAllowed packedOwner (Native.compile RuntimeEffectPrograms.packed) = true := by decide

theorem loan_compatible : compatible loan.1 loan.2 = true := by decide
theorem live_loan_blocks_restoration : restorationAllowed owner [loan.2] = false := by decide
theorem ended_loan_allows_restoration : restorationAllowed owner [] = true := by decide
theorem owner_write_suspended :
    codeAllowed loan.1 (Native.compile
      (RuntimeEffectPrograms.increment RuntimeEffectPrograms.address :
        Term RuntimeEffectPrograms.store .nat [] .unit)) = false := by decide

/-- Arbitrary source worlds and credits, including refused execution and I/O failures. -/
theorem borrowed_frame (world : Ral.World RuntimeEffectPrograms.store .nat)
    (policy : MemoryPolicy) (replies : Nat → Reply) (steps cells : Nat) :
    WorldSafe loan.1 (Native.eraseWorld world)
      (run policy replies 0 steps cells
        (.evaluate (Native.compile RuntimeEffectPrograms.borrowed) [] .done)
        (Native.eraseWorld world)).world :=
  compiled_safe loan.1 RuntimeEffectPrograms.borrowed world policy replies 0 steps cells borrowed_allowed

theorem borrowed_no_io (world : Ral.World RuntimeEffectPrograms.store .nat)
    (replies : Nat → Reply) (steps cells : Nat) :
    run .keepReached replies 0 steps cells
      (.evaluate (Native.compile RuntimeEffectPrograms.borrowed) [] .done) (Native.eraseWorld world) =
      .language (Native.eraseOutcome
        (Ral.evaluate steps cells RuntimeEffectPrograms.borrowed Environment.empty world)) :=
  compiled_silent loan.1 RuntimeEffectPrograms.borrowed world replies 0 steps cells borrowed_allowed rfl

end Ral.RuntimeEffectContracts
