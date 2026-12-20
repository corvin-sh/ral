import Ral.Native

namespace Ral.Native.Effects

/-- Logical permissions for immutable P0 values in addressable store slots. -/
structure Permissions where
  reads : List Nat
  writes : List Nat
  publish : Bool
  deriving Repr, DecidableEq

def readAllowed (p : Permissions) (address : Nat) : Bool :=
  decide (address ∈ p.reads ∨ address ∈ p.writes)

def writeAllowed (p : Permissions) (address : Nat) : Bool :=
  decide (address ∈ p.writes)

/-- Check every deferred body, including both branches and static callees. -/
def codeAllowed (p : Permissions) : Code → Bool
  | .load _ | .literal _ | .fail _ => true
  | .bind value body => codeAllowed p value && codeAllowed p body
  | .successor value | .first value | .second value | .left value | .right value
  | .roll value | .unroll value => codeAllowed p value
  | .pair first second => codeAllowed p first && codeAllowed p second
  | .cases value lhs rhs => codeAllowed p value && codeAllowed p lhs && codeAllowed p rhs
  | .natFold count initial body =>
      codeAllowed p count && codeAllowed p initial && codeAllowed p body
  | .fold _ value body => codeAllowed p value && codeAllowed p body
  | .call function argument => codeAllowed p function && codeAllowed p argument
  | .get address => readAllowed p address
  | .put address value => writeAllowed p address && codeAllowed p value
  | .emit value => p.publish && codeAllowed p value

def continuationAllowed (p : Permissions) : Continuation → Bool
  | .done => true
  | .bind _ body next | .pairFirst _ body next
  | .natInitial _ _ body next | .natNext _ _ _ body next
  | .fold _ _ body next | .foldApply _ body next
  | .mapPair _ _ _ _ body next | .call body next =>
      codeAllowed p body && continuationAllowed p next
  | .successor next | .pairSecond _ next | .first next | .second next
  | .left next | .right next | .roll next | .unroll next => continuationAllowed p next
  | .cases _ lhs rhs next | .natCount _ lhs rhs next =>
      codeAllowed p lhs && codeAllowed p rhs && continuationAllowed p next
  | .put address next => writeAllowed p address && continuationAllowed p next
  | .emit next => p.publish && continuationAllowed p next

def controlAllowed (p : Permissions) : Control → Bool
  | .evaluate code _ rest => codeAllowed p code && continuationAllowed p rest
  | .returning _ rest => continuationAllowed p rest
  | .natLoop _ _ _ _ body rest | .map _ _ _ _ body rest =>
      codeAllowed p body && continuationAllowed p rest

/-- Observational framing includes absent addresses, not merely valid indices. -/
def Frame (p : Permissions) (before after : World) : Prop :=
  ∀ address, address ∉ p.writes →
    lookupValue after.memory address = lookupValue before.memory address

@[simp] theorem frame_refl (p : Permissions) (world : World) : Frame p world world :=
  fun _ _ => rfl

@[simp] theorem frame_events (p : Permissions) (world : World) (events : List Value) :
    Frame p world { world with eventsRev := events } := fun _ _ => rfl

theorem frame_trans {p : Permissions} {first middle last : World}
    (left : Frame p first middle) (right : Frame p middle last) : Frame p first last :=
  fun address outside => (right address outside).trans (left address outside)

theorem lookupValue_update_other {before after : List Value} {index address : Nat}
    {value : Value} (updated : updateValue before index value = some after)
    (different : address ≠ index) : lookupValue after address = lookupValue before address := by
  induction before generalizing index address after with
  | nil => simp [updateValue] at updated
  | cons first rest ih =>
    cases index with
    | zero =>
      simp only [updateValue, Option.some.injEq] at updated
      subst after
      cases address with
      | zero => exact False.elim (different rfl)
      | succ address => rfl
    | succ index =>
      cases hu : updateValue rest index value with
      | none => simp [updateValue, hu] at updated
      | some memory =>
        simp only [updateValue, hu, Option.map_some, Option.some.injEq] at updated
        subst after
        cases address with
        | zero => rfl
        | succ address =>
          exact ih hu (fun equal => different (congrArg Nat.succ equal))

theorem frame_update {p : Permissions} {before : World} {memory : List Value}
    {index : Nat} {value : Value} (owned : index ∈ p.writes)
    (updated : updateValue before.memory index value = some memory) :
    Frame p before { before with memory } := by
  intro address outside
  apply lookupValue_update_other updated
  intro equal
  subst address
  exact outside owned

def stepWorld : StepResult → World
  | .next _ world _ | .success _ world | .failure _ world | .stuck world => world

/-- A single actual Native transition, including all terminal outcomes. -/
structure StepSafe (p : Permissions) (before : World) (result : StepResult) : Prop where
  allowed : match result with
    | .next control _ _ => controlAllowed p control = true
    | _ => True
  frame : Frame p before (stepWorld result)
  silent : p.publish = false → (stepWorld result).eventsRev = before.eventsRev

@[simp] theorem stepSafe_next_iff (p : Permissions) (before after : World)
    (control : Control) (cells : Nat) :
    StepSafe p before (.next control after cells) ↔
      controlAllowed p control = true ∧ Frame p before after ∧
        (p.publish = false → after.eventsRev = before.eventsRev) :=
  ⟨fun h => ⟨h.allowed, h.frame, h.silent⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

@[simp] theorem stepSafe_success_iff (p : Permissions) (before after : World) (value : Value) :
    StepSafe p before (.success value after) ↔
      Frame p before after ∧ (p.publish = false → after.eventsRev = before.eventsRev) :=
  ⟨fun h => ⟨h.frame, h.silent⟩, fun h => ⟨True.intro, h.1, h.2⟩⟩

@[simp] theorem stepSafe_failure_iff (p : Permissions) (before after : World) (code : Nat) :
    StepSafe p before (.failure code after) ↔
      Frame p before after ∧ (p.publish = false → after.eventsRev = before.eventsRev) :=
  ⟨fun h => ⟨h.frame, h.silent⟩, fun h => ⟨True.intro, h.1, h.2⟩⟩

@[simp] theorem stepSafe_stuck_iff (p : Permissions) (before after : World) :
    StepSafe p before (.stuck after) ↔
      Frame p before after ∧ (p.publish = false → after.eventsRev = before.eventsRev) :=
  ⟨fun h => ⟨h.frame, h.silent⟩, fun h => ⟨True.intro, h.1, h.2⟩⟩

/-- No typing or budget-escape premise: malformed targets are framed too. -/
theorem step_safe (p : Permissions) (control : Control) (world : World)
    (allowed : controlAllowed p control = true) : StepSafe p world (step control world) := by
  cases control with
  | evaluate code env rest =>
    cases code <;>
      simp_all [step, controlAllowed, continuationAllowed, codeAllowed, Bool.and_eq_true,
        and_assoc]
    all_goals split <;> simp_all [controlAllowed]
  | returning value rest =>
    cases rest with
    | put address next =>
      simp only [controlAllowed, continuationAllowed, Bool.and_eq_true] at allowed
      have owned : address ∈ p.writes := by simpa [writeAllowed] using allowed.1
      cases updated : updateValue world.memory address value with
      | none => simp [step, updated]
      | some memory =>
        simp only [step, updated, stepSafe_next_iff, controlAllowed]
        exact ⟨allowed.2, frame_update owned updated, fun _ => True.intro⟩
    | emit next =>
      simp_all [step, controlAllowed, continuationAllowed, Bool.and_eq_true]
    | _ =>
      cases value <;>
        simp_all [step, controlAllowed, continuationAllowed, Bool.and_eq_true,
          and_assoc, asNat, parts, branch, unroll]
  | natLoop remaining index value env body rest =>
    cases remaining <;>
      simp_all [step, controlAllowed, continuationAllowed, Bool.and_eq_true]
  | map root description value env body rest =>
    cases description <;> cases value <;>
      simp_all [step, controlAllowed, continuationAllowed, Bool.and_eq_true,
        branch, parts]

def outcomeWorld : Outcome → World
  | .success _ world _ _ | .failure _ world _ _ | .resource _ world _ _
  | .stuck world _ _ => world

def WorldSafe (p : Permissions) (before after : World) : Prop :=
  Frame p before after ∧ (p.publish = false → after.eventsRev = before.eventsRev)

@[simp] theorem worldSafe_refl (p : Permissions) (world : World) : WorldSafe p world world :=
  ⟨frame_refl p world, fun _ => rfl⟩

theorem worldSafe_trans {p : Permissions} {first middle last : World}
    (left : WorldSafe p first middle) (right : WorldSafe p middle last) :
    WorldSafe p first last :=
  ⟨frame_trans left.1 right.1, fun silent => (right.2 silent).trans (left.2 silent)⟩

theorem execute_safe (p : Permissions) (steps cells : Nat) (control : Control) (world : World)
    (allowed : controlAllowed p control = true) :
    WorldSafe p world (outcomeWorld (execute steps cells control world)) := by
  induction steps generalizing cells control world with
  | zero =>
    rw [execute_zero]
    cases terminal control <;> exact worldSafe_refl p world
  | succ steps ih =>
    rw [execute_succ]
    cases ht : terminal control with
    | some value => exact worldSafe_refl p world
    | none =>
      have safe := step_safe p control world allowed
      cases hs : step control world with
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
        · simpa only [ht, admitted, ite_true] using
            worldSafe_trans ⟨safe.frame, safe.silent⟩
              (ih (cells - cost) next final safe.allowed)
        · simpa only [ht, admitted, ite_false, outcomeWorld] using worldSafe_refl p world

theorem execute_frame (p : Permissions) (steps cells : Nat) (control : Control) (world : World)
    (allowed : controlAllowed p control = true) :
    Frame p world (outcomeWorld (execute steps cells control world)) :=
  (execute_safe p steps cells control world allowed).1

theorem execute_silent (p : Permissions) (steps cells : Nat) (control : Control) (world : World)
    (allowed : controlAllowed p control = true) (silent : p.publish = false) :
    (outcomeWorld (execute steps cells control world)).eventsRev = world.eventsRev :=
  (execute_safe p steps cells control world allowed).2 silent

theorem evaluate_safe (p : Permissions) (steps cells : Nat) (code : Code)
    (env : List Value) (world : World) (allowed : codeAllowed p code = true) :
    WorldSafe p world (outcomeWorld (evaluate steps cells code env world)) :=
  execute_safe p steps cells (.evaluate code env .done) world
    (by simpa [controlAllowed, continuationAllowed] using allowed)

theorem evaluate_frame (p : Permissions) (steps cells : Nat) (code : Code)
    (env : List Value) (world : World) (allowed : codeAllowed p code = true) :
    Frame p world (outcomeWorld (evaluate steps cells code env world)) :=
  (evaluate_safe p steps cells code env world allowed).1

theorem evaluate_silent (p : Permissions) (steps cells : Nat) (code : Code)
    (env : List Value) (world : World) (allowed : codeAllowed p code = true)
    (silent : p.publish = false) :
    (outcomeWorld (evaluate steps cells code env world)).eventsRev = world.eventsRev :=
  (evaluate_safe p steps cells code env world allowed).2 silent

/-- Active components may share reads, but a write excludes the other's reads and writes. -/
def compatible (left right : Permissions) : Bool :=
  left.writes.all (fun address => !readAllowed right address) &&
    right.writes.all (fun address => !readAllowed left address)

theorem compatible_iff (left right : Permissions) : compatible left right = true ↔
    (∀ address, address ∈ left.writes → address ∉ right.reads ∧ address ∉ right.writes) ∧
    (∀ address, address ∈ right.writes → address ∉ left.reads ∧ address ∉ left.writes) := by
  simp [compatible, readAllowed, List.all_eq_true]

theorem compatible_symm {left right : Permissions} (h : compatible left right = true) :
    compatible right left = true :=
  (compatible_iff right left).2 ⟨((compatible_iff left right).1 h).2,
    ((compatible_iff left right).1 h).1⟩

/-- Refutes a write claim while another active component can read that slot. -/
theorem incompatible_write_read {left right : Permissions} {address : Nat}
    (write : writeAllowed left address = true) (read : readAllowed right address = true) :
    compatible left right = false := by
  have hw : address ∈ left.writes := by simpa [writeAllowed] using write
  have hr : address ∈ right.reads ∨ address ∈ right.writes := by
    simpa [readAllowed] using read
  cases h : compatible left right with
  | false => rfl
  | true =>
    have excluded := ((compatible_iff left right).1 h).1 address hw
    exact False.elim (hr.elim excluded.1 excluded.2)

/-- A component's own write capability also permits reading the slot being written. -/
theorem put_get_allowed (p : Permissions) (address : Nat) (owned : address ∈ p.writes) :
    codeAllowed p (.put address (.get address)) = true := by
  simp [codeAllowed, writeAllowed, readAllowed, owned]

/-- Event silence cannot hide a memory conflict with a distinct active role. -/
theorem compatible_publish_false (left right : Permissions) :
    compatible { left with publish := false } right = compatible left right := rfl

/-- The caller supplies the complete set of other active roles. This data does not assert
    global uniqueness of Lean values or dynamically manage lifetimes. -/
def compatibleWith (candidate : Permissions) (active : List Permissions) : Bool :=
  active.all (compatible candidate)

def restorationAllowed (original : Permissions) (remainingActive : List Permissions) : Bool :=
  compatibleWith original remainingActive

theorem compatibleWith_iff (candidate : Permissions) (active : List Permissions) :
    compatibleWith candidate active = true ↔
      ∀ other, other ∈ active → compatible candidate other = true := by
  simp [compatibleWith, List.all_eq_true]

/-- Restoration is admitted only by checking every remaining active component. -/
theorem restorationAllowed_iff (original : Permissions) (remainingActive : List Permissions) :
    restorationAllowed original remainingActive = true ↔
      ∀ other, other ∈ remainingActive → compatible original other = true :=
  compatibleWith_iff original remainingActive

@[simp] theorem restorationAllowed_empty (original : Permissions) :
    restorationAllowed original [] = true := rfl

theorem restoration_rejected_by_active_reader (original reader : Permissions)
    (remainingActive : List Permissions) (address : Nat)
    (present : reader ∈ remainingActive) (owned : address ∈ original.writes)
    (reads : readAllowed reader address = true) :
    restorationAllowed original remainingActive = false := by
  have conflict : compatible original reader = false :=
    incompatible_write_read (by simpa [writeAllowed] using owned) reads
  cases h : restorationAllowed original remainingActive with
  | false => rfl
  | true =>
    have admitted := ((restorationAllowed_iff original remainingActive).1 h) reader present
    rw [conflict] at admitted
    cases admitted

/-- Shared borrowing requires original write ownership. All duplicate occurrences of the
    suspended write are removed. This is a checked logical composition, not global linearity. -/
def sharedBorrow (owner : Permissions) (address : Nat) (_owned : address ∈ owner.writes) :
    Permissions × Permissions :=
  (⟨address :: owner.reads, owner.writes.filter (fun slot => slot != address), owner.publish⟩,
   ⟨[address], [], false⟩)

theorem sharedBorrow_compatible (owner : Permissions) (address : Nat)
    (owned : address ∈ owner.writes) :
    compatible (sharedBorrow owner address owned).1 (sharedBorrow owner address owned).2 = true := by
  apply (compatible_iff _ _).2
  simp [sharedBorrow, List.mem_filter]

theorem sharedBorrow_owner_read (owner : Permissions) (address : Nat)
    (owned : address ∈ owner.writes) :
    readAllowed (sharedBorrow owner address owned).1 address = true := by
  simp [sharedBorrow, readAllowed]

theorem sharedBorrow_borrower_read (owner : Permissions) (address : Nat)
    (owned : address ∈ owner.writes) :
    readAllowed (sharedBorrow owner address owned).2 address = true := by
  simp [sharedBorrow, readAllowed]

theorem sharedBorrow_owner_no_write (owner : Permissions) (address : Nat)
    (owned : address ∈ owner.writes) :
    writeAllowed (sharedBorrow owner address owned).1 address = false := by
  simp [sharedBorrow, writeAllowed]

theorem sharedBorrow_borrower_no_write (owner : Permissions) (address slot : Nat)
    (owned : address ∈ owner.writes) :
    writeAllowed (sharedBorrow owner address owned).2 slot = false := by
  simp [sharedBorrow, writeAllowed]

theorem sharedBorrow_borrower_silent (owner : Permissions) (address : Nat)
    (owned : address ∈ owner.writes) : (sharedBorrow owner address owned).2.publish = false := rfl

/-- Keeping the old exclusive owner active alongside its loan is explicitly incompatible. -/
theorem sharedBorrow_original_incompatible (owner : Permissions) (address : Nat)
    (owned : address ∈ owner.writes) :
    compatible owner (sharedBorrow owner address owned).2 = false :=
  incompatible_write_read (by simpa [writeAllowed] using owned)
    (sharedBorrow_borrower_read owner address owned)


/-- A live loan anywhere in the complete active list blocks exclusive restoration. -/
theorem sharedBorrow_restoration_rejected (owner : Permissions) (address : Nat)
    (owned : address ∈ owner.writes) (remainingActive : List Permissions)
    (present : (sharedBorrow owner address owned).2 ∈ remainingActive) :
    restorationAllowed owner remainingActive = false :=
  restoration_rejected_by_active_reader owner (sharedBorrow owner address owned).2
    remainingActive address present owned (sharedBorrow_borrower_read owner address owned)

end Ral.Native.Effects
