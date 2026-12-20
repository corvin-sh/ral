import Lean.Elab.Tactic.Omega

/-!
Abstract atomic state obligations for the bounded local storage profile. This
models quota transitions and visibility decisions, NOT SQLite transaction
execution, Rust lowering, the filesystem, crash durability, identity, or
HMAC implementation. A native refinement proof is a separate obligation.
-/
namespace Storage

structure Quota where
  limit : Nat
  used : Nat
  reserved : Nat
  deriving DecidableEq, Repr

def reserve (before : Quota) (amount : Nat) : Option Quota :=
  if before.used + before.reserved + amount ≤ before.limit then
    some { before with reserved := before.reserved + amount }
  else none

theorem reserve_preserves_limit (before after : Quota) (amount : Nat)
    (h : reserve before amount = some after) :
    after.used + after.reserved ≤ after.limit := by
  by_cases allowed : before.used + before.reserved + amount ≤ before.limit
  · simp [reserve, allowed] at h
    cases h
    simpa [Nat.add_assoc] using allowed
  · simp [reserve, allowed] at h

def consume (before : Quota) (amount : Nat) : Option Quota :=
  if amount ≤ before.reserved then
    some { before with used := before.used + amount,
                       reserved := before.reserved - amount }
  else none

theorem consume_preserves_limit (before after : Quota) (amount : Nat)
    (bounded : before.used + before.reserved ≤ before.limit)
    (h : consume before amount = some after) :
    after.used + after.reserved ≤ after.limit := by
  by_cases available : amount ≤ before.reserved
  · simp [consume, available] at h
    cases h
    dsimp
    omega
  · simp [consume, available] at h

def returnReservation (before : Quota) (amount : Nat) : Option Quota :=
  if amount ≤ before.reserved then
    some { before with reserved := before.reserved - amount }
  else none

theorem return_preserves_limit (before after : Quota) (amount : Nat)
    (bounded : before.used + before.reserved ≤ before.limit)
    (h : returnReservation before amount = some after) :
    after.used + after.reserved ≤ after.limit := by
  by_cases available : amount ≤ before.reserved
  · simp [returnReservation, available] at h
    cases h
    dsimp
    omega
  · simp [returnReservation, available] at h

inductive Settlement where
  | reserved | consumed | returned
  deriving DecidableEq, Repr

def settle (old : Settlement) (requested : Settlement) : Option Settlement :=
  if old = requested then some old
  else if old = .reserved ∧ (requested = .consumed ∨ requested = .returned) then
    some requested
  else none

theorem consumed_cannot_return : settle .consumed .returned = none := by
  rfl

theorem returned_cannot_consume : settle .returned .consumed = none := by
  rfl

theorem consumed_replay_does_not_settle_twice : settle .consumed .consumed = some .consumed := by
  rfl

inductive Publication where
  | staged | publishing | ready | deleted
  deriving DecidableEq, Repr

def visible (state : Publication) : Bool := decide (state = .ready)

theorem staged_not_visible : visible .staged = false := by rfl
theorem intent_not_visible : visible .publishing = false := by rfl
theorem tombstone_not_visible : visible .deleted = false := by rfl

structure Link where
  owner : Nat
  tenant : Nat
  epoch : Nat
  version : Nat
  cacheGeneration : Nat
  historyGeneration : Nat
  expiresAt : Nat
  deriving DecidableEq, Repr

def linkAllowed (link : Link) (owner tenant epoch version cacheGeneration historyGeneration now : Nat) : Prop :=
  link.owner = owner ∧ link.tenant = tenant ∧ link.epoch = epoch ∧
  link.version = version ∧ link.cacheGeneration = cacheGeneration ∧
  link.historyGeneration = historyGeneration ∧ now < link.expiresAt

theorem revoked_epoch_rejects (link : Link) (owner tenant epoch version generation history now : Nat)
    (revoked : link.epoch ≠ epoch) :
    ¬ linkAllowed link owner tenant epoch version generation history now := by
  simp [linkAllowed, revoked]

theorem old_generation_rejects (link : Link) (owner tenant epoch version generation history now : Nat)
    (old : link.cacheGeneration ≠ generation) :
    ¬ linkAllowed link owner tenant epoch version generation history now := by
  simp [linkAllowed, old]

theorem old_history_rejects (link : Link) (owner tenant epoch version generation history now : Nat)
    (old : link.historyGeneration ≠ history) :
    ¬ linkAllowed link owner tenant epoch version generation history now := by
  simp [linkAllowed, old]

theorem expired_rejects (link : Link) (owner tenant epoch version generation history now : Nat)
    (expired : link.expiresAt ≤ now) :
    ¬ linkAllowed link owner tenant epoch version generation history now := by
  simp [linkAllowed]
  omega

end Storage
