import Lean.Elab.Tactic.Omega

/-!
Atomic abstract model of a two-account transfer composed with keyed history,
outbox and inbox deduplication. The atomic commit/rollback and durable recovery
semantics are premises, NOT proven properties of rusqlite, the generated Rust
callback, HTTP, worker delivery, disk flush or the compiler. No external effect
is executed in a replayable body. The inbox identity includes the event's
complete target/arguments, and the outbox event is immutable in this model.
-/
namespace TransactionComposition

structure State where
  «from» : Nat
  to : Nat
  deriving DecidableEq, Repr

structure Receipt where
  identity : Nat
  historical : State
  deriving DecidableEq, Repr

structure Durable where
  accounts : State
  keyed : Nat → Option Receipt
  inbox : Nat → Option Receipt
  outbox : Nat → Option Nat

inductive Outcome where
  | committed (result : State)
  | replay (result : State)
  | conflict
  | rejected
  | unknown
  deriving DecidableEq, Repr

-- No operation consumes an identifier on rejection. Outbox publication and
-- both account updates occur in the same abstract successor state.
def transfer (before : Durable) (key event identity amount : Nat) : Durable × Outcome :=
  match before.keyed key with
  | some old =>
    if old.identity = identity then (before, .replay old.historical)
    else (before, .conflict)
  | none =>
    match before.inbox event with
    | some old =>
      if old.identity = identity then (before, .replay old.historical)
      else (before, .conflict)
    | none =>
      if 0 < amount ∧ amount ≤ before.accounts.from ∧ before.outbox event = none then
        let next : State := { «from» := before.accounts.from - amount, to := before.accounts.to + amount }
        let receipt := { identity := identity, historical := next }
        ({ accounts := next
           keyed := fun k => if k = key then some receipt else before.keyed k
           inbox := fun e => if e = event then some receipt else before.inbox e
           outbox := fun e => if e = event then some identity else before.outbox e }, .committed next)
      else (before, .rejected)

theorem fresh_publishes_state_receipt_inbox_and_outbox_together
    (before : Durable) (key event identity amount : Nat)
    (newKey : before.keyed key = none)
    (newEvent : before.inbox event = none)
    (positive : 0 < amount)
    (funded : amount ≤ before.accounts.from)
    (outboxFree : before.outbox event = none) :
    let after := (transfer before key event identity amount).1
    after.accounts = ⟨before.accounts.from - amount, before.accounts.to + amount⟩ ∧
    after.keyed key = some ⟨identity, after.accounts⟩ ∧
    after.inbox event = some ⟨identity, after.accounts⟩ ∧
    after.outbox event = some identity := by
  simp [transfer, newKey, newEvent, positive, funded, outboxFree]

-- Finite integer conservation; the compiler's i64-range obligations are
-- additional obligations, not derived from unbounded Nat arithmetic.
theorem conserved (before : Durable) (key event identity amount : Nat)
    (result : State) (accepted : (transfer before key event identity amount).2 = .committed result) :
    result.from + result.to = before.accounts.from + before.accounts.to := by
  cases keyed : before.keyed key with
  | some receipt =>
    by_cases same : receipt.identity = identity
    · simp [transfer, keyed, same] at accepted
    · simp [transfer, keyed, same] at accepted
  | none =>
    cases inbox : before.inbox event with
    | some receipt =>
      by_cases same : receipt.identity = identity
      · simp [transfer, keyed, inbox, same] at accepted
      · simp [transfer, keyed, inbox, same] at accepted
    | none =>
      by_cases allowed : 0 < amount ∧ amount ≤ before.accounts.from ∧ before.outbox event = none
      · simp [transfer, keyed, inbox, allowed] at accepted
        subst result
        dsimp
        omega
      · simp [transfer, keyed, inbox, allowed] at accepted

theorem same_key_replays_without_effect (before : Durable) (key event identity amount : Nat)
    (receipt : Receipt) (stored : before.keyed key = some receipt)
    (same : receipt.identity = identity) :
    transfer before key event identity amount = (before, .replay receipt.historical) := by
  simp [transfer, stored, same]

theorem different_key_identity_conflicts (before : Durable) (key event identity amount : Nat)
    (receipt : Receipt) (stored : before.keyed key = some receipt)
    (different : receipt.identity ≠ identity) :
    transfer before key event identity amount = (before, .conflict) := by
  simp [transfer, stored, different]

theorem rejected_has_no_partial_publication (before : Durable) (key event identity amount : Nat)
    (rejected : (transfer before key event identity amount).2 = .rejected) :
    (transfer before key event identity amount).1 = before := by
  cases keyed : before.keyed key with
  | some receipt =>
    by_cases same : receipt.identity = identity
    · simp [transfer, keyed, same] at rejected
    · simp [transfer, keyed, same] at rejected
  | none =>
    cases inbox : before.inbox event with
    | some receipt =>
      by_cases same : receipt.identity = identity
      · simp [transfer, keyed, inbox, same] at rejected
      · simp [transfer, keyed, inbox, same] at rejected
    | none =>
      by_cases allowed : 0 < amount ∧ amount ≤ before.accounts.from ∧ before.outbox event = none
      · simp [transfer, keyed, inbox, allowed] at rejected
      · simp [transfer, keyed, inbox, allowed]

theorem same_inbox_replays_without_effect (before : Durable) (key event identity amount : Nat)
    (absent : before.keyed key = none) (receipt : Receipt)
    (stored : before.inbox event = some receipt)
    (same : receipt.identity = identity) :
    transfer before key event identity amount = (before, .replay receipt.historical) := by
  simp [transfer, absent, stored, same]

-- Negative trace: replay-first dispatch is not safe for authorization.
-- A historical receipt does not entail present authority.
example : ∃ (history : Durable), history.keyed 7 = some ⟨3, ⟨4, 6⟩⟩ ∧
    (transfer history 7 9 3 1).2 = .replay ⟨4, 6⟩ := by
  refine ⟨{ accounts := ⟨0, 10⟩, keyed := fun k => if k = 7 then some ⟨3, ⟨4, 6⟩⟩ else none,
              inbox := fun _ => none, outbox := fun _ => none }, ?_, ?_⟩
  · simp
  · simp [transfer]

-- A decision made from a prior attempt cannot be reused after a concurrent
-- commit: the fresh state has insufficient funds and yields no publication.
example : ∃ (before : Durable), before.accounts.from = 1 ∧
    (transfer before 17 18 19 7).2 = .rejected ∧
    (transfer before 17 18 19 7).1 = before := by
  refine ⟨{ accounts := ⟨1, 9⟩, keyed := fun _ => none,
              inbox := fun _ => none, outbox := fun _ => none }, ?_, ?_, ?_⟩
  · rfl
  · simp [transfer]
  · simp [transfer]

end TransactionComposition
