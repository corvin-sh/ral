import Lean.Elab.Tactic.Omega

/-!
Atomic durable-work safety model. This is NOT a refinement proof for the
parser, lowering, Rust runtime, SQLite, clocks, native worker or filesystem.
The model takes serialized durable commits and a monotone increasing claim
generation as premises. External irreversible effects are not represented.
Recovery/liveness additionally needs resumed workers, fair scheduling, a
bounded failure rate, available SQLite, trustworthy wall time and successful
business guards. A cooperative compensation step is a new transition, not an
undo of any external action.
-/
namespace DurableWork

inductive Status where
  | ready | leased | acked | dead
  deriving DecidableEq, Repr

structure State where
  history : Nat
  generation : Nat
  expiry : Nat
  status : Status
  applications : Nat
  receipts : Nat
  audits : Nat
  deriving DecidableEq, Repr

-- One BEGIN IMMEDIATE/COMMIT changes ownership atomically; the receipt,
-- application, required audit and acknowledgement are one successor.
def claim (s : State) (newExpiry : Nat) : State :=
  if s.status = .ready ∨ s.status = .leased then
    { s with
      generation := s.generation + 1
      expiry := newExpiry
      status := .leased }
  else s

def ack (s : State) (token claimedHistory now : Nat) : State :=
  if token = s.generation ∧ claimedHistory = s.history ∧
      now < s.expiry ∧ s.status = .leased then
    { s with
      status := .acked
      applications := s.applications + 1
      receipts := s.receipts + 1
      audits := s.audits + 1 }
  else s

def restore (s : State) : State := { s with history := s.history + 1 }

theorem stale_claim_cannot_ack (s : State) (token claimedHistory now : Nat)
    (stale : token ≠ s.generation) : ack s token claimedHistory now = s := by
  simp [ack, stale]

theorem stale_history_cannot_ack (s : State) (token claimedHistory now : Nat)
    (stale : claimedHistory ≠ s.history) : ack s token claimedHistory now = s := by
  simp [ack, stale]

theorem prior_history_cannot_ack (s : State) (token now : Nat) :
    ack (restore s) token s.history now = restore s := by
  apply stale_history_cannot_ack
  simp [restore]

theorem expired_claim_cannot_ack (s : State) (token claimedHistory now : Nat)
    (expired : s.expiry ≤ now) : ack s token claimedHistory now = s := by
  simp [ack, Nat.not_lt.mpr expired]

theorem superseded_owner_cannot_ack (s : State) (token now expiry : Nat)
    (old : token = s.generation)
    (eligible : s.status = .ready ∨ s.status = .leased) :
    ack (claim s expiry) token s.history now = claim s expiry := by
  apply stale_claim_cannot_ack
  simp [claim, eligible, old]

theorem acknowledged_message_cannot_be_reclaimed (s : State) (expiry : Nat)
    (done : s.status = .acked) : claim s expiry = s := by
  simp [claim, done]

theorem accepted_ack_publishes_receipt_effect_and_audit_together
    (s : State) (now : Nat) (live : now < s.expiry)
    (leased : s.status = .leased) :
    (ack s s.generation s.history now).status = .acked ∧
    (ack s s.generation s.history now).applications = s.applications + 1 ∧
    (ack s s.generation s.history now).receipts = s.receipts + 1 ∧
    (ack s s.generation s.history now).audits = s.audits + 1 := by
  simp [ack, live, leased]

theorem replay_after_ack_has_no_effect (s : State) (now : Nat)
    (done : s.status = .acked) : ack s s.generation s.history now = s := by
  simp [ack, done]

-- A checkpoint is durable only if its owner's generation and lease are
-- current; checkpoint replay in the same lease is idempotent for equal value.
structure Job where
  owner : Nat
  history : Nat
  expiry : Nat
  checkpoint : Nat
  deriving DecidableEq, Repr

def save (j : Job) (token claimedHistory now value : Nat) : Job :=
  if token = j.owner ∧ claimedHistory = j.history ∧ now < j.expiry then
    { j with checkpoint := value }
  else j

def restoreJob (j : Job) : Job := { j with history := j.history + 1 }

theorem stale_checkpoint_unchanged (j : Job) (token claimedHistory now value : Nat)
    (stale : token ≠ j.owner) : save j token claimedHistory now value = j := by
  simp [save, stale]

theorem prior_history_cannot_checkpoint (j : Job) (token now value : Nat) :
    save (restoreJob j) token j.history now value = restoreJob j := by
  simp [save, restoreJob]

theorem replay_same_checkpoint (j : Job) (now value : Nat)
    (live : now < j.expiry) :
    save (save j j.owner j.history now value) j.owner j.history now value =
      save j j.owner j.history now value := by
  simp [save, live]

end DurableWork
