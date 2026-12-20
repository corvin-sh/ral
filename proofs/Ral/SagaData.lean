import Ral.DomainAuthority

namespace Ral.DomainSaga

/-- Injective adapter encodings of the entire immutable job/effect request, not
    truncated hashes. The second component binds the complete effect arguments. -/
abbrev RequestIdentity := Nat × Nat
abbrev TaggedIdentity := Sum RequestIdentity RequestIdentity

def forwardIdentity (identity : RequestIdentity) : TaggedIdentity := .inl identity
def compensationIdentity (identity : RequestIdentity) : TaggedIdentity := .inr identity

theorem identity_disjoint (forward compensation : RequestIdentity) :
    forwardIdentity forward ≠ compensationIdentity compensation := by
  intro h
  cases h

/-- Status: 0 completed, 1 compensating, 2 leased, 3 compensated,
    4 delivery uncertain. Kind 0 means declared one-shot compensation;
    every other kind (including periodic/undeclared) is rejected. -/
structure Snapshot where
  key : Nat
  payload : Nat
  generation : Nat
  token : Nat
  expires : Nat
  status : Nat
  kind : Nat
  deriving DecidableEq, Repr

structure Claim where
  key : Nat
  payload : Nat
  generation : Nat
  token : Nat
  now : Nat
  deadline : Nat
  deriving DecidableEq, Repr

structure Command where
  identity : TaggedIdentity
  generation : Nat
  deriving DecidableEq, Repr

inductive Operation where
  | begin | lease | acknowledge | uncertain
  deriving DecidableEq, Repr

inductive Outcome where
  | denied
  | rejected (reason : Nat) (unchanged : Snapshot)
  | prepared (successor : Snapshot) (command : Option Command)
  deriving DecidableEq, Repr

def identityMismatch := 0
def staleGeneration := 1
def notOneShot := 2
def wrongState := 3
def staleLease := 4
def expiredLease := 5

/-- A lease is a fence, never an authorization credential. -/
def settle (status : Nat) (s : Snapshot) (r : Claim) : Outcome :=
  if s.status = 2 then
    if r.token = s.token then
      if r.now + 1 ≤ s.expires then
        .prepared { s with status := status } none
      else .rejected expiredLease s
    else .rejected staleLease s
  else .rejected wrongState s

/-- Pure preparation only. The command is emitted exactly at begin, and must
    be published atomically with its successor by a separate adapter. -/
def coreTransition (op : Operation) (s : Snapshot) (r : Claim) : Outcome :=
  if r.key = s.key then
    if r.payload = s.payload then
      if r.generation = s.generation then
        match op with
        | .begin =>
          if s.kind = 0 then
            if s.status = 0 then
              .prepared { s with status := 1 }
                (some ⟨compensationIdentity (s.key, s.payload), s.generation⟩)
            else .rejected wrongState s
          else .rejected notOneShot s
        | .lease =>
          if s.status = 1 then
            if r.token = s.token then
              if r.now + 1 ≤ r.deadline then
                .prepared { s with token := s.token + 1, expires := r.deadline, status := 2 } none
              else .rejected expiredLease s
            else .rejected staleLease s
          else .rejected wrongState s
        | .acknowledge => settle 3 s r
        | .uncertain => settle 4 s r
      else .rejected staleGeneration s
    else .rejected identityMismatch s
  else .rejected identityMismatch s

def transition (op : Operation) (facts : Checked DomainAuthority.Facts)
    (s : Snapshot) (r : Claim) : Outcome :=
  if DomainAuthority.permitted facts then coreTransition op s r else .denied

/-- Denial has no protected state, history, or command payload. -/
theorem current_authority_denial (op : Operation) (facts : Checked DomainAuthority.Facts)
    (s : Snapshot) (r : Claim) (h : DomainAuthority.permitted facts = false) :
    transition op facts s r = .denied := by
  simp [transition, h]

theorem current_session_revalidation (op : Operation)
    (rest : Checked (.product DomainAuthority.Row
      (.product (.list .boolean) (.list DomainAuthority.Row)))) (s : Snapshot) (r : Claim) :
    transition op (.pair (Library.boolean false) rest) s r = .denied := rfl

theorem stale_generation_rejected (op : Operation) (s : Snapshot) (r : Claim)
    (hk : r.key = s.key) (hp : r.payload = s.payload)
    (stale : r.generation ≠ s.generation) :
    coreTransition op s r = .rejected staleGeneration s := by
  simp [coreTransition, hk, hp, stale]

theorem mismatched_identity_rejected (op : Operation) (s : Snapshot) (r : Claim)
    (different : r.key ≠ s.key ∨ r.payload ≠ s.payload) :
    coreTransition op s r = .rejected identityMismatch s := by
  rcases different with h | h
  · simp [coreTransition, h]
  · by_cases hk : r.key = s.key <;> simp [coreTransition, hk, h]

theorem begin_prepares (s : Snapshot) (r : Claim)
    (hk : r.key = s.key) (hp : r.payload = s.payload)
    (hg : r.generation = s.generation) (eligible : s.kind = 0) (completed : s.status = 0) :
    coreTransition .begin s r = .prepared { s with status := 1 }
      (some ⟨compensationIdentity (s.key, s.payload), s.generation⟩) := by
  simp [coreTransition, hk, hp, hg, eligible, completed]

theorem second_begin_rejected (s : Snapshot) (r : Claim)
    (hk : r.key = s.key) (hp : r.payload = s.payload)
    (hg : r.generation = s.generation) (eligible : s.kind = 0) :
    coreTransition .begin { s with status := 1 } r =
      .rejected wrongState { s with status := 1 } := by
  simp [coreTransition, hk, hp, hg, eligible]

/-- All noncompleted states, including unknown delivery, refuse another command. -/
theorem begin_only_completed (s : Snapshot) (r : Claim) (next : Snapshot)
    (command : Option Command) (h : coreTransition .begin s r = .prepared next command) :
    s.status = 0 ∧ s.kind = 0 ∧ next = { s with status := 1 } ∧
      command = some ⟨compensationIdentity (s.key, s.payload), s.generation⟩ := by
  by_cases hk : r.key = s.key <;>
    by_cases hp : r.payload = s.payload <;>
    by_cases hg : r.generation = s.generation <;>
    by_cases eligible : s.kind = 0 <;>
    by_cases completed : s.status = 0 <;>
    simp_all [coreTransition]

theorem lease_prepares (s : Snapshot) (r : Claim)
    (hk : r.key = s.key) (hp : r.payload = s.payload)
    (hg : r.generation = s.generation) (waiting : s.status = 1)
    (ht : r.token = s.token) (live : r.now + 1 ≤ r.deadline) :
    coreTransition .lease s r =
      .prepared { s with token := s.token + 1, expires := r.deadline, status := 2 } none := by
  simp [coreTransition, hk, hp, hg, waiting, ht, live]

theorem acknowledgement_prepares (s : Snapshot) (r : Claim)
    (hk : r.key = s.key) (hp : r.payload = s.payload)
    (hg : r.generation = s.generation) (leased : s.status = 2)
    (ht : r.token = s.token) (live : r.now + 1 ≤ s.expires) :
    coreTransition .acknowledge s r = .prepared { s with status := 3 } none := by
  simp [coreTransition, settle, hk, hp, hg, leased, ht, live]

theorem stale_token_rejected (s : Snapshot) (r : Claim)
    (hk : r.key = s.key) (hp : r.payload = s.payload)
    (hg : r.generation = s.generation) (leased : s.status = 2)
    (stale : r.token ≠ s.token) :
    coreTransition .acknowledge s r = .rejected staleLease s := by
  simp [coreTransition, settle, hk, hp, hg, leased, stale]

theorem expired_acknowledgement_rejected (s : Snapshot) (r : Claim)
    (hk : r.key = s.key) (hp : r.payload = s.payload)
    (hg : r.generation = s.generation) (leased : s.status = 2)
    (ht : r.token = s.token) (expired : ¬ r.now + 1 ≤ s.expires) :
    coreTransition .acknowledge s r = .rejected expiredLease s := by
  simp [coreTransition, settle, hk, hp, hg, leased, ht, expired]

theorem repeated_acknowledgement_rejected (s : Snapshot) (r : Claim)
    (hk : r.key = s.key) (hp : r.payload = s.payload)
    (hg : r.generation = s.generation) :
    coreTransition .acknowledge { s with status := 3 } r =
      .rejected wrongState { s with status := 3 } := by
  simp [coreTransition, settle, hk, hp, hg]

theorem uncertain_acknowledgement_rejected (s : Snapshot) (r : Claim)
    (hk : r.key = s.key) (hp : r.payload = s.payload)
    (hg : r.generation = s.generation) :
    coreTransition .acknowledge { s with status := 4 } r =
      .rejected wrongState { s with status := 4 } := by
  simp [coreTransition, settle, hk, hp, hg]

theorem acknowledgement_requires_current_lease (s : Snapshot) (r : Claim)
    (next : Snapshot) (command : Option Command)
    (h : coreTransition .acknowledge s r = .prepared next command) :
    r.key = s.key ∧ r.payload = s.payload ∧ r.generation = s.generation ∧
      s.status = 2 ∧ r.token = s.token ∧ r.now + 1 ≤ s.expires ∧
      next = { s with status := 3 } ∧ command = none := by
  by_cases hk : r.key = s.key <;>
    by_cases hp : r.payload = s.payload <;>
    by_cases hg : r.generation = s.generation <;>
    by_cases leased : s.status = 2 <;>
    by_cases ht : r.token = s.token <;>
    by_cases live : r.now + 1 ≤ s.expires <;>
    simp_all [coreTransition, settle]

theorem acknowledgement_requires_current_authority (facts : Checked DomainAuthority.Facts)
    (s : Snapshot) (r : Claim) (next : Snapshot) (command : Option Command)
    (h : transition .acknowledge facts s r = .prepared next command) :
    DomainAuthority.permitted facts = true ∧ r.generation = s.generation ∧
      s.status = 2 ∧ r.token = s.token ∧ r.now + 1 ≤ s.expires ∧ next.status = 3 := by
  unfold transition at h
  split at h
  · have law := acknowledgement_requires_current_lease s r next command h
    refine ⟨by assumption, law.2.2.1, law.2.2.2.1, law.2.2.2.2.1,
      law.2.2.2.2.2.1, ?_⟩
    rw [law.2.2.2.2.2.2.1]
  · contradiction

theorem uncertain_is_not_acknowledged (s : Snapshot) (r : Claim)
    (next : Snapshot) (command : Option Command)
    (h : coreTransition .uncertain s r = .prepared next command) :
    next.status = 4 ∧ next.status ≠ 3 ∧ command = none := by
  by_cases hk : r.key = s.key <;>
    by_cases hp : r.payload = s.payload <;>
    by_cases hg : r.generation = s.generation <;>
    by_cases leased : s.status = 2 <;>
    by_cases ht : r.token = s.token <;>
    by_cases live : r.now + 1 ≤ s.expires <;>
    simp_all [coreTransition, settle]
  rcases h with ⟨rfl, rfl⟩
  change (4 : Nat) = 4 ∧ (4 : Nat) ≠ 3
  decide

/-- Outcome knowledge deliberately leaves both external-effect possibilities
    open after uncertainty. This is not an inference that nothing happened. -/
def compatibleExternalEffect (status : Nat) (effectOccurred : Bool) : Prop :=
  status = 4 ∨ (status = 3 ∧ effectOccurred = true)

theorem uncertainty_allows_effect_and_no_effect :
    compatibleExternalEffect 4 true ∧ compatibleExternalEffect 4 false :=
  ⟨Or.inl rfl, Or.inl rfl⟩

/-- These propositions are adapter obligations, not supplied capabilities.
    CompleteIdentity includes immutable producer/target/action/all arguments;
    CurrentFacts includes complete sources, authenticated current authority
    bound to that exact immutable producer, target and action, current generation
    and clock, and final serialized lease revalidation. A mutually matching old
    snapshot and old claim are not evidence of the external current generation.
    AtomicPublication covers successor plus separately stored outbox command.
    FaithfulDeliveryObservation means acknowledge is used only for a confirmed
    successful compensation effect, never just a send attempt or timeout.
    Uncertain delivery has no automatic retry or reconciliation operation here. -/
structure AdapterPremises (AtomicPublication CompleteIdentity CurrentFacts
    FaithfulDeliveryObservation : Prop) : Prop where
  atomicPublication : AtomicPublication
  completeIdentity : CompleteIdentity
  currentFacts : CurrentFacts
  deliveryObservation : FaithfulDeliveryObservation

/-- Needed only for an external deduplication claim. No theorem here assumes
    external idempotency, exactly-once delivery, eventual completion, inverse
    business effects, distributed rollback, or erasure of acknowledged history. -/
structure ExternalIdempotencyPremise (DestinationDeduplicatesFullTaggedIdentity : Prop) : Prop where
  destinationDeduplication : DestinationDeduplicatesFullTaggedIdentity

end Ral.DomainSaga
