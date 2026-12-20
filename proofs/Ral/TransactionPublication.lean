import Ral.DomainTransaction
import Ral.AtomicPreparation

namespace Ral.TransactionPublication
open PureTerm Library TransactionData DomainTransaction
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
local notation "lookup" => TransactionData.lookup

/-- Public publication interface. Silence is a syntactic certificate about the
actual callback, not a caller-controlled authorization bit. Arbitrary checked
callbacks may not emit; the concrete transfer below discharges this obligation. -/
def code (policy : Policy) (business : Business state)
    (silent : Native.Effects.codeAllowed PureWorld.permissions
      (Native.compile (client policy business).code) = true) :
    Term [State state, Request] eventTy [] (Result state) :=
  AtomicPreparation.code (client policy business) silent

theorem executes (policy : Policy) (business : Business state)
    (silent : Native.Effects.codeAllowed PureWorld.permissions
      (Native.compile (client policy business).code) = true)
    (world : World [State state, Request] eventTy) (extraSteps extraCells : Nat) :
    evaluate ((client policy business).steps (AtomicPreparation.input world) + 19 + extraSteps)
      ((client policy business).cells (AtomicPreparation.input world) + 14 + extraCells)
      (code policy business silent) Environment.empty world =
      .success (model policy business (AtomicPreparation.input world)).parts.2
        (AtomicPreparation.commit world (model policy business (AtomicPreparation.input world)).parts.1)
        extraSteps extraCells := by
  rw [← client_spec]
  exact AtomicPreparation.executes (client policy business) silent world extraSteps extraCells

theorem before_publication_exhaustion (policy : Policy) (business : Business state)
    (silent : Native.Effects.codeAllowed PureWorld.permissions
      (Native.compile (client policy business).code) = true)
    (world : World [State state, Request] eventTy) :
    evaluate ((client policy business).steps (AtomicPreparation.input world) + 14)
      ((client policy business).cells (AtomicPreparation.input world) + 14)
      (code policy business silent) Environment.empty world = .resource .steps world 0 4 :=
  AtomicPreparation.before_put_exhaustion (client policy business) silent world

theorem after_publication_exhaustion (policy : Policy) (business : Business state)
    (silent : Native.Effects.codeAllowed PureWorld.permissions
      (Native.compile (client policy business).code) = true)
    (world : World [State state, Request] eventTy) :
    evaluate ((client policy business).steps (AtomicPreparation.input world) + 15)
      ((client policy business).cells (AtomicPreparation.input world) + 14)
      (code policy business silent) Environment.empty world =
      .resource .steps (AtomicPreparation.commit world
        ((client policy business).meaning (AtomicPreparation.input world)).parts.1) 0 2 :=
  AtomicPreparation.after_put_exhaustion (client policy business) silent world

theorem insufficient_publication_cells (policy : Policy) (business : Business state)
    (silent : Native.Effects.codeAllowed PureWorld.permissions
      (Native.compile (client policy business).code) = true)
    (world : World [State state, Request] eventTy) :
    evaluate ((client policy business).steps (AtomicPreparation.input world) + 19)
      ((client policy business).cells (AtomicPreparation.input world) + 11)
      (code policy business silent) Environment.empty world = .resource .cells world 4 1 :=
  AtomicPreparation.publication_credit_refusal (client policy business) silent world

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem transfer_silent (policy : Policy) :
    Native.Effects.codeAllowed PureWorld.permissions
      (Native.compile (client policy transferClient).code) = true := by
  cases policy <;> rfl

def transferCode (policy : Policy) : Term [State Balances, Request] eventTy [] (Result Balances) :=
  code policy transferClient (transfer_silent policy)

theorem transfer_executes (policy : Policy) (world : World [State Balances, Request] eventTy)
    (extraSteps extraCells : Nat) :
    evaluate ((client policy transferClient).steps (AtomicPreparation.input world) + 19 + extraSteps)
      ((client policy transferClient).cells (AtomicPreparation.input world) + 14 + extraCells)
      (transferCode policy) Environment.empty world =
      .success (model policy transferClient (AtomicPreparation.input world)).parts.2
        (AtomicPreparation.commit world (model policy transferClient (AtomicPreparation.input world)).parts.1)
        extraSteps extraCells :=
  executes policy transferClient (transfer_silent policy) world extraSteps extraCells

/-- All six components occupy one put cell. No primitive individually publishes
accounts, receipt, event or audit; resource failure cannot split this packet. -/
theorem published_together (world : World [State state, Request] eventTy)
    (r : Checked Request) (next : Checked state) :
    let published := (AtomicPreparation.commit world (commit (world.memory .zero) r next)).memory .zero
    businessState published = next ∧
    lookup (keyed published) (key r) = some (.pair (identity r) next) ∧
    lookup (inbox published) (event r) = some (.pair (identity r) next) ∧
    lookup (outbox published) (outboxId r) = some (.pair (identity r) next) ∧
    audits published = cons (.pair (identity r) (.pair (businessState (world.memory .zero)) next))
      (audits (world.memory .zero)) := by
  rw [AtomicPreparation.commit_state]
  exact commit_components _ _ _

/-- External evidence is deliberately a separate proposition. Local P0 put
says nothing about authentic snapshots, SQL atomicity/durability, UNIQUE/FK
validation, serialized retries, remote delivery or commit acknowledgement. -/
structure AdapterPremises (AuthenticatedCurrentCompleteSnapshots IdentityCodecFaithful
    SourceBoundsFaithful NoDuplicatePhysicalRows CompleteKeyNamespaces
    SQLiteAtomicDurable SerializedAttempts CommitAcknowledgementAuthentic : Prop) : Prop where
  snapshots : AuthenticatedCurrentCompleteSnapshots
  identity : IdentityCodecFaithful
  bounds : SourceBoundsFaithful
  rows : NoDuplicatePhysicalRows
  namespaces : CompleteKeyNamespaces
  atomicDurable : SQLiteAtomicDurable
  serialized : SerializedAttempts
  acknowledgement : CommitAcknowledgementAuthentic

/-- Public concrete builders for native corpus consumers. Numeric identity
fields stand for complete injective source encodings, not hashes. -/
def balances (fromBalance toBalance : Nat) : Checked Balances :=
  .pair (BinaryNatural.encode fromBalance) (BinaryNatural.encode toBalance)

def transferIdentity (operation fromId toId subject tenant amount : Nat)
    (payload : List Nat) (keyId : Nat := 7) (inboxId : Nat := 9) (outboxId : Nat := 9) : Checked Identity :=
  .pair (.pair (BinaryNatural.encode operation)
    (.pair (BinaryNatural.encode keyId) (.pair (BinaryNatural.encode inboxId) (BinaryNatural.encode outboxId))))
    (.pair (.pair (BinaryNatural.encode fromId) (BinaryNatural.encode toId))
      (.pair (.pair (.nat subject) (.nat tenant))
        (.pair (BinaryNatural.encode amount) (sequence (payload.map Checked.nat)))))

def currentRow (subject tenant : Nat) (present live : Bool) : Checked DomainAuthority.Row :=
  let who := Checked.pair (.nat subject) (.nat tenant)
  .pair (.pair who who) (.pair (boolean present) (boolean live))

def facts (active sourceOne sourceTwo : Bool) : Checked DomainAuthority.Facts :=
  .pair (boolean active) (.pair (currentRow 3 4 true true)
    (.pair (sequence []) (sequence [currentRow 3 4 true sourceOne, currentRow 3 4 true sourceTwo])))

def request (id : Checked Identity) (currentFacts : Checked DomainAuthority.Facts := facts true true true)
    (claimedGeneration : Nat := 5) (keyId : Nat := 7) (eventId : Nat := 9) : Checked Request :=
  .pair currentFacts (.pair (.nat claimedGeneration)
    (.pair (BinaryNatural.encode keyId) (.pair (BinaryNatural.encode eventId) id)))

def packet (account : Checked Balances) (keys events emitted : Entries (Receipt Balances) := [])
    (ordinaryKeys : Entries .unit := []) : Checked (State Balances) :=
  .pair (.pair (.nat 5) (tableEntries ordinaryKeys))
    (.pair account (.pair (tableEntries keys)
      (.pair (tableEntries events) (.pair (tableEntries emitted) (sequence [])))))

def originalIdentity := transferIdentity 11 1 2 3 4 3 [65, 66]
def changedIdentity := transferIdentity 11 1 2 3 4 3 [65, 67]
def originalRequest := request originalIdentity
def initial := packet (balances 10 20)
def historicalBalance := balances 7 23
def receipt := Checked.pair originalIdentity historicalBalance

def freshInput : Checked (Input Balances) := .pair initial originalRequest

def committed := commit initial originalRequest historicalBalance

def keyedReplayInput : Checked (Input Balances) :=
  .pair (packet (balances 0 30) [(7, receipt)]) originalRequest

def divergentInput : Checked (Input Balances) :=
  .pair (packet (balances 0 30) [(7, .pair changedIdentity historicalBalance)] [(9, receipt)]) originalRequest

def blockedInboxInput : Checked (Input Balances) :=
  .pair (packet (balances 0 30) [(7, receipt)] [(9, .pair changedIdentity historicalBalance)]) originalRequest

private theorem pair_eq {a b : Ty} (x z : Checked a) (y w : Checked b) :
    Checked.pair x y = Checked.pair z w ↔ x = z ∧ y = w := by
  constructor
  · intro h
    simpa only [Checked.parts_pair, Prod.mk.injEq] using congrArg Checked.parts h
  · rintro ⟨rfl, rfl⟩; rfl

private theorem binary_eq (x y : Checked BinaryNatural.type) :
    x = y ↔ BinaryNatural.value x = BinaryNatural.value y :=
  ⟨congrArg BinaryNatural.value, BinaryNatural.value_injective⟩

private theorem nat_eq (x y : Nat) : Checked.nat x = Checked.nat y ↔ x = y := by
  constructor
  · intro h
    simpa only [Checked.asNat_nat] using congrArg Checked.asNat h
  · intro h; cases h; rfl

private theorem sequence_eq {item : Ty} (xs ys : List (Checked item)) :
    sequence xs = sequence ys ↔ xs = ys :=
  ⟨sequence_injective, congrArg sequence⟩

private theorem lookup_entries {item : Ty} (values : Entries item) (key : Nat) :
    lookup (tableEntries values) key = lookupModel key values := by
  simp only [TransactionData.lookup, tableValues_entries]

attribute [local simp] pair_eq binary_eq nat_eq sequence_eq lookup_entries lookup_insert
attribute [local simp] Checked.parts_pair Checked.asNat_nat
attribute [local simp] BinaryNatural.value_encode BinaryNatural.value_zero BinaryNatural.value_one
attribute [local simp] DomainAuthority.truth Checked.branch_left Checked.branch_right
attribute [local simp] DomainTransaction.checked_left_eq DomainTransaction.checked_right_eq
attribute [local simp] DomainTransaction.checked_left_ne_right DomainTransaction.checked_right_ne_left
attribute [local simp] model coreModel dispatchModel namespaceModel freshModel businessModel
attribute [local simp] businessStep transfer_spec optionValue_optional table tableKey historical
attribute [local simp] authorized currentGeneration generation ordinary businessState keyed inbox outbox audits
attribute [local simp] identity key event outboxId requestIdentity provenanceIdentity recordInbox commit
attribute [local simp] transferAllowed transferNext amount moneyLimit signedLimit
attribute [local simp] DomainAuthority.permitted DomainAuthority.rowPermitted DomainAuthority.identitiesMatch
attribute [local simp] DomainAuthority.ancestryPermitted DomainAuthority.truth_boolean sequenceValues_sequence
attribute [local simp] originalIdentity changedIdentity originalRequest initial historicalBalance receipt
attribute [local simp] freshInput committed keyedReplayInput divergentInput blockedInboxInput
attribute [local simp] packet request transferIdentity facts currentRow balances lookupModel

theorem divergent_key_conflict_inbox_replay :
    model .keyedFirst transfer divergentInput = .pair divergentInput.parts.1 conflict ∧
    model .inboxFirst transfer divergentInput = .pair divergentInput.parts.1 (replay historicalBalance) := by
  constructor <;> simp

theorem divergent_key_replay_inbox_conflict :
    model .keyedFirst transfer blockedInboxInput = .pair blockedInboxInput.parts.1 (replay historicalBalance) ∧
    model .inboxFirst transfer blockedInboxInput = .pair blockedInboxInput.parts.1 conflict := by
  constructor <;> simp

theorem divergent_replay_inbox_extension :
    model .keyedFirst transfer keyedReplayInput = .pair keyedReplayInput.parts.1 (replay historicalBalance) ∧
    model .inboxFirst transfer keyedReplayInput =
      .pair (recordInbox keyedReplayInput.parts.1 originalRequest historicalBalance) (replay historicalBalance) ∧
    inbox (recordInbox keyedReplayInput.parts.1 originalRequest historicalBalance) ≠ inbox keyedReplayInput.parts.1 := by
  refine ⟨by simp, by simp, ?_⟩
  intro h
  have unequal := congrArg (fun t => lookup t 9) h
  simpa using unequal

/-- Expected values are independent concrete packets/results. A runner must
execute both PureFunction/native code and actual publication code, compare
all state components, and run the three publication-exhaustion boundaries.
This list is executable test data, not evidence that a native run occurred. -/
structure NativeCase where
  name : String
  policy : Policy
  input : Checked (Input Balances)
  expected : Checked (Output Balances)

def refusing (name : String) (policy : Policy) (x : Checked (Input Balances))
    (reason : Checked (Result Balances)) : NativeCase := ⟨name, policy, x, .pair x.parts.1 reason⟩

def nativeCases : List NativeCase :=
  [ ⟨"baseline-fresh", .keyedFirst, freshInput, .pair committed (fresh historicalBalance)⟩,
    ⟨"production-fresh", .inboxFirst, freshInput, .pair committed (fresh historicalBalance)⟩,
    ⟨"baseline-replay-unchanged", .keyedFirst, keyedReplayInput,
      .pair keyedReplayInput.parts.1 (replay historicalBalance)⟩,
    ⟨"production-replay-register-inbox", .inboxFirst, keyedReplayInput,
      .pair (recordInbox keyedReplayInput.parts.1 originalRequest historicalBalance) (replay historicalBalance)⟩,
    refusing "baseline-key-conflict-precedes-inbox" .keyedFirst divergentInput conflict,
    ⟨"production-inbox-precedes-key-conflict", .inboxFirst, divergentInput,
      .pair divergentInput.parts.1 (replay historicalBalance)⟩,
    ⟨"baseline-key-precedes-inbox-conflict", .keyedFirst, blockedInboxInput,
      .pair blockedInboxInput.parts.1 (replay historicalBalance)⟩,
    refusing "production-inbox-conflict-precedes-key" .inboxFirst blockedInboxInput conflict,
    ⟨"retry-no-second-effect", .inboxFirst, .pair committed originalRequest,
      .pair committed (replay historicalBalance)⟩,
    refusing "zero-amount" .inboxFirst
      (.pair initial (request (transferIdentity 11 1 2 3 4 0 [65, 66]))) rejected,
    refusing "unfunded" .inboxFirst
      (.pair (packet (balances 2 20)) originalRequest) rejected,
    refusing "destination-source-bound" .inboxFirst
      (.pair (packet (balances 10 1000000)) originalRequest) rejected,
    refusing "invalid-old-source-range" .inboxFirst
      (.pair (packet (balances 1000001 20)) originalRequest) rejected,
    refusing "amount-above-i64" .inboxFirst
      (.pair initial (request (transferIdentity 11 1 2 3 4 9223372036854775808 []))) rejected,
    refusing "immutable-payload-conflict" .inboxFirst
      (.pair committed (request changedIdentity)) conflict,
    refusing "ordinary-key-namespace-conflict" .inboxFirst
      (.pair (packet (balances 10 20) [] [] [] [(7, .unit)]) originalRequest) conflict,
    refusing "occupied-outbox" .inboxFirst
      (.pair (packet (balances 10 20) [] [] [(9, receipt)]) originalRequest) rejected,
    refusing "revoked-before-history" .inboxFirst
      (.pair committed (request originalIdentity (facts false true true))) denied,
    refusing "source-revoked-before-history" .inboxFirst
      (.pair committed (request originalIdentity (facts true false true))) denied,
    refusing "stale-generation-before-history" .inboxFirst
      (.pair committed (request originalIdentity (facts true true true) 4)) stale,
    refusing "aliased-participants" .inboxFirst
      (.pair initial (request (transferIdentity 11 1 1 3 4 3 []))) denied,
    refusing "different-producer" .inboxFirst
      (.pair initial (request (transferIdentity 11 1 2 8 4 3 []))) denied,
    ⟨"distinct-inbox-outbox-identifiers", .inboxFirst,
      .pair initial (request (transferIdentity 11 1 2 3 4 3 [65, 66] 7 9 12)),
      .pair (commit initial (request (transferIdentity 11 1 2 3 4 3 [65, 66] 7 9 12)) historicalBalance)
        (fresh historicalBalance)⟩,
    refusing "changed-outbox-identity" .inboxFirst
      (.pair committed (request (transferIdentity 11 1 2 3 4 3 [65, 66] 7 9 12))) conflict,
    refusing "changed-operation-identity" .inboxFirst
      (.pair committed (request (transferIdentity 12 1 2 3 4 3 [65, 66]))) conflict,
    refusing "changed-participant-identity" .inboxFirst
      (.pair committed (request (transferIdentity 11 1 8 3 4 3 [65, 66]))) conflict,
    refusing "changed-amount-identity" .inboxFirst
      (.pair committed (request (transferIdentity 11 1 2 3 4 4 [65, 66]))) conflict,
    refusing "request-inbox-metadata-mismatch" .inboxFirst
      (.pair committed (request originalIdentity (facts true true true) 5 7 10)) denied,
    ⟨"exact-declared-boundary", .inboxFirst,
      .pair (packet (balances 3 999997)) originalRequest,
      .pair (commit (packet (balances 3 999997)) originalRequest (balances 0 1000000))
        (fresh (balances 0 1000000))⟩ ]

/- Pure model certificate for the expected corpus, not a substitute for
compiled native execution or runtime/SQLite fault tests. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem nativeCases_model : ∀ c ∈ nativeCases, model c.policy transfer c.input = c.expected := by
  intro c member
  simp only [nativeCases, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    subst c <;> simp [refusing]

structure NativeReadCase where
  name : String
  input : Checked (Input Balances)
  expected : Checked (.option (Receipt Balances))

def nativeReadCases : List NativeReadCase :=
  [ ⟨"authorized-immutable-outbox", .pair committed originalRequest, .right receipt⟩,
    ⟨"revoked-outbox-reader", .pair committed (request originalIdentity (facts false true true)), .left .unit⟩,
    ⟨"revoked-outbox-source", .pair committed (request originalIdentity (facts true true false)), .left .unit⟩,
    ⟨"absent-outbox", freshInput, .left .unit⟩,
    ⟨"different-immutable-outbox-provenance",
      .pair (packet (balances 7 23) [] [] [(9,
        .pair (transferIdentity 11 1 8 3 4 3 [65, 66]) historicalBalance)]) originalRequest,
      .left .unit⟩ ]

theorem nativeReadCases_spec : ∀ c ∈ nativeReadCases, readOutbox.meaning c.input = c.expected := by
  intro c member
  simp only [nativeReadCases, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with h | h | h | h | h <;> subst c <;> rw [readOutbox_spec] <;> simp [Library.optional]

/-- A distinct currently authorized principal replays the same operation but
does not acquire the old producer's disclosure rights. -/
def otherPrincipalFacts : Checked DomainAuthority.Facts :=
  .pair (boolean true) (.pair (currentRow 8 4 true true)
    (.pair (sequence []) (sequence [currentRow 3 4 true true, currentRow 3 4 true true])))

def otherPrincipalRequest := request (withProducer originalIdentity (.pair (.nat 8) (.nat 4))) otherPrincipalFacts

theorem producer_not_replay_conflict :
    model .keyedFirst transfer (.pair committed otherPrincipalRequest) = .pair committed (replay historicalBalance) ∧
    model .inboxFirst transfer (.pair committed otherPrincipalRequest) = .pair committed (replay historicalBalance) := by
  constructor <;> simp [otherPrincipalRequest, otherPrincipalFacts, withProducer]

theorem other_principal_cannot_disclose_old_outbox :
    readOutbox.meaning (.pair committed otherPrincipalRequest) = .left .unit := by
  rw [readOutbox_spec]
  simp [otherPrincipalRequest, otherPrincipalFacts, withProducer, Library.optional]

theorem outbox_read_does_not_require_historical_arguments :
    readOutbox.meaning (.pair committed (request (transferIdentity 99 1 2 3 4 0 []))) = .right receipt := by
  rw [readOutbox_spec]
  simp [Library.optional]

end Ral.TransactionPublication
