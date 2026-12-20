import Ral.BinaryNatural
import Ral.DomainAuthority
import Coordination

namespace Ral.DomainCoordination

/-!
Pure decisions for runtime/src/coordination.rs, not an etcd client or a SQLite
transaction implementation. Observation tags describe parsed responses, not
permissions. Their authenticity, completeness, key binding and linearizability
are conditional adapter obligations. In particular a positive keepalive TTL is
an observation, not proof of ownership at a later resource commit.

The numeric vector has the schema below; signed quantities have separate sign
and magnitude fields. Lease IDs use an injective signed representation (zero is
zero); they are compared, never ordered. Texts are COMPLETE byte sequences, not
hashes, intern-table indices, prefixes, or truncated digests. The adapter must
supply UTF-8 bytes and preserve parser errors as unavailable observations.
No decoding error may be represented as a successful observation.

Numeric fields (exactly 40):
 0 lease ID, 1 lease revision magnitude, 2 lease revision negative,
 3 stored create revision, 4 stored lease ID, 5 owner range observation
 (0 unavailable/malformed, 1 absent, 2 parsed present, 3 cluster changed),
 6 requested TTL magnitude, 7 TTL negative, 8 response observation (0 unavailable
 or a required header/body field failed parsing, 1 completely parsed;
 watch uses 2 for header/last-revision parse failure, which is UNKNOWN not GAP),
 9 response revision magnitude, 10 response revision negative,
 11 txn succeeded (0 false/omitted, 1 true, 2 malformed), 12 granted ID,
 13 keepalive ID, 14 keepalive TTL magnitude, 15 keepalive TTL negative,
 16 second owner observation, 17 second stored create revision,
 18 second stored lease ID, 19 old CAS revision magnitude, 20 old negative,
 21 requested group size, 22 configured group size, 23 next semaphore slot,
 24 barrier count magnitude, 25 count negative, 26 watch start magnitude,
 27 watch start negative, 28 canceled (0 absent/false, 1 true),
 29 positive compaction revision (0 absent/malformed/nonpositive),
 30 watch events (0 no array, 1 empty/malformed last KV, 2 parsed nonempty),
 31 last event mod revision magnitude, 32 last revision negative,
 33 watch frame number (0 first, 1 second), 34 resource max revision,
 35 resource present (0 absent, 1 present, 2 SQLite read failed), 36 revoke observation
 (0 unavailable, 1 parsed), 37 resource commit observation
 (0 unknown, 1 rolled back, 2 committed atomically), 38 state KV observation
 (0 unavailable/malformed, 1 absent, 2 decoded revision and UTF-8 value),
 39 state mod revision magnitude (state sign uses field 10).
Text fields (exactly 14):
 0 expected cluster, 1 lease cluster, 2 response cluster, 3 configured prefix,
 4 complete lease key, 5 exact leader key, 6 resource cluster, 7 expected epoch,
 8 resource epoch, 9 state value / proposed resource value, 10 barrier group,
 11 barrier participant, 12 current resource value, 13 complete watch event payload.
The adapter binds every response to the prepared endpoint/key and carries the
request across stages. A stage is NOT an independently authenticated API.
-/

structure Observation where
  numbers : List Nat
  texts : List (List Nat)
  deriving DecidableEq, Repr

def listAt (xs : List α) (fallback : α) : Nat → α
  | 0 => xs.headD fallback
  | n + 1 => listAt xs.tail fallback n

@[simp] theorem listAt_nil (d : α) (n : Nat) : listAt [] d n = d := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

def number (s : Observation) (n : Nat) : Nat := listAt s.numbers 0 n
def text (s : Observation) (n : Nat) : List Nat := listAt s.texts [] n

def bytePart (n : Nat) : Bool :=
  decide (48 ≤ n ∧ n ≤ 57) || decide (65 ≤ n ∧ n ≤ 90) ||
    decide (97 ≤ n ∧ n ≤ 122) || (n == 95)

def isPrefix : List Nat → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => (x == y) && isPrefix xs ys

inductive Scalar where
  | literal (n : Nat)
  | field (index : Nat)
  | bytes (index : Nat)
  | numberCount
  | textCount
  | successor (value : Scalar)
  deriving Repr

def scalar (s : Observation) : Scalar → Nat
  | .literal n => n
  | .field i => number s i
  | .bytes i => (text s i).length
  | .numberCount => s.numbers.length
  | .textCount => s.texts.length
  | .successor value => scalar s value + 1

inductive Test where
  | equal (a b : Scalar)
  | le (a b : Scalar)
  | sameText (a b : Nat)
  | prefixText (a b : Nat)
  | part (index : Nat)
  | both (a b : Test)
  | either (a b : Test)
  | not (a : Test)
  deriving Repr

def test (s : Observation) : Test → Bool
  | .equal a b => scalar s a == scalar s b
  | .le a b => decide (scalar s a ≤ scalar s b)
  | .sameText a b => text s a == text s b
  | .prefixText a b => isPrefix (text s a) (text s b)
  | .part i => (text s i).all bytePart
  | .both a b => test s a && test s b
  | .either a b => test s a || test s b
  | .not a => !(test s a)

/-- All leaves are explicit outcomes or PREPARED requests. None performs I/O. -/
inductive ResultKind where
  | denied | invalid | unknown | lost | clusterChanged | gap | conflict
  | grant | acquireTxn | acquired | ownerRead | ownerObserved
  | keepalive | renewed | releaseTxn | revoke | released
  | stateRange | stateAbsent | stateValue | stateVersionCAS | stateModCAS | stateWritten
  | semaphoreSlot | semaphoreFull | barrierAcquire | barrierRange | barrierObserved
  | watchCreate | watchNextFrame | watchEvents
  | resourcePrepared | resourceCommitted | resourceRolledBack
  deriving DecidableEq, Repr

def kindCode : ResultKind → Nat
  | .denied => 0 | .invalid => 1 | .unknown => 2 | .lost => 3
  | .clusterChanged => 4 | .gap => 5 | .conflict => 6
  | .grant => 7 | .acquireTxn => 8 | .acquired => 9 | .ownerRead => 10
  | .ownerObserved => 11 | .keepalive => 12 | .renewed => 13
  | .releaseTxn => 14 | .revoke => 15 | .released => 16
  | .stateRange => 17 | .stateAbsent => 18 | .stateValue => 19
  | .stateVersionCAS => 20 | .stateModCAS => 21 | .stateWritten => 22
  | .semaphoreSlot => 23 | .semaphoreFull => 24 | .barrierAcquire => 25
  | .barrierRange => 26 | .barrierObserved => 27 | .watchCreate => 28
  | .watchNextFrame => 29 | .watchEvents => 30 | .resourcePrepared => 31
  | .resourceCommitted => 32 | .resourceRolledBack => 33

structure Outcome where
  kind : ResultKind
  numbers : List Nat := []
  texts : List (List Nat) := []
  deriving DecidableEq, Repr

inductive Program where
  | result (kind : ResultKind) (numbers : List Scalar := []) (texts : List Nat := [])
  | branch (guard : Test) (yes no : Program)
  deriving Repr

def interpret (s : Observation) : Program → Outcome
  | .result kind numbers texts => ⟨kind, numbers.map (scalar s), texts.map (text s)⟩
  | .branch guard yes no => if test s guard then interpret s yes else interpret s no

private def f := Scalar.field
private def c := Scalar.literal
private def eq (a : Nat) (b : Nat) : Test := .equal (f a) (c b)
private def same (a b : Nat) : Test := .equal (f a) (f b)
private def nonzero (i : Nat) : Test := .not (eq i 0)
private def positive (value sign : Nat) : Test := .both (eq sign 0) (.le (c 1) (f value))
private def between (value low high : Nat) : Test :=
  .both (.le (c low) (f value)) (.le (f value) (c high))
private def check (p : Test) (yes : Program) (failure : ResultKind) : Program :=
  .branch p yes (.result failure)
private def validPart (i : Nat) : Test :=
  .both (.le (c 1) (.bytes i)) (.both (.le (.bytes i) (c 64)) (.part i))

def shape : Test := .both (.equal .numberCount (c 40)) (.equal .textCount (c 14))
def ttlValid : Test := .both (eq 7 0) (between 6 5 3600)
def sizeValid : Test := .both (same 21 22) (between 21 1 256)
def leaseValid : Test := .both (.sameText 0 1)
  (.both (.prefixText 3 4) (.both (nonzero 0) (positive 1 2)))
def ownerMatches (second : Bool := false) : Test :=
  if second then .both (same 1 17) (same 0 18)
  else .both (same 1 3) (same 0 4)

def ownerAfter (next : Program) (second : Bool := false) : Program :=
  check leaseValid
    (.branch (eq (if second then 16 else 5) 0) (.result .unknown)
      (.branch (eq (if second then 16 else 5) 3) (.result .clusterChanged)
        (check (eq (if second then 16 else 5) 2)
          (check (ownerMatches second) next .lost) .lost))) .lost

def headerAfter (next : Program) : Program :=
  check (eq 8 1) (check (.sameText 0 2) next .clusterChanged) .unknown

def txnAfter (yes no : Program) : Program :=
  headerAfter (.branch (eq 11 1) yes (.branch (eq 11 0) no (.result .unknown)))

/-- Resource-side predicate, deliberately independent of lease clocks. -/
def fenceTest : Test :=
  .both (.sameText 0 6) (.both (.sameText 7 8) (.le (f 34) (f 1)))

def fenceDecision : Program :=
  check fenceTest (.result .resourcePrepared [f 1] [0, 7, 9]) .lost

def resourceAfter (next : Program) : Program :=
  check (.sameText 4 5)
    (ownerAfter (.branch (eq 35 0) next
      (.branch (eq 35 1) (check fenceTest next .lost) (.result .unknown)))) .lost

def leaseNumbers : List Scalar := [f 0, f 1, f 2]
def leaseTexts : List Nat := [1, 4]

/-- Stage names mirror the actual ordering. A response stage consumes authentic
complete observations bound to the corresponding proposal, never a grant bit. -/
inductive Operation where
  | acquire | grantResponse | acquireResponse | owner | ownerResponse
  | renew | renewResponse | release | releaseResponse | revokeResponse
  | stateRead | stateReadResponse | stateCAS | stateCASResponse
  | semaphore | semaphoreResponse | barrier | barrierAcquireResponse | barrierResponse
  | watch | watchResponse | resource | resourceResponse
  deriving DecidableEq, Repr

/-- Must select CURRENT authority facts for this source-declared action. -/
def action : Operation → String
  | .stateRead | .stateReadResponse | .watch | .watchResponse => "read"
  | _ => "write"

def body : Operation → Program
  | .acquire => check ttlValid (.result .grant [f 6] [5]) .invalid
  | .grantResponse => headerAfter
      (check (nonzero 12) (.result .acquireTxn [f 12, c 0] [4]) .unknown)
  | .acquireResponse => txnAfter
      (.result .acquired [f 12, f 9, f 10] [0, 4])
      (.result .conflict [f 12])
  | .owner => check leaseValid (.result .ownerRead [] [4]) .lost
  | .ownerResponse => ownerAfter (.result .ownerObserved leaseNumbers leaseTexts)
  | .renew => check (.le (.bytes 4) (c 768))
      (ownerAfter (.result .keepalive [f 0])) .lost
  | .renewResponse => ownerAfter (headerAfter
      (check (same 0 13)
        (check (positive 14 15)
          (ownerAfter (.result .renewed [f 14]) true) .lost) .lost))
  | .release => check (.le (.bytes 4) (c 768))
      (ownerAfter (.result .releaseTxn [f 1] [4])) .lost
  | .releaseResponse => txnAfter (.result .revoke [f 0]) (.result .lost)
  | .revokeResponse => check (eq 36 1) (headerAfter (.result .released)) .unknown
  | .stateRead => .result .stateRange [] [3]
  | .stateReadResponse => headerAfter
      (.branch (eq 38 1) (.result .stateAbsent)
        (check (eq 38 2) (.result .stateValue [f 39, f 10] [9]) .unknown))
  | .stateCAS => check (.both (eq 20 0) (.le (.bytes 9) (c 4096)))
      (.branch (eq 19 0) (.result .stateVersionCAS [c 0] [3, 9])
        (.result .stateModCAS [f 19] [3, 9])) .invalid
  | .stateCASResponse => txnAfter (.result .stateWritten [f 9, f 10]) (.result .conflict)
  | .semaphore => check sizeValid
      (check ttlValid
        (.branch (.le (f 21) (f 23)) (.result .semaphoreFull)
          (.result .semaphoreSlot [f 23, f 6] [3])) .invalid) .invalid
  | .semaphoreResponse => txnAfter
      (.result .acquired [f 12, f 9, f 10] [0, 4])
      (.result .conflict [.successor (f 23), f 12])
  | .barrier => check (.both sizeValid (.both (validPart 10) (validPart 11)))
      (check ttlValid (.result .barrierAcquire [f 6] [3, 10, 11]) .invalid) .invalid
  | .barrierAcquireResponse => txnAfter
      (.result .barrierRange [f 12, f 9, f 10] [0, 4, 3, 10]) (.result .lost)
  | .barrierResponse => headerAfter
      (.branch (.both (eq 25 0) (same 24 21))
        (.result .barrierObserved [c 1, f 0, f 1, f 2] leaseTexts)
        (.result .barrierObserved [c 0, f 0, f 1, f 2] leaseTexts))
  | .watch => check (positive 26 27) (.result .watchCreate [f 26] [3]) .invalid
  | .watchResponse => check (.both (eq 28 0) (eq 29 0))
      (.branch (eq 8 2) (.result .unknown)
        (check (eq 8 1) (check (.sameText 0 2)
          (.branch (eq 30 2)
            (check (.both (eq 32 0) (.le (f 26) (f 31)))
              (.result .watchEvents [f 31] [13]) .gap)
            (.branch (.both (eq 30 0) (eq 33 0))
              (.result .watchNextFrame) (.result .gap))) .clusterChanged) .gap)) .gap
  | .resource => resourceAfter (.result .resourcePrepared [f 1] [0, 7, 9])
  | .resourceResponse => resourceAfter
      (.branch (eq 37 2) (.result .resourceCommitted [f 1] [0, 7, 9])
        (.branch (eq 37 1) (.result .resourceRolledBack) (.result .unknown)))

def program (op : Operation) : Program := check shape (body op) .invalid
def transition (op : Operation) (s : Observation) : Outcome := interpret s (program op)

theorem fenceTest_iff (s : Observation) :
    test s fenceTest = true ↔
      text s 0 = text s 6 ∧ text s 7 = text s 8 ∧ number s 34 ≤ number s 1 := by
  simp [fenceTest, test, scalar, f, Bool.and_eq_true, beq_iff_eq]
  intro _ _
  exact ⟨of_decide_eq_true, decide_eq_true⟩

/-- Exact bridge, with an injective FULL identity encoding. In particular a
    hash collision or a lossy prefix encoder cannot satisfy this premise. -/
theorem baseline_guard_bridge (s : Observation) (r : Coordination.Resource)
    (cluster epoch : String) (revision : Nat)
    (encodeIdentity : String → List Nat)
    (injective : ∀ {a b}, encodeIdentity a = encodeIdentity b → a = b)
    (hc : text s 0 = encodeIdentity cluster) (hrc : text s 6 = encodeIdentity r.cluster)
    (he : text s 7 = encodeIdentity epoch) (hre : text s 8 = encodeIdentity r.epoch)
    (hm : number s 34 = r.maxRevision) (hv : number s 1 = revision) :
    test s fenceTest = true ↔
      cluster = r.cluster ∧ epoch = r.epoch ∧ r.maxRevision ≤ revision := by
  rw [fenceTest_iff, hc, hrc, he, hre, hm, hv]
  exact and_congr (⟨injective, congrArg encodeIdentity⟩)
    (and_congr (⟨injective, congrArg encodeIdentity⟩) Iff.rfl)

theorem leaseValid_iff (s : Observation) :
    test s leaseValid = true ↔
      text s 0 = text s 1 ∧ isPrefix (text s 3) (text s 4) = true ∧
      number s 0 ≠ 0 ∧ number s 2 = 0 ∧ 1 ≤ number s 1 := by
  simp [leaseValid, test, nonzero, positive, eq, scalar, f, c,
    Bool.and_eq_true, beq_iff_eq]
  intro _ _ _ _
  exact ⟨of_decide_eq_true, decide_eq_true⟩

theorem ownerMatches_iff (s : Observation) (second : Bool) :
    test s (ownerMatches second) = true ↔
      number s 1 = number s (if second then 17 else 3) ∧
      number s 0 = number s (if second then 18 else 4) := by
  cases second <;> simp [ownerMatches, test, same, scalar, f, Bool.and_eq_true, beq_iff_eq]

theorem missing_header_is_unknown (s : Observation) (next : Program)
    (missing : number s 8 ≠ 1) :
    interpret s (headerAfter next) = ⟨.unknown, [], []⟩ := by
  simp [headerAfter, check, interpret, test, eq, scalar, f, c, missing]

theorem missing_owner_is_unknown (s : Observation) (next : Program)
    (valid : test s leaseValid = true) (missing : number s 5 = 0) :
    interpret s (ownerAfter next) = ⟨.unknown, [], []⟩ := by
  simp only [ownerAfter, check, interpret, valid]
  simp [test, eq, scalar, f, c, missing]

theorem missing_second_owner_is_unknown (s : Observation) (next : Program)
    (valid : test s leaseValid = true) (missing : number s 16 = 0) :
    interpret s (ownerAfter next true) = ⟨.unknown, [], []⟩ := by
  simp only [ownerAfter, check, interpret, valid]
  simp [test, eq, scalar, f, c, missing]

/-- Only omitted/false txn status is conflict; malformed status is UNKNOWN. -/
theorem malformed_transaction_is_unknown (s : Observation) (yes no : Program)
    (header : number s 8 = 1) (cluster : text s 0 = text s 2)
    (notTrue : number s 11 ≠ 1) (notFalse : number s 11 ≠ 0) :
    interpret s (txnAfter yes no) = ⟨.unknown, [], []⟩ := by
  simp [txnAfter, headerAfter, check, interpret, test, eq, scalar, f, c,
    header, cluster, notTrue, notFalse]

/-- Failed revoke never reports release success, although the earlier successful
    CREATE-compare deletion may already have removed the lock. -/
theorem failed_revoke_is_unknown (s : Observation) (failed : number s 36 ≠ 1) :
    interpret s (body .revokeResponse) = ⟨.unknown, [], []⟩ := by
  simp [body, check, interpret, test, eq, scalar, f, c, failed]

theorem renew_positive_ttl (s : Observation) :
    test s (positive 14 15) = true ↔ number s 15 = 0 ∧ 1 ≤ number s 14 := by
  simp [positive, test, eq, scalar, f, c, Bool.and_eq_true, beq_iff_eq]
  intro _
  exact ⟨of_decide_eq_true, decide_eq_true⟩

/-- Renewal is computed from BOTH owner observations and a matching positive
    keepalive response. These are observations, not caller-selected allow bits. -/
theorem renewal_observations_admit (s : Observation)
    (valid : test s leaseValid = true)
    (before : number s 5 = 2) (after : number s 16 = 2)
    (firstOwner : test s (ownerMatches false) = true)
    (lastOwner : test s (ownerMatches true) = true)
    (response : number s 8 = 1) (cluster : text s 0 = text s 2)
    (id : number s 0 = number s 13) (sign : number s 15 = 0)
    (ttl : 1 ≤ number s 14) :
    interpret s (body .renewResponse) = ⟨.renewed, [number s 14], []⟩ := by
  simp only [body, ownerAfter, headerAfter, check, interpret, valid, firstOwner, lastOwner]
  simp [test, eq, same, positive, scalar, f, c, before, after,
    response, cluster, id, sign, ttl]

/-- Version-zero CAS and revision CAS are different prepared operations. -/
theorem cas_absence_request (s : Observation) (zero : number s 19 = 0)
    (nonnegative : number s 20 = 0) (bounded : (text s 9).length ≤ 4096) :
    interpret s (body .stateCAS) =
      ⟨.stateVersionCAS, [0], [text s 3, text s 9]⟩ := by
  simp [body, check, interpret, test, eq, scalar, f, c, zero, nonnegative, bounded]

theorem cas_negative_rejected (s : Observation) (negative : number s 20 ≠ 0) :
    interpret s (body .stateCAS) = ⟨.invalid, [], []⟩ := by
  simp [body, check, interpret, test, eq, scalar, f, c, negative]

theorem cas_oversize_rejected (s : Observation) (oversize : 4096 < (text s 9).length) :
    interpret s (body .stateCAS) = ⟨.invalid, [], []⟩ := by
  have tooLarge := Nat.not_le.mpr oversize
  simp [body, check, interpret, test, eq, scalar, f, c, tooLarge]

/-- The response model says ready only for EXACT size; it does not persist a
    barrier release or infer that the participants remain alive afterward. -/
theorem barrier_ready_exact_count (s : Observation)
    (response : number s 8 = 1) (cluster : text s 0 = text s 2)
    (sign : number s 25 = 0) (count : number s 24 = number s 21) :
    interpret s (body .barrierResponse) =
      ⟨.barrierObserved, [1,number s 0,number s 1,number s 2], [text s 1,text s 4]⟩ := by
  simp [body, headerAfter, check, interpret, test, eq, same, scalar, f, c,
    leaseTexts, response, cluster, sign, count]

theorem watch_cancel_is_gap (s : Observation) (canceled : number s 28 ≠ 0) :
    interpret s (body .watchResponse) = ⟨.gap, [], []⟩ := by
  simp [body, check, interpret, test, eq, scalar, f, c, canceled]

theorem watch_compaction_is_gap (s : Observation) (compacted : number s 29 ≠ 0) :
    interpret s (body .watchResponse) = ⟨.gap, [], []⟩ := by
  simp [body, check, interpret, test, eq, scalar, f, c, compacted]

theorem fenceDecision_accepted (s : Observation) (eligible : test s fenceTest = true) :
    interpret s fenceDecision =
      ⟨.resourcePrepared, [number s 1], [text s 0, text s 7, text s 9]⟩ := by
  simp [fenceDecision, check, interpret, eligible, scalar, f]

theorem fenceDecision_rejected (s : Observation) (ineligible : test s fenceTest = false) :
    interpret s fenceDecision = ⟨.lost, [], []⟩ := by
  simp [fenceDecision, check, interpret, ineligible]

/- Prepared request contract:
 grant = LeaseGrant(TTL); acquireTxn = VERSION(key)=0, PUT held with granted ID;
 releaseTxn = CREATE(key)=revision, DELETE key (never unconditional delete);
 stateVersionCAS = VERSION(prefix/state)=0; stateModCAS = MOD(prefix/state)=old;
 both CAS branches PUT the exact byte payload. A conflict cleanup may revoke its
 unused grant, but failed cleanup never creates ownership. Semaphore conflicts
 carry the binary successor slot and unused grant ID; after cleanup the caller
 returns to semaphore, which checks capacity before preparing another slot.
 Slot n is serialized as semaphore/{n:03}, with 0 ≤ n < capacity ≤ 256.
 barrierAcquire serializes barrier/group/participant; barrierRange uses
 [prefix/barrier/group/, prefix/barrier/group0), count_only=true.
 watchCreate is inclusive start_revision on prefix/state. watchNextFrame allows
 only ONE further frame; it is not an empty event result. The original event
 payload is returned intact. resourcePrepared contains cluster, epoch, revision
 and value in ONE atomic resource update; resourceCommitted is admitted only
 from the matching resource transaction's committed observation.
 No prepared request, barrier readiness observation, lease read, keepalive or
 watch cursor is itself a durable commit or a clock/expiry guarantee. -/

/-- Complete byte lists have injective canonical P0 representation. -/
def encodeText (bytes : List Nat) : Checked (.list Library.BinaryNatural.type) :=
  Library.sequence (bytes.map Library.BinaryNatural.encode)

theorem encodeText_injective {a b : List Nat} (h : encodeText a = encodeText b) : a = b := by
  have h' := congrArg (fun x => (Library.sequenceValues x).map Library.BinaryNatural.value) h
  simpa [encodeText, Library.sequenceValues_sequence, List.map_map, Function.comp_def,
    Library.BinaryNatural.value_encode] using h'

/- Exact bridge to the three original Coordination laws: same cluster and
   epoch, maxRevision ≤ revision, then ONE update of maxRevision and value.
   No work-claim token, lease clock or extra authority condition is substituted. -/
def resourceAccept := Coordination.accept

theorem accepted_newer_rejects_older (s : Coordination.Resource) (newer older : Nat)
    (first second : Int) (eligible : s.maxRevision ≤ newer) (older_lt : older < newer) :
    resourceAccept (resourceAccept s s.cluster s.epoch newer first)
      s.cluster s.epoch older second = resourceAccept s s.cluster s.epoch newer first :=
  Coordination.accepted_newer_rejects_older s newer older first second eligible older_lt

theorem wrong_cluster_keeps_resource (s : Coordination.Resource) (other : String)
    (revision : Nat) (next : Int) (wrong : other ≠ s.cluster) :
    resourceAccept s other s.epoch revision next = s :=
  Coordination.wrong_cluster_keeps_resource s other revision next wrong

theorem wrong_epoch_keeps_resource (s : Coordination.Resource) (other : String)
    (revision : Nat) (next : Int) (wrong : other ≠ s.epoch) :
    resourceAccept s s.cluster other revision next = s :=
  Coordination.wrong_epoch_keeps_resource s other revision next wrong

/-- No premise about validity at commit follows from validity at read. This is
    precisely the existing pause-after-read counterexample, kept immutable. -/
theorem split_read_commit_counterexample :
    Coordination.splitReadCommit true ⟨"cluster", "epoch", 0, 0⟩
      "cluster" "epoch" 1 7 = ⟨"cluster", "epoch", 1, 7⟩ := by decide

/-- Parent-run corpus. Expected outcomes are literals, not computed by the
    implementation under test. No tests are executed by this module. -/
structure Case where
  name : String
  operation : Operation
  input : Observation
  expected : Outcome
  deriving Repr

def baseline : Observation :=
  ⟨[11, 10, 0, 10, 11, 2, 5, 0, 1, 12, 0, 1, 11, 11, 5, 0, 2, 10, 11,
    0, 0, 1, 1, 0, 1, 0, 10, 0, 0, 0, 2, 12, 0, 0, 10, 1, 1, 2, 2, 12],
   [[99], [99], [99], [47], [47,108], [47,108], [99], [101], [101],
    [118], [103], [112], [111], [91,123,125,93]]⟩

private def replaceAt (xs : List α) (i : Nat) (v : α) : List α :=
  match xs, i with
  | [], _ => []
  | _ :: tail, 0 => v :: tail
  | head :: tail, i + 1 => head :: replaceAt tail i v
def withNumber (s : Observation) (i value : Nat) : Observation :=
  { s with numbers := replaceAt s.numbers i value }
def withText (s : Observation) (i : Nat) (value : List Nat) : Observation :=
  { s with texts := replaceAt s.texts i value }

private def numericCase (name : String) (op : Operation) (i value : Nat)
    (kind : ResultKind) : Case :=
  ⟨name, op, withNumber baseline i value, ⟨kind, [], []⟩⟩

def successCorpus : List Case :=
  [⟨"acquire-min-ttl", .acquire, baseline, ⟨.grant, [5], [[47,108]]⟩⟩,
   ⟨"grant", .grantResponse, baseline, ⟨.acquireTxn, [11,0], [[47,108]]⟩⟩,
   ⟨"acquire-response", .acquireResponse, baseline, ⟨.acquired, [11,12,0], [[99],[47,108]]⟩⟩,
   ⟨"owner-read", .owner, baseline, ⟨.ownerRead, [], [[47,108]]⟩⟩,
   ⟨"owner-response", .ownerResponse, baseline, ⟨.ownerObserved, [11,10,0], [[99],[47,108]]⟩⟩,
   ⟨"renew-request", .renew, baseline, ⟨.keepalive, [11], []⟩⟩,
   ⟨"renew-response", .renewResponse, baseline, ⟨.renewed, [5], []⟩⟩,
   ⟨"release-CREATE", .release, baseline, ⟨.releaseTxn, [10], [[47,108]]⟩⟩,
   ⟨"delete-then-revoke", .releaseResponse, baseline, ⟨.revoke, [11], []⟩⟩,
   ⟨"release-complete", .revokeResponse, baseline, ⟨.released, [], []⟩⟩,
   ⟨"state-range", .stateRead, baseline, ⟨.stateRange, [], [[47]]⟩⟩,
   ⟨"state-value", .stateReadResponse, baseline, ⟨.stateValue, [12,0], [[118]]⟩⟩,
   ⟨"state-absent", .stateReadResponse, withNumber baseline 38 1, ⟨.stateAbsent, [], []⟩⟩,
   ⟨"CAS-zero-is-absence", .stateCAS, baseline, ⟨.stateVersionCAS, [0], [[47],[118]]⟩⟩,
   ⟨"CAS-mod-revision", .stateCAS, withNumber baseline 19 12, ⟨.stateModCAS, [12], [[47],[118]]⟩⟩,
   ⟨"CAS-success", .stateCASResponse, baseline, ⟨.stateWritten, [12,0], []⟩⟩,
   ⟨"semaphore-first-slot", .semaphore, baseline, ⟨.semaphoreSlot, [0,5], [[47]]⟩⟩,
   ⟨"semaphore-acquired", .semaphoreResponse, baseline, ⟨.acquired, [11,12,0], [[99],[47,108]]⟩⟩,
   ⟨"barrier-arrive", .barrier, baseline, ⟨.barrierAcquire, [5], [[47],[103],[112]]⟩⟩,
   ⟨"barrier-range", .barrierAcquireResponse, baseline,
      ⟨.barrierRange, [11,12,0], [[99],[47,108],[47],[103]]⟩⟩,
   ⟨"barrier-ready-is-observation", .barrierResponse, baseline,
      ⟨.barrierObserved, [1,11,10,0], [[99],[47,108]]⟩⟩,
   ⟨"barrier-not-ready", .barrierResponse, withNumber baseline 24 0,
      ⟨.barrierObserved, [0,11,10,0], [[99],[47,108]]⟩⟩,
   ⟨"watch-inclusive", .watch, baseline, ⟨.watchCreate, [10], [[47]]⟩⟩,
   ⟨"watch-events", .watchResponse, baseline, ⟨.watchEvents, [12], [[91,123,125,93]]⟩⟩,
   ⟨"watch-created-frame", .watchResponse, withNumber baseline 30 0, ⟨.watchNextFrame, [], []⟩⟩,
   ⟨"resource-equal-revision", .resource, baseline, ⟨.resourcePrepared, [10], [[99],[101],[118]]⟩⟩,
   ⟨"resource-insert", .resource, withNumber baseline 35 0, ⟨.resourcePrepared, [10], [[99],[101],[118]]⟩⟩,
   ⟨"resource-commit-response", .resourceResponse, baseline, ⟨.resourceCommitted, [10], [[99],[101],[118]]⟩⟩]

def failureCorpus : List Case :=
  [numericCase "ttl-too-small" .acquire 6 4 .invalid,
   numericCase "ttl-too-large" .acquire 6 3601 .invalid,
   numericCase "ttl-negative" .acquire 7 1 .invalid,
   numericCase "grant-zero-id" .grantResponse 12 0 .unknown,
   numericCase "grant-no-header" .grantResponse 8 0 .unknown,
   numericCase "txn-malformed" .acquireResponse 11 2 .unknown,
   numericCase "owner-zero-id" .owner 0 0 .lost,
   numericCase "owner-zero-revision" .owner 1 0 .lost,
   numericCase "owner-negative-revision" .owner 2 1 .lost,
   numericCase "owner-missing" .ownerResponse 5 1 .lost,
   numericCase "owner-unavailable" .ownerResponse 5 0 .unknown,
   numericCase "owner-cluster-changed" .ownerResponse 5 3 .clusterChanged,
   numericCase "owner-create-mismatch" .ownerResponse 3 11 .lost,
   numericCase "owner-id-mismatch" .ownerResponse 4 12 .lost,
   numericCase "renew-before-read-unknown" .renewResponse 5 0 .unknown,
   numericCase "renew-missing-reply" .renewResponse 8 0 .unknown,
   numericCase "renew-id-mismatch" .renewResponse 13 12 .lost,
   numericCase "renew-zero-ttl" .renewResponse 14 0 .lost,
   numericCase "renew-negative-ttl" .renewResponse 15 1 .lost,
   numericCase "renew-second-read-unknown" .renewResponse 16 0 .unknown,
   numericCase "renew-second-read-absent" .renewResponse 16 1 .lost,
   numericCase "renew-second-create-mismatch" .renewResponse 17 11 .lost,
   numericCase "renew-second-id-mismatch" .renewResponse 18 12 .lost,
   numericCase "renew-second-cluster-changed" .renewResponse 16 3 .clusterChanged,
   numericCase "release-compare-failed" .releaseResponse 11 0 .lost,
   numericCase "revoke-failed-after-delete" .revokeResponse 36 0 .unknown,
   numericCase "state-read-malformed" .stateReadResponse 38 0 .unknown,
   numericCase "CAS-negative" .stateCAS 20 1 .invalid,
   numericCase "CAS-conflict" .stateCASResponse 11 0 .conflict,
   numericCase "CAS-unknown" .stateCASResponse 8 0 .unknown,
   numericCase "size-unconfigured" .semaphore 22 0 .invalid,
   numericCase "size-mismatch" .semaphore 21 2 .invalid,
   numericCase "semaphore-full" .semaphore 23 1 .semaphoreFull,
   numericCase "barrier-duplicate" .barrierAcquireResponse 11 0 .lost,
   numericCase "watch-zero" .watch 26 0 .invalid,
   numericCase "watch-negative" .watch 27 1 .invalid,
   numericCase "watch-canceled" .watchResponse 28 1 .gap,
   numericCase "watch-compacted" .watchResponse 29 1 .gap,
   numericCase "watch-transport-break" .watchResponse 8 0 .gap,
   numericCase "watch-empty-events" .watchResponse 30 1 .gap,
   numericCase "watch-stale-cursor" .watchResponse 31 9 .gap,
   numericCase "watch-negative-cursor" .watchResponse 32 1 .gap,
   numericCase "resource-stale-revision" .resource 34 11 .lost,
   numericCase "resource-unknown-commit" .resourceResponse 37 0 .unknown,
   numericCase "resource-rollback" .resourceResponse 37 1 .resourceRolledBack]

def boundaryCorpus : List Case :=
  [⟨"ttl-upper-bound", .acquire, withNumber baseline 6 3600, ⟨.grant,[3600],[[47,108]]⟩⟩,
   ⟨"large-CAS-revision", .stateCAS, withNumber baseline 19 9223372036854775807,
      ⟨.stateModCAS,[9223372036854775807],[[47],[118]]⟩⟩,
   ⟨"CAS-4096-bytes", .stateCAS, withText baseline 9 (List.replicate 4096 120),
      ⟨.stateVersionCAS,[0],[[47],List.replicate 4096 120]⟩⟩,
   ⟨"CAS-4097-bytes", .stateCAS, withText baseline 9 (List.replicate 4097 120), ⟨.invalid, [], []⟩⟩,
   ⟨"semaphore-256", .semaphore, withNumber (withNumber (withNumber baseline 21 256) 22 256) 23 255,
      ⟨.semaphoreSlot,[255,5],[[47]]⟩⟩,
   ⟨"semaphore-257", .semaphore, withNumber (withNumber baseline 21 257) 22 257, ⟨.invalid, [], []⟩⟩,
   ⟨"semaphore-conflict-advances", .semaphoreResponse, withNumber baseline 11 0, ⟨.conflict, [1,11], []⟩⟩,
   ⟨"barrier-empty-group", .barrier, withText baseline 10 [], ⟨.invalid, [], []⟩⟩,
   ⟨"barrier-slash", .barrier, withText baseline 11 [47], ⟨.invalid, [], []⟩⟩,
   ⟨"barrier-65-bytes", .barrier, withText baseline 10 (List.replicate 65 97), ⟨.invalid, [], []⟩⟩,
   ⟨"barrier-64-bytes", .barrier, withText baseline 10 (List.replicate 64 97),
      ⟨.barrierAcquire,[5],[[47],List.replicate 64 97,[112]]⟩⟩,
   ⟨"watch-two-empty-frames", .watchResponse, withNumber (withNumber baseline 30 0) 33 1, ⟨.gap, [], []⟩⟩,
   ⟨"watch-inclusive-equality", .watchResponse, withNumber baseline 31 10,
      ⟨.watchEvents,[10],[[91,123,125,93]]⟩⟩,
   ⟨"wrong-lease-cluster", .owner, withText baseline 1 [100], ⟨.lost, [], []⟩⟩,
   ⟨"wrong-response-cluster", .renewResponse, withText baseline 2 [100], ⟨.clusterChanged, [], []⟩⟩,
   ⟨"wrong-key-prefix", .owner, withText baseline 4 [108], ⟨.lost, [], []⟩⟩,
   ⟨"resource-nonleader-key", .resource, withText baseline 4 [47,115], ⟨.lost, [], []⟩⟩,
   ⟨"resource-wrong-cluster", .resource, withText baseline 6 [100], ⟨.lost, [], []⟩⟩,
   ⟨"resource-wrong-epoch", .resource, withText baseline 8 [102], ⟨.lost, [], []⟩⟩,
   ⟨"resource-read-unknown", .resourceResponse, withNumber baseline 35 2, ⟨.unknown, [], []⟩⟩,
   ⟨"watch-header-parse-error", .watchResponse, withNumber baseline 8 2, ⟨.unknown, [], []⟩⟩,
   ⟨"acquire-conflict-cleanup", .acquireResponse, withNumber baseline 11 0, ⟨.conflict, [11], []⟩⟩,
   ⟨"renew-overlong-key", .renew, withText baseline 4 (47 :: List.replicate 768 120), ⟨.lost, [], []⟩⟩,
   ⟨"release-overlong-key", .release, withText baseline 4 (47 :: List.replicate 768 120), ⟨.lost, [], []⟩⟩,
   ⟨"acquire-zero-revision-then-owner-rejects", .acquireResponse, withNumber baseline 9 0,
      ⟨.acquired,[11,0,0],[[99],[47,108]]⟩⟩,
   ⟨"barrier-negative-count-not-ready", .barrierResponse, withNumber baseline 25 1,
      ⟨.barrierObserved,[0,11,10,0],[[99],[47,108]]⟩⟩,
   ⟨"barrier-excess-count-not-ready", .barrierResponse, withNumber baseline 24 2,
      ⟨.barrierObserved,[0,11,10,0],[[99],[47,108]]⟩⟩,
   ⟨"semaphore-zero", .semaphore, withNumber (withNumber baseline 21 0) 22 0, ⟨.invalid, [], []⟩⟩,
   ⟨"missing-vector-fields", .renewResponse, ⟨[],[]⟩, ⟨.invalid, [], []⟩⟩]

def corpus : List Case := successCorpus ++ failureCorpus ++ boundaryCorpus

end Ral.DomainCoordination
