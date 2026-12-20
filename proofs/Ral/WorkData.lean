import Ral.DomainAuthority

namespace Ral.DomainWork

/- Pure, single-candidate queue/job preparation. Inputs must be freshly authenticated
   transaction snapshots, including the complete queue scope and current target
   authority facts. Nat IDs are injective adapter representations. Clock sampling,
   monotonic elapsed-time adjustment, SQLite atomic commit/rollback, effect execution,
   inbox insertion and audit persistence remain adapter obligations. No uncertainty
   observation implies rollback or no effect; no fairness is asserted. -/

structure Snapshot where
  tenant : Nat
  subject : Nat
  name : Nat
  key : Nat
  target : Nat
  ordinal : Nat
  payload : Nat
  version : Nat
  generation : Nat
  kind : Nat
  status : Nat
  token : Nat
  expires : Nat
  attempts : Nat
  maxAttempts : Nat
  due : Nat
  checkpoint : Nat
  origin : Nat
  cycle : Nat
  period : Nat
  id : Nat
  deriving DecidableEq, Repr

structure Request where
  tenant : Nat
  subject : Nat
  history : Nat
  currentHistory : Nat
  version : Nat
  token : Nat
  now : Nat
  leaseBase : Nat
  duration : Nat
  delay : Nat
  checkpoint : Nat
  finalNow : Nat
  deriving DecidableEq, Repr

inductive Field where
  | tenant | subject | name | key | target | ordinal | payload | version | generation | kind | status | token | expires | attempts | maxAttempts | due | checkpoint | origin | cycle | period | id
  deriving DecidableEq, Repr

inductive RequestField where
  | tenant | subject | history | currentHistory | version | token | now | leaseBase | duration | delay | checkpoint | finalNow
  deriving DecidableEq, Repr

def get (s : Snapshot) : Field → Nat
  | .tenant => s.tenant
  | .subject => s.subject
  | .name => s.name
  | .key => s.key
  | .target => s.target
  | .ordinal => s.ordinal
  | .payload => s.payload
  | .version => s.version
  | .generation => s.generation
  | .kind => s.kind
  | .status => s.status
  | .token => s.token
  | .expires => s.expires
  | .attempts => s.attempts
  | .maxAttempts => s.maxAttempts
  | .due => s.due
  | .checkpoint => s.checkpoint
  | .origin => s.origin
  | .cycle => s.cycle
  | .period => s.period
  | .id => s.id

def requestGet (r : Request) : RequestField → Nat
  | .tenant => r.tenant
  | .subject => r.subject
  | .history => r.history
  | .currentHistory => r.currentHistory
  | .version => r.version
  | .token => r.token
  | .now => r.now
  | .leaseBase => r.leaseBase
  | .duration => r.duration
  | .delay => r.delay
  | .checkpoint => r.checkpoint
  | .finalNow => r.finalNow

/-- Only ready/leased rows block a later ordinal, regardless of their due time. -/
def predecessor (s earlier : Snapshot) : Bool :=
  if earlier.tenant = s.tenant then
    if earlier.subject = s.subject then
      if earlier.name = s.name then
        if earlier.key = s.key then
          if earlier.ordinal + 1 ≤ s.ordinal then
            if earlier.status = 0 then true else
              if earlier.status = 1 then true else false
          else false
        else false
      else false
    else false
  else false

def blocked (s : Snapshot) (rows : List Snapshot) : Bool := rows.any (predecessor s)

inductive Expression where
  | state (field : Field)
  | request (field : RequestField)
  | literal (n : Nat)
  | add (left right : Expression)

def expression (s : Snapshot) (r : Request) : Expression → Nat
  | .state f => get s f
  | .request f => requestGet r f
  | .literal n => n
  | .add a b => expression s r a + expression s r b

structure Changes where
  status : Expression := .state .status
  token : Expression := .state .token
  expires : Expression := .state .expires
  attempts : Expression := .state .attempts
  due : Expression := .state .due
  checkpoint : Expression := .state .checkpoint
  cycle : Expression := .state .cycle

def successor (s : Snapshot) (r : Request) (c : Changes) : Snapshot :=
  { s with
    status := expression s r c.status
    token := expression s r c.token
    expires := expression s r c.expires
    attempts := expression s r c.attempts
    due := expression s r c.due
    checkpoint := expression s r c.checkpoint
    cycle := expression s r c.cycle }

/-- The source fixes the mandatory effect argument, q/name/id or j/name/id/cycle
    inbox identity, immutable producer and required audit identity together. This
    is an intent, never evidence that an external effect or commit succeeded. -/
structure Intent where
  source : Snapshot
  deriving DecidableEq, Repr

inductive Outcome where
  | denied
  | rejected (reason : Nat) (unchanged : Snapshot)
  | prepared (next : Snapshot) (requiredEffectReceiptAudit : Option Intent)
  deriving DecidableEq, Repr

inductive Program where
  | deny
  | reject (reason : Nat)
  | prepare (changes : Changes) (effect : Bool)
  | equal (a b : Expression) (yes no : Program)
  | le (a b : Expression) (yes no : Program)
  | ordered (yes no : Program)

def interpret (s : Snapshot) (r : Request) (rows : List Snapshot) : Program → Outcome
  | .deny => .denied
  | .reject reason => .rejected reason s
  | .prepare changes effect => .prepared (successor s r changes)
      (if effect then some ⟨s⟩ else none)
  | .equal a b yes no => if expression s r a = expression s r b
      then interpret s r rows yes else interpret s r rows no
  | .le a b yes no => if expression s r a ≤ expression s r b
      then interpret s r rows yes else interpret s r rows no
  | .ordered yes no => if blocked s rows then interpret s r rows no else interpret s r rows yes

def staleClaim : Nat := 1
def staleHistory : Nat := 2
def invalidState : Nat := 3
def invalidInput : Nat := 4
def exhausted : Nat := 5
def orderBlocked : Nat := 6
def messageVersion : Nat := 7

def machineMax : Nat := 9223372036854775807

private def S := Expression.state
private def R := Expression.request
private def N := Expression.literal
private def plus := Expression.add
private def eq := Program.equal
private def le := Program.le
private def bad := Program.reject
private def ready (c : Changes) := Program.prepare c false
private def effect (c : Changes) := Program.prepare c true

/-- Status: ready=0, leased=1, acked/done=2, dead=3,
    cancel_requested=4, cancelled=5, compensating_lease=6.
    Kind: queue=0, job=1. Compensation initiation/finalization is not implemented. -/
def live (body : Program) : Program :=
  eq (S .status) (N 1)
    (eq (R .token) (S .token)
      (le (plus (R .now) (N 1)) (S .expires) body (bad staleClaim))
      (bad staleClaim)) (bad staleClaim)

/-- Production job diagnostics first reject stale token/expiry or a phase with
    no lease; only then do operation-specific cancellation/phase checks run. -/
def jobLease (body : Program) : Program :=
  eq (R .token) (S .token)
    (le (plus (R .now) (N 1)) (S .expires)
      (eq (S .status) (N 1) body
        (eq (S .status) (N 4) body
          (eq (S .status) (N 6) body (bad staleClaim))))
      (bad staleClaim)) (bad staleClaim)

def historyGuard (body : Program) : Program :=
  eq (R .history) (S .generation)
    (eq (R .currentHistory) (S .generation) body (bad staleHistory)) (bad staleHistory)

def deadline := plus (R .leaseBase) (R .duration)

def deadlineGuard (body : Program) : Program :=
  le (N 1) (R .duration)
    (le (R .duration) (N 86400000)
      (le deadline (N machineMax) body (bad invalidInput)) (bad invalidInput)) (bad invalidInput)

def finalLive (body : Program) : Program :=
  le (plus (R .finalNow) (N 1)) (S .expires) body (bad staleClaim)

def leaseNext : Program :=
  le (S .maxAttempts) (S .attempts)
    (ready { status := N 3, expires := N 0 })
    (le (plus (S .token) (N 1)) (N machineMax)
      (le (plus (S .attempts) (N 1)) (N machineMax)
        (ready {
          status := N 1
          token := plus (S .token) (N 1)
          attempts := plus (S .attempts) (N 1)
          expires := deadline })
        (bad exhausted)) (bad exhausted))

def claimEligible : Program :=
  eq (S .status) (N 0) leaseNext
    (eq (S .status) (N 1)
      (le (S .expires) (R .now) leaseNext (bad staleClaim))
      (eq (S .kind) (N 1)
        (eq (S .status) (N 4)
          (le (S .expires) (R .now) (ready { status := N 5, expires := N 0 })
            (bad staleClaim)) (bad staleClaim)) (bad staleClaim)))

def claimProgram : Program := deadlineGuard
  (le (N 1) (S .maxAttempts)
    (le (S .maxAttempts) (N machineMax)
      (eq (S .kind) (N 0)
        (eq (R .version) (S .version)
          (le (S .due) (R .now) (.ordered claimEligible (bad orderBlocked))
            (bad staleClaim)) (bad messageVersion))
        (eq (S .kind) (N 1)
          (eq (S .status) (N 4) claimEligible
            (le (S .due) (R .now) claimEligible (bad staleClaim)))
          (bad invalidState))) (bad invalidInput)) (bad invalidInput))

def renewBody : Program := deadlineGuard
  (le (S .expires) deadline (ready { expires := deadline }) (ready {}))

def renewProgram : Program := live renewBody

def heartbeatProgram : Program := jobLease
  (eq (S .status) (N 4) (bad invalidState) renewBody)

def checkpointProgram : Program := jobLease
  (eq (S .status) (N 1) (ready { checkpoint := R .checkpoint }) (bad invalidState))

def nackProgram : Program := live
  (le (plus (R .now) (R .delay)) (N machineMax)
    (le (S .maxAttempts) (S .attempts)
      (ready { status := N 3, expires := N 0, due := plus (R .now) (R .delay) })
      (ready { status := N 0, expires := N 0, due := plus (R .now) (R .delay) }))
    (bad invalidInput))

def cancelProgram : Program :=
  eq (S .status) (N 0) (ready { status := N 5 })
    (eq (S .status) (N 1) (ready { status := N 4 })
      (eq (S .status) (N 4) (ready {}) (bad invalidState)))

def stopProgram : Program := jobLease
  (eq (S .status) (N 4) (ready { status := N 5, expires := N 0 }) (bad invalidState))

def finishProgram : Program := jobLease
  (eq (S .status) (N 1)
    (finalLive
      (eq (S .period) (N 0) (effect { status := N 2, expires := N 0, attempts := N 0 })
        (le (plus (S .due) (S .period)) (N machineMax)
          (le (plus (S .cycle) (N 1)) (N machineMax)
            (effect {
              status := N 0
              expires := N 0
              attempts := N 0
              due := plus (S .due) (S .period)
              cycle := plus (S .cycle) (N 1)
              checkpoint := S .origin }) (bad exhausted)) (bad exhausted))))
    (bad invalidState))

inductive Operation where
  | claim | renew | ack | nack | checkpoint | cancel | stop | finish
  deriving DecidableEq, Repr

def operationProgram : Operation → Program
  | .claim => claimProgram
  | .renew => eq (S .kind) (N 0)
      (eq (R .version) (S .version) renewProgram (bad staleClaim))
      (eq (S .kind) (N 1) heartbeatProgram (bad invalidState))
  | .ack => eq (S .kind) (N 0)
      (eq (R .version) (S .version)
        (live (finalLive (effect { status := N 2, expires := N 0 }))) (bad staleClaim))
      (bad invalidState)
  | .nack => eq (S .kind) (N 0)
      (eq (R .version) (S .version) nackProgram (bad staleClaim)) (bad invalidState)
  | .checkpoint => eq (S .kind) (N 1)
      checkpointProgram (bad invalidState)
  | .cancel => eq (S .kind) (N 1) cancelProgram (bad invalidState)
  | .stop => eq (S .kind) (N 1) stopProgram (bad invalidState)
  | .finish => eq (S .kind) (N 1) finishProgram (bad invalidState)

def program (op : Operation) : Program :=
  eq (R .tenant) (S .tenant)
    (eq (R .subject) (S .subject) (historyGuard (operationProgram op)) .deny) .deny

def coreTransition (op : Operation) (s : Snapshot) (r : Request) (rows : List Snapshot) : Outcome :=
  interpret s r rows (program op)

def transition (op : Operation) (facts : Checked DomainAuthority.Facts)
    (s : Snapshot) (r : Request) (rows : List Snapshot) : Outcome :=
  if DomainAuthority.permitted facts then coreTransition op s r rows else .denied

@[simp] theorem current_authority_denial (op : Operation) (facts : Checked DomainAuthority.Facts)
    (s : Snapshot) (r : Request) (rows : List Snapshot)
    (h : DomainAuthority.permitted facts = false) : transition op facts s r rows = .denied := by
  simp [transition, h]

theorem creator_denial (op : Operation) (s : Snapshot) (r : Request) (rows : List Snapshot)
    (h : r.tenant ≠ s.tenant ∨ r.subject ≠ s.subject) :
    coreTransition op s r rows = .denied := by
  rcases h with h | h
  · simp [coreTransition, program, interpret, expression, requestGet, get, eq, S, R, h]
  · by_cases ht : r.tenant = s.tenant <;>
      simp [coreTransition, program, interpret, expression, requestGet, get, eq, S, R, h, ht]

theorem rejected_unchanged (p : Program) (s : Snapshot) (r : Request) (rows : List Snapshot)
    (reason : Nat) (s' : Snapshot) (h : interpret s r rows p = .rejected reason s') : s' = s := by
  induction p with
  | deny => cases h
  | reject reason => cases h; rfl
  | prepare c effect => cases h
  | equal a b yes no ihy ihn =>
      simp only [interpret] at h
      split at h
      · exact ihy h
      · exact ihn h
  | le a b yes no ihy ihn =>
      simp only [interpret] at h
      split at h
      · exact ihy h
      · exact ihn h
  | ordered yes no ihy ihn =>
      simp only [interpret] at h
      split at h
      · exact ihn h
      · exact ihy h

theorem creator_preserved (p : Program) (s : Snapshot) (r : Request) (rows : List Snapshot)
    (s' : Snapshot) (intent : Option Intent) (h : interpret s r rows p = .prepared s' intent) :
    s'.tenant = s.tenant ∧ s'.subject = s.subject ∧ s'.target = s.target ∧ s'.origin = s.origin := by
  induction p with
  | deny => cases h
  | reject reason => cases h
  | prepare c effect => cases h; exact ⟨rfl, rfl, rfl, rfl⟩
  | equal a b yes no ihy ihn =>
      simp only [interpret] at h
      split at h
      · exact ihy h
      · exact ihn h
  | le a b yes no ihy ihn =>
      simp only [interpret] at h
      split at h
      · exact ihy h
      · exact ihn h
  | ordered yes no ihy ihn =>
      simp only [interpret] at h
      split at h
      · exact ihn h
      · exact ihy h

theorem stale_history_rejected (op : Operation) (s : Snapshot) (r : Request) (rows : List Snapshot)
    (ht : r.tenant = s.tenant) (hs : r.subject = s.subject)
    (h : r.history ≠ s.generation ∨ r.currentHistory ≠ s.generation) :
    coreTransition op s r rows = .rejected staleHistory s := by
  rcases h with h | h
  · simp [coreTransition, program, historyGuard, interpret, expression, requestGet, get,
      eq, S, R, bad, ht, hs, h]
  · by_cases hh : r.history = s.generation <;>
      simp [coreTransition, program, historyGuard, interpret, expression, requestGet, get,
        eq, S, R, bad, ht, hs, h, hh]

theorem live_stale_token (s : Snapshot) (r : Request) (rows : List Snapshot) (p : Program)
    (h : r.token ≠ s.token) : interpret s r rows (live p) = .rejected staleClaim s := by
  by_cases phase : s.status = 1 <;>
    simp [live, interpret, expression, get, requestGet, eq, le, S, R, N, bad, phase, h]

theorem live_not_leased (s : Snapshot) (r : Request) (rows : List Snapshot) (p : Program)
    (h : s.status ≠ 1) : interpret s r rows (live p) = .rejected staleClaim s := by
  simp [live, interpret, expression, get, requestGet, eq, S, N, bad, h]

theorem live_expired (s : Snapshot) (r : Request) (rows : List Snapshot) (p : Program)
    (h : s.expires ≤ r.now) : interpret s r rows (live p) = .rejected staleClaim s := by
  have hn : ¬ r.now + 1 ≤ s.expires := by omega
  by_cases phase : s.status = 1 <;> by_cases tok : r.token = s.token <;>
    simp [live, interpret, expression, get, requestGet, eq, le, plus, S, R, N, bad, phase, tok, hn]

theorem final_expiry_rejected (s : Snapshot) (r : Request) (rows : List Snapshot) (p : Program)
    (h : s.expires ≤ r.finalNow) : interpret s r rows (finalLive p) = .rejected staleClaim s := by
  have hn : ¬ r.finalNow + 1 ≤ s.expires := by omega
  simp [finalLive, interpret, expression, get, requestGet, le, plus, S, R, N, bad, hn]

theorem order_rejected (s : Snapshot) (r : Request) (rows : List Snapshot) (p : Program)
    (h : blocked s rows = true) :
    interpret s r rows (.ordered p (.reject orderBlocked)) = .rejected orderBlocked s := by
  simp [interpret, h]

theorem exhausted_dead_letters (s : Snapshot) (r : Request) (rows : List Snapshot)
    (h : s.maxAttempts ≤ s.attempts) :
    interpret s r rows leaseNext = .prepared { s with status := 3, expires := 0 } none := by
  simp [leaseNext, interpret, expression, successor, get, requestGet, le, S, N, ready, h]

theorem claim_token_attempt (s : Snapshot) (r : Request) (rows : List Snapshot)
    (remaining : s.attempts < s.maxAttempts) (tokenRoom : s.token + 1 ≤ machineMax)
    (attemptRoom : s.attempts + 1 ≤ machineMax) :
    interpret s r rows leaseNext = .prepared
      { s with
        status := 1
        token := s.token + 1
        attempts := s.attempts + 1
        expires := r.leaseBase + r.duration } none := by
  have h : ¬ s.maxAttempts ≤ s.attempts := by omega
  simp [leaseNext, interpret, expression, successor, get, requestGet, le, S, R, N,
    ready, plus, deadline, h, tokenRoom, attemptRoom]

/-- Effect and inbox identity are derived from the old snapshot, never supplied
    as a caller assertion that an effect already happened. -/
def Intent.argument (i : Intent) : Nat :=
  if i.source.kind = 0 then i.source.payload else i.source.checkpoint

def Intent.inboxIdentity (i : Intent) : Nat × Nat × Nat × Nat :=
  (i.source.kind, i.source.name, i.source.id,
    if i.source.kind = 0 then 0 else i.source.cycle)

theorem repeat_ack_rejected (s : Snapshot) (r : Request) (rows : List Snapshot)
    (queue : s.kind = 0) (acked : s.status = 2) :
    interpret s r rows (operationProgram .ack) = .rejected staleClaim s := by
  by_cases version : r.version = s.version <;>
    simp [operationProgram, live, interpret, expression, get, requestGet,
      eq, S, R, N, bad, queue, acked, version]

theorem checkpoint_same_content (s : Snapshot) (r : Request) (rows : List Snapshot)
    (job : s.kind = 1) (leased : s.status = 1) (token : r.token = s.token)
    (liveExpiry : r.now + 1 ≤ s.expires) (same : r.checkpoint = s.checkpoint) :
    interpret s r rows (operationProgram .checkpoint) = .prepared s none := by
  cases s
  simp_all [operationProgram, checkpointProgram, jobLease, interpret, expression, get,
    requestGet, successor, eq, le, plus, S, R, N, ready]

theorem cancel_requested_blocks (op : Operation) (s : Snapshot) (r : Request) (rows : List Snapshot)
    (job : s.kind = 1) (cancelled : s.status = 4)
    (token : r.token = s.token) (liveExpiry : r.now + 1 ≤ s.expires)
    (operation : op = .renew ∨ op = .checkpoint ∨ op = .finish) :
    interpret s r rows (operationProgram op) = .rejected invalidState s := by
  rcases operation with hOp | hOp | hOp <;> subst op <;>
    simp [operationProgram, heartbeatProgram, checkpointProgram, finishProgram, jobLease,
      interpret, expression, get, requestGet, eq, le, plus, S, R, N, bad,
      job, cancelled, token, liveExpiry]

theorem cancelled_blocks (op : Operation) (s : Snapshot) (r : Request) (rows : List Snapshot)
    (job : s.kind = 1) (cancelled : s.status = 5)
    (operation : op = .renew ∨ op = .checkpoint ∨ op = .finish) :
    interpret s r rows (operationProgram op) = .rejected staleClaim s := by
  rcases operation with hOp | hOp | hOp <;> subst op <;>
    by_cases token : r.token = s.token <;> by_cases liveExpiry : r.now + 1 ≤ s.expires <;>
      simp [operationProgram, heartbeatProgram, checkpointProgram, finishProgram, jobLease,
        interpret, expression, get, requestGet, eq, le, plus, S, R, N, bad,
        job, cancelled, token, liveExpiry]

theorem job_stale_token_precedes_phase (s : Snapshot) (r : Request) (rows : List Snapshot)
    (body : Program) (stale : r.token ≠ s.token) :
    interpret s r rows (jobLease body) = .rejected staleClaim s := by
  simp [jobLease, interpret, expression, requestGet, get, eq, R, S, bad, stale]

theorem job_expiry_precedes_phase (s : Snapshot) (r : Request) (rows : List Snapshot)
    (body : Program) (expired : s.expires ≤ r.now) :
    interpret s r rows (jobLease body) = .rejected staleClaim s := by
  have past : ¬ r.now + 1 ≤ s.expires := by omega
  by_cases token : r.token = s.token <;>
    simp [jobLease, interpret, expression, requestGet, get, eq, le, plus, R, S, N, bad, token, past]

theorem renewal_nonshortening (s : Snapshot) (r : Request) (rows : List Snapshot)
    (leased : s.status = 1) (token : r.token = s.token)
    (liveExpiry : r.now + 1 ≤ s.expires)
    (positive : 1 ≤ r.duration) (bounded : r.duration ≤ 86400000)
    (fits : r.leaseBase + r.duration ≤ machineMax) :
    interpret s r rows renewProgram =
      .prepared { s with expires := max s.expires (r.leaseBase + r.duration) } none := by
  by_cases grows : s.expires ≤ r.leaseBase + r.duration
  · simp [renewProgram, renewBody, live, deadlineGuard, interpret, expression, successor,
      get, requestGet, eq, le, plus, deadline, S, R, N, ready,
      leased, token, liveExpiry, positive, bounded, fits, grows, Nat.max_eq_right grows]
  · have smaller : r.leaseBase + r.duration ≤ s.expires := by omega
    simp [renewProgram, renewBody, live, deadlineGuard, interpret, expression, successor,
      get, requestGet, eq, le, plus, deadline, S, R, N, ready,
      leased, token, liveExpiry, positive, bounded, fits, grows, Nat.max_eq_left smaller]

theorem periodic_finish (s : Snapshot) (r : Request) (rows : List Snapshot)
    (leased : s.status = 1) (token : r.token = s.token)
    (liveExpiry : r.now + 1 ≤ s.expires) (finalExpiry : r.finalNow + 1 ≤ s.expires)
    (periodic : s.period ≠ 0) (dueFits : s.due + s.period ≤ machineMax)
    (cycleFits : s.cycle + 1 ≤ machineMax) :
    interpret s r rows finishProgram = .prepared
      { s with
        status := 0
        expires := 0
        attempts := 0
        due := s.due + s.period
        cycle := s.cycle + 1
        checkpoint := s.origin } (some ⟨s⟩) := by
  simp [finishProgram, jobLease, finalLive, interpret, expression, successor, get, requestGet,
    eq, le, plus, S, R, N, effect, leased, token, liveExpiry, finalExpiry,
    periodic, dueFits, cycleFits]

theorem ordinal_not_id_or_due (s earlier : Snapshot) (id due : Nat) :
    predecessor s { earlier with id := id, due := due } = predecessor s earlier := rfl

theorem earlier_live_blocks (s earlier : Snapshot)
    (tenant : earlier.tenant = s.tenant) (subject : earlier.subject = s.subject)
    (name : earlier.name = s.name) (key : earlier.key = s.key)
    (ordinal : earlier.ordinal + 1 ≤ s.ordinal)
    (active : earlier.status = 0 ∨ earlier.status = 1) :
    blocked s [earlier] = true := by
  rcases active with h | h <;>
    simp [blocked, predecessor, tenant, subject, name, key, ordinal, h]

theorem reclamation_eligible (s : Snapshot) (r : Request) (rows : List Snapshot)
    (leased : s.status = 1) (expired : s.expires ≤ r.now) :
    interpret s r rows claimEligible = interpret s r rows leaseNext := by
  simp [claimEligible, interpret, expression, get, requestGet, eq, le, S, R, N,
    leased, expired]

theorem next_attempt_bounded (s : Snapshot) (remaining : s.attempts < s.maxAttempts) :
    0 < s.attempts + 1 ∧ s.attempts + 1 ≤ s.maxAttempts := by omega

/- Explicit boundary: no enqueue/schedule duplicate recognition, status response,
   from_outbox, global due-time candidate selection or bounded 128-row cleanup
   transaction is implemented here. `claim` checks one candidate and computes its
   per-key ordinal blockers from supplied queue rows. Saga compensation remains
   in its separate module; no compensated-job route is claimed by this module.
   The adapter binds facts to this producer and target, proves scope completeness,
   supplies persisted wall times and adjusted leaseBase, and must revalidate the
   final conditional update after effect computation inside one rollback-capable
   transaction. A prepared intent is not a receipt, commit or no-effect guarantee. -/

end Ral.DomainWork
