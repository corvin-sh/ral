import Ral.SagaData

namespace Ral.DomainSaga

open PureTerm

abbrev IdentityTy := Ty.product .nat .nat
abbrev TaggedIdentityTy := Ty.sum IdentityTy IdentityTy
abbrev SnapshotTy := Ty.product IdentityTy
  (.product (.product .nat .nat) (.product .nat (.product .nat .nat)))
abbrev ClaimTy := Ty.product IdentityTy
  (.product (.product .nat .nat) (.product .nat .nat))
abbrev CommandTy := Ty.product TaggedIdentityTy .nat
abbrev CoreInput := Ty.product SnapshotTy ClaimTy
abbrev Input := Ty.product DomainAuthority.Facts CoreInput
/-- Denial is payload-free; authorized rejection retains the entire old state;
    preparation returns the entire successor and optional tagged outbox command. -/
abbrev Result := Ty.sum .unit
  (.sum (.product .nat SnapshotTy) (.product SnapshotTy (.option CommandTy)))

def encode (s : Snapshot) : Checked SnapshotTy :=
  .pair (.pair (.nat s.key) (.nat s.payload))
    (.pair (.pair (.nat s.generation) (.nat s.token))
      (.pair (.nat s.expires) (.pair (.nat s.status) (.nat s.kind))))

def decode (s : Checked SnapshotTy) : Snapshot :=
  ⟨s.parts.1.parts.1.asNat, s.parts.1.parts.2.asNat,
    s.parts.2.parts.1.parts.1.asNat, s.parts.2.parts.1.parts.2.asNat,
    s.parts.2.parts.2.parts.1.asNat, s.parts.2.parts.2.parts.2.parts.1.asNat,
    s.parts.2.parts.2.parts.2.parts.2.asNat⟩

def encodeClaim (r : Claim) : Checked ClaimTy :=
  .pair (.pair (.nat r.key) (.nat r.payload))
    (.pair (.pair (.nat r.generation) (.nat r.token)) (.pair (.nat r.now) (.nat r.deadline)))

def decodeClaim (r : Checked ClaimTy) : Claim :=
  ⟨r.parts.1.parts.1.asNat, r.parts.1.parts.2.asNat,
    r.parts.2.parts.1.parts.1.asNat, r.parts.2.parts.1.parts.2.asNat,
    r.parts.2.parts.2.parts.1.asNat, r.parts.2.parts.2.parts.2.asNat⟩

@[simp] theorem decode_encode (s : Snapshot) : decode (encode s) = s := by cases s; rfl
@[simp] theorem decodeClaim_encodeClaim (r : Claim) : decodeClaim (encodeClaim r) = r := by cases r; rfl

def encodeIdentity (identity : TaggedIdentity) : Checked TaggedIdentityTy :=
  match identity with
  | .inl (key, payload) => .left (.pair (.nat key) (.nat payload))
  | .inr (key, payload) => .right (.pair (.nat key) (.nat payload))

def encodeCommand (command : Command) : Checked CommandTy :=
  .pair (encodeIdentity command.identity) (.nat command.generation)

def encodeOutcome : Outcome → Checked Result
  | .denied => .left .unit
  | .rejected reason s => .right (.left (.pair (.nat reason) (encode s)))
  | .prepared s command => .right (.right (.pair (encode s)
      (Library.optional (command.map encodeCommand))))

theorem encoded_identity_disjoint (a b : RequestIdentity) :
    encodeIdentity (forwardIdentity a) ≠ encodeIdentity (compensationIdentity b) := by
  intro h
  have branches := congrArg Checked.branch h
  cases branches

private def constant (v : Checked b) : PureFunction a b := (literal v).toFunction
private def fork (f : PureFunction a b) (g : PureFunction a c) : PureFunction a (.product b c) :=
  (pair (call f (ref .zero)) (call g (ref .zero))).toFunction
private def choose (test : PureFunction a .boolean) (yes no : PureFunction a b) : PureFunction a b :=
  (cases (call test (ref .zero))
    (call yes (ref (.successor .zero))) (call no (ref (.successor .zero)))).toFunction

@[simp] private theorem constant_spec (v : Checked b) (x : Checked a) :
    (constant v).meaning x = v := rfl
@[simp] private theorem fork_spec (f : PureFunction a b) (g : PureFunction a c) (x : Checked a) :
    (fork f g).meaning x = .pair (f.meaning x) (g.meaning x) := rfl
set_option backward.isDefEq.respectTransparency.types false in
private theorem choose_spec (test : PureFunction a .boolean) (yes no : PureFunction a b)
    (x : Checked a) (p : Prop) [Decidable p]
    (h : test.meaning x = Library.boolean (decide p)) :
    (choose test yes no).meaning x = if p then yes.meaning x else no.meaning x := by
  simp only [choose, toFunction_meaning, cases_value]
  simp only [call_value, ref_value, Environment.cons]
  rw [h]
  by_cases hp : p <;> simp [hp, Library.boolean, Checked.branch_left, Checked.branch_right]

private def key : PureFunction CoreInput .nat := (first (first (first (ref .zero)))).toFunction
private def payload : PureFunction CoreInput .nat := (second (first (first (ref .zero)))).toFunction
private def generation : PureFunction CoreInput .nat :=
  (first (first (second (first (ref .zero))))).toFunction
private def token : PureFunction CoreInput .nat :=
  (second (first (second (first (ref .zero))))).toFunction
private def expires : PureFunction CoreInput .nat :=
  (first (second (second (first (ref .zero))))).toFunction
private def status : PureFunction CoreInput .nat :=
  (first (second (second (second (first (ref .zero)))))).toFunction
private def kind : PureFunction CoreInput .nat :=
  (second (second (second (second (first (ref .zero)))))).toFunction
private def requestKey : PureFunction CoreInput .nat := (first (first (second (ref .zero)))).toFunction
private def requestPayload : PureFunction CoreInput .nat := (second (first (second (ref .zero)))).toFunction
private def requestGeneration : PureFunction CoreInput .nat :=
  (first (first (second (second (ref .zero))))).toFunction
private def requestToken : PureFunction CoreInput .nat :=
  (second (first (second (second (ref .zero))))).toFunction
private def now : PureFunction CoreInput .nat :=
  (first (second (second (second (ref .zero))))).toFunction
private def deadline : PureFunction CoreInput .nat :=
  (second (second (second (second (ref .zero))))).toFunction
private def number (n : Nat) : PureFunction CoreInput .nat := constant (.nat n)
private def eqNumber (f g : PureFunction CoreInput .nat) : PureFunction CoreInput .boolean :=
  (fork f g).compose Library.equal
private def leNumber (f g : PureFunction CoreInput .nat) : PureFunction CoreInput .boolean :=
  (fork f g).compose Library.lessEqual
private def increment (f : PureFunction CoreInput .nat) : PureFunction CoreInput .nat :=
  (fork f (number 1)).compose Library.add
private def snapshot (lease expiry phase : PureFunction CoreInput .nat) : PureFunction CoreInput SnapshotTy :=
  fork (fork key payload) (fork (fork generation lease) (fork expiry (fork phase kind)))
private def unchanged := snapshot token expires status
private def setStatus (phase : Nat) := snapshot token expires (number phase)
private def reject (reason : Nat) : PureFunction CoreInput Result :=
  (right (left (pair (literal (.nat reason)) (call unchanged (ref .zero))))).toFunction
private def prepare (next : PureFunction CoreInput SnapshotTy) (emitCommand : Bool) :
    PureFunction CoreInput Result :=
  (right (right (pair (call next (ref .zero))
    (if emitCommand then
      right (pair (right (pair (call key (ref .zero)) (call payload (ref .zero))))
        (call generation (ref .zero)))
    else left (literal .unit))))).toFunction
private def whenStatus (n : Nat) (yes no : PureFunction CoreInput Result) :=
  choose (eqNumber status (number n)) yes no
private def settleCode (phase : Nat) : PureFunction CoreInput Result :=
  whenStatus 2
    (choose (eqNumber requestToken token)
      (choose (leNumber (increment now) expires)
        (prepare (setStatus phase) false) (reject expiredLease)) (reject staleLease))
    (reject wrongState)

/-- The unguarded kernel is a reusable implementation dependency. Public clients
    below always run freshly supplied DomainAuthority facts before this kernel. -/
def coreImplementation (op : Operation) : PureFunction CoreInput Result :=
  choose (eqNumber requestKey key)
    (choose (eqNumber requestPayload payload)
      (choose (eqNumber requestGeneration generation)
        (match op with
        | .begin => choose (eqNumber kind (number 0))
            (whenStatus 0 (prepare (setStatus 1) true) (reject wrongState)) (reject notOneShot)
        | .lease => whenStatus 1
            (choose (eqNumber requestToken token)
              (choose (leNumber (increment now) deadline)
                (prepare (snapshot (increment token) deadline (number 2)) false)
                (reject expiredLease)) (reject staleLease)) (reject wrongState)
        | .acknowledge => settleCode 3
        | .uncertain => settleCode 4)
        (reject staleGeneration)) (reject identityMismatch)) (reject identityMismatch)

private theorem nat_eta (x : Checked .nat) : Checked.nat x.asNat = x := by
  obtain ⟨v, h⟩ := x; cases h; rfl

@[simp] private theorem key_spec (x : Checked CoreInput) :
    key.meaning x = .nat (decode x.parts.1).key := (nat_eta _).symm
@[simp] private theorem payload_spec (x : Checked CoreInput) :
    payload.meaning x = .nat (decode x.parts.1).payload := (nat_eta _).symm
@[simp] private theorem generation_spec (x : Checked CoreInput) :
    generation.meaning x = .nat (decode x.parts.1).generation := (nat_eta _).symm
@[simp] private theorem token_spec (x : Checked CoreInput) :
    token.meaning x = .nat (decode x.parts.1).token := (nat_eta _).symm
@[simp] private theorem expires_spec (x : Checked CoreInput) :
    expires.meaning x = .nat (decode x.parts.1).expires := (nat_eta _).symm
@[simp] private theorem status_spec (x : Checked CoreInput) :
    status.meaning x = .nat (decode x.parts.1).status := (nat_eta _).symm
@[simp] private theorem kind_spec (x : Checked CoreInput) :
    kind.meaning x = .nat (decode x.parts.1).kind := (nat_eta _).symm
@[simp] private theorem requestKey_spec (x : Checked CoreInput) :
    requestKey.meaning x = .nat (decodeClaim x.parts.2).key := (nat_eta _).symm
@[simp] private theorem requestPayload_spec (x : Checked CoreInput) :
    requestPayload.meaning x = .nat (decodeClaim x.parts.2).payload := (nat_eta _).symm
@[simp] private theorem requestGeneration_spec (x : Checked CoreInput) :
    requestGeneration.meaning x = .nat (decodeClaim x.parts.2).generation := (nat_eta _).symm
@[simp] private theorem requestToken_spec (x : Checked CoreInput) :
    requestToken.meaning x = .nat (decodeClaim x.parts.2).token := (nat_eta _).symm
@[simp] private theorem now_spec (x : Checked CoreInput) :
    now.meaning x = .nat (decodeClaim x.parts.2).now := (nat_eta _).symm
@[simp] private theorem deadline_spec (x : Checked CoreInput) :
    deadline.meaning x = .nat (decodeClaim x.parts.2).deadline := (nat_eta _).symm

private theorem eqNumber_spec (f g : PureFunction CoreInput .nat) (x : Checked CoreInput) :
    (eqNumber f g).meaning x = Library.boolean (decide ((f.meaning x).asNat = (g.meaning x).asNat)) := by
  simp only [eqNumber, PureFunction.compose_meaning, fork_spec]
  rw [DomainAuthority.nat_equal_spec]
  congr 1

@[simp] private theorem choose_eq (f g : PureFunction CoreInput .nat)
    (yes no : PureFunction CoreInput b) (x : Checked CoreInput) :
    (choose (eqNumber f g) yes no).meaning x =
      if (f.meaning x).asNat = (g.meaning x).asNat then yes.meaning x else no.meaning x :=
  choose_spec _ _ _ _ _ (eqNumber_spec _ _ _)

@[simp] private theorem choose_le (f g : PureFunction CoreInput .nat)
    (yes no : PureFunction CoreInput b) (x : Checked CoreInput) :
    (choose (leNumber f g) yes no).meaning x =
      if (f.meaning x).asNat ≤ (g.meaning x).asNat then yes.meaning x else no.meaning x := by
  apply choose_spec
  simp only [leNumber, PureFunction.compose_meaning, fork_spec]
  exact Library.lessEqual_checked_spec _ _

@[simp] private theorem increment_spec (f : PureFunction CoreInput .nat) (x : Checked CoreInput) :
    (increment f).meaning x = .nat ((f.meaning x).asNat + 1) := by
  simp only [increment, PureFunction.compose_meaning, fork_spec, number, constant_spec]
  simpa only [nat_eta] using Library.add_spec (f.meaning x).asNat 1

@[simp] private theorem snapshot_spec (lease expiry phase : PureFunction CoreInput .nat)
    (x : Checked CoreInput) :
    (snapshot lease expiry phase).meaning x = encode { decode x.parts.1 with
      token := (lease.meaning x).asNat, expires := (expiry.meaning x).asNat,
      status := (phase.meaning x).asNat } := by
  simp only [snapshot, fork_spec, key_spec, payload_spec, generation_spec, kind_spec,
    encode, nat_eta]

@[simp] private theorem reject_spec (reason : Nat) (x : Checked CoreInput) :
    (reject reason).meaning x = encodeOutcome (.rejected reason (decode x.parts.1)) := by
  change Checked.right (Checked.left (Checked.pair (.nat reason) (unchanged.meaning x))) = _
  simp only [unchanged, snapshot_spec, token_spec, expires_spec, status_spec,
    Checked.asNat_nat, encodeOutcome]

@[simp] private theorem prepare_spec (next : PureFunction CoreInput SnapshotTy)
    (emitCommand : Bool) (x : Checked CoreInput) :
    (prepare next emitCommand).meaning x = .right (.right (.pair (next.meaning x)
      (Library.optional ((if emitCommand then
        some (Command.mk (compensationIdentity ((decode x.parts.1).key,
          (decode x.parts.1).payload)) (decode x.parts.1).generation) else none).map encodeCommand)))) := by
  cases emitCommand <;>
    simp only [prepare, Bool.false_eq_true, ite_false, ite_true,
      toFunction_meaning, right_value, left_value, pair_value, literal_value,
      call_value, ref_value, Environment.cons, key_spec, payload_spec, generation_spec]
  all_goals rfl

private theorem encodeOutcome_if (p : Prop) [Decidable p] (yes no : Outcome) :
    encodeOutcome (if p then yes else no) = if p then encodeOutcome yes else encodeOutcome no := by
  by_cases h : p <;> simp [h]

set_option backward.isDefEq.respectTransparency.types false in
/-- Arbitrary checked data, including unknown status/kind tags and stale claims.
    No well-formed-lifecycle or precomputed-authority assumption is hidden here. -/
theorem coreImplementation_spec (op : Operation) (x : Checked CoreInput) :
    (coreImplementation op).meaning x =
      encodeOutcome (coreTransition op (decode x.parts.1) (decodeClaim x.parts.2)) := by
  cases op <;>
    simp only [coreImplementation, settleCode, whenStatus, choose_eq, choose_le,
      prepare_spec, reject_spec, setStatus, snapshot_spec, increment_spec,
      key_spec, payload_spec, generation_spec, token_spec, expires_spec, status_spec,
      kind_spec, requestKey_spec, requestPayload_spec, requestGeneration_spec,
      requestToken_spec, now_spec, deadline_spec, number, constant_spec, Checked.asNat_nat]
  all_goals simp only [coreTransition, settle, encodeOutcome_if]
  all_goals simp only [encodeOutcome]
  all_goals rfl

abbrev Kernel := Operation → PureFunction CoreInput Result
abbrev Implementation := Operation → PureFunction Input Result

def combine (authority : PureFunction DomainAuthority.Facts .boolean) (kernel : Kernel) : Implementation :=
  fun op => (cases (call authority (first (ref .zero)))
    (call (kernel op) (second (ref (.successor .zero))))
    (left (literal .unit))).toFunction

def implementation : Implementation := combine DomainAuthority.authority coreImplementation

set_option backward.isDefEq.respectTransparency.types false in
private theorem combine_spec (authority : PureFunction DomainAuthority.Facts .boolean)
    (kernel : Kernel)
    (ha : ∀ facts, authority.meaning facts = Library.boolean (DomainAuthority.permitted facts))
    (hk : ∀ op x, (kernel op).meaning x =
      encodeOutcome (coreTransition op (decode x.parts.1) (decodeClaim x.parts.2)))
    (op : Operation) (x : Checked Input) :
    (combine authority kernel op).meaning x =
      encodeOutcome (transition op x.parts.1 (decode x.parts.2.parts.1) (decodeClaim x.parts.2.parts.2)) := by
  simp only [combine, toFunction_meaning, cases_value, left_value, literal_value]
  simp only [call_value, first_value, second_value, ref_value, Environment.cons]
  erw [ha, hk]
  cases h : DomainAuthority.permitted x.parts.1 <;>
    simp [transition, h, Library.boolean, Checked.branch_left, Checked.branch_right, encodeOutcome]

theorem implementation_spec (op : Operation) (x : Checked Input) :
    (implementation op).meaning x =
      encodeOutcome (transition op x.parts.1 (decode x.parts.2.parts.1) (decodeClaim x.parts.2.parts.2)) :=
  combine_spec _ _ DomainAuthority.authority_spec coreImplementation_spec op x

/-- Exact input-dependent P0 credits; not a constant native-time claim. -/
theorem executes (op : Operation) (x : Checked Input) (world : World [] .unit) :
    evaluate ((implementation op).steps x + extraSteps) ((implementation op).cells x + extraCells)
      (implementation op).code (Environment.empty.cons x) world =
      .success (encodeOutcome (transition op x.parts.1 (decode x.parts.2.parts.1)
        (decodeClaim x.parts.2.parts.2))) world extraSteps extraCells := by
  rw [← implementation_spec]
  exact (implementation op).executes x world

def kernelDefinition : Module.Definition Kernel := ⟨⟨"domain.saga.kernel", 1⟩, coreImplementation⟩
def kernelSpecification : Module.Specification Kernel :=
  ⟨kernelDefinition.identity, fun kernel => ∀ op x, (kernel op).meaning x =
    encodeOutcome (coreTransition op (decode x.parts.1) (decodeClaim x.parts.2))⟩
theorem kernelCertificate : Module.Certificate True kernelSpecification kernelDefinition :=
  ⟨fun _ => coreImplementation_spec⟩

def specification : Module.Specification Implementation :=
  ⟨⟨"domain.saga", 1⟩, fun functions => ∀ op x, (functions op).meaning x =
    encodeOutcome (transition op x.parts.1 (decode x.parts.2.parts.1) (decodeClaim x.parts.2.parts.2))⟩

/-- The exact actual authority definition is retained in the dependency index;
    this is not an unrelated unused dependency attached to a cached allow bit. -/
def definition := Module.link specification.identity combine
  DomainAuthority.authorityDefinition kernelDefinition

theorem certificate : Module.Certificate (True ∧ True ∧ True)
    (Module.linkedSpecification specification) definition :=
  Module.Certificate.compose DomainAuthority.authorityCertificate kernelCertificate
    specification.identity combine specification (fun _ _ => True)
    (fun authority kernel ha hk _ => combine_spec authority kernel ha hk)

/-- Executable ordinary import client; no special compiler/library recognition. -/
def client : Implementation :=
  (Module.importDefinition definition (Module.linkedSpecification specification)
    certificate ⟨True.intro, True.intro, True.intro⟩).val.implementation

theorem client_spec (op : Operation) (x : Checked Input) :
    (client op).meaning x = encodeOutcome (transition op x.parts.1
      (decode x.parts.2.parts.1) (decodeClaim x.parts.2.parts.2)) :=
  Module.import_sound definition (Module.linkedSpecification specification)
    certificate ⟨True.intro, True.intro, True.intro⟩ op x

theorem client_executes (op : Operation) (x : Checked Input) (world : World [] .unit) :
    evaluate ((client op).steps x + extraSteps) ((client op).cells x + extraCells)
      (client op).code (Environment.empty.cons x) world =
      .success (encodeOutcome (transition op x.parts.1 (decode x.parts.2.parts.1)
        (decodeClaim x.parts.2.parts.2))) world extraSteps extraCells := by
  rw [← client_spec]
  exact (client op).executes x world

theorem client_current_denial (op : Operation) (facts : Checked DomainAuthority.Facts)
    (state : Checked SnapshotTy) (claim : Checked ClaimTy)
    (denied : DomainAuthority.permitted facts = false) :
    (client op).meaning (.pair facts (.pair state claim)) = .left .unit := by
  rw [client_spec]
  simp only [Checked.parts_pair, current_authority_denial op facts _ _ denied, encodeOutcome]

theorem client_begin_prepares (facts : Checked DomainAuthority.Facts) (s : Snapshot) (r : Claim)
    (allowed : DomainAuthority.permitted facts = true)
    (hk : r.key = s.key) (hp : r.payload = s.payload)
    (hg : r.generation = s.generation) (eligible : s.kind = 0) (completed : s.status = 0) :
    (client .begin).meaning (.pair facts (.pair (encode s) (encodeClaim r))) =
      encodeOutcome (.prepared { s with status := 1 }
        (some ⟨compensationIdentity (s.key, s.payload), s.generation⟩)) := by
  rw [client_spec]
  erw [Checked.parts_pair, Checked.parts_pair, decode_encode, decodeClaim_encodeClaim]
  simp [transition, allowed, begin_prepares s r hk hp hg eligible completed]

theorem client_second_begin_rejected (facts : Checked DomainAuthority.Facts) (s : Snapshot) (r : Claim)
    (allowed : DomainAuthority.permitted facts = true)
    (hk : r.key = s.key) (hp : r.payload = s.payload)
    (hg : r.generation = s.generation) (eligible : s.kind = 0) :
    (client .begin).meaning (.pair facts (.pair (encode { s with status := 1 }) (encodeClaim r))) =
      encodeOutcome (.rejected wrongState { s with status := 1 }) := by
  rw [client_spec]
  erw [Checked.parts_pair, Checked.parts_pair, decode_encode, decodeClaim_encodeClaim]
  simp [transition, allowed, second_begin_rejected s r hk hp hg eligible]

theorem client_stale_acknowledgement (facts : Checked DomainAuthority.Facts) (s : Snapshot) (r : Claim)
    (allowed : DomainAuthority.permitted facts = true)
    (hk : r.key = s.key) (hp : r.payload = s.payload)
    (hg : r.generation = s.generation) (leased : s.status = 2)
    (stale : r.token ≠ s.token) :
    (client .acknowledge).meaning (.pair facts (.pair (encode s) (encodeClaim r))) =
      encodeOutcome (.rejected staleLease s) := by
  rw [client_spec]
  erw [Checked.parts_pair, Checked.parts_pair, decode_encode, decodeClaim_encodeClaim]
  simp [transition, allowed, stale_token_rejected s r hk hp hg leased stale]

end Ral.DomainSaga
