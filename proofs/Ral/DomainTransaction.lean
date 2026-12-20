import Ral.TransactionData

namespace Ral.DomainTransaction
open PureTerm Library TransactionData
set_option backward.isDefEq.respectTransparency.types false
attribute [local simp] Checked.parts_pair
local notation "lookup" => TransactionData.lookup
local notation "insert" => TransactionData.insert

theorem checked_left_eq {a b : Ty} (x y : Checked a) :
    Checked.left (b := b) x = Checked.left y ↔ x = y := by
  constructor
  · intro h
    have branches := congrArg Checked.branch h
    simpa only [Checked.branch_left, Sum.inl.injEq] using branches
  · intro h; cases h; rfl

theorem checked_right_eq {a b : Ty} (x y : Checked b) :
    Checked.right (a := a) x = Checked.right y ↔ x = y := by
  constructor
  · intro h
    have branches := congrArg Checked.branch h
    simpa only [Checked.branch_right, Sum.inr.injEq] using branches
  · intro h; cases h; rfl

theorem checked_left_ne_right {a b : Ty} (x : Checked a) (y : Checked b) :
    Checked.left x ≠ Checked.right y := by
  intro h
  have branches := congrArg Checked.branch h
  rw [Checked.branch_left, Checked.branch_right] at branches
  cases branches

theorem checked_right_ne_left {a b : Ty} (x : Checked b) (y : Checked a) :
    Checked.right x ≠ Checked.left y := fun h => checked_left_ne_right y x h.symm

attribute [local simp] checked_left_eq checked_right_eq checked_left_ne_right checked_right_ne_left
attribute [local simp] Checked.branch_left Checked.branch_right

theorem sequence_cons_values (head : Checked item) (tail : Checked (.list item)) :
    sequenceValues (cons head tail) = head :: sequenceValues tail := rfl

/-- The historical baseline and actual runtime have distinct lookup policies.
The runtime outer inbox wrapper also records a missing inbox on keyed replay. -/
inductive Policy where
  | keyedFirst | inboxFirst
  deriving DecidableEq, Repr

def stateT (x : PureTerm context (State state)) := first (second x)
def keyedT (x : PureTerm context (State state)) := first (second (second x))
def inboxT (x : PureTerm context (State state)) := first (second (second (second x)))
def outboxT (x : PureTerm context (State state)) := first (second (second (second (second x))))
def auditsT (x : PureTerm context (State state)) := second (second (second (second (second x))))
def identityT (r : PureTerm context Request) := second (second (second (second r)))
def keyT (r : PureTerm context Request) := first (second (second r))
def eventT (r : PureTerm context Request) := first (second (second (second r)))
def outboxIdT (r : PureTerm context Request) := second (second (second (first (identityT r))))

def refusal (reason : Checked (Result state)) : PureFunction (Input state) (Output state) :=
  (pair (first (ref .zero)) (literal reason)).toFunction

def discardRefusal (reason : Checked (Result state)) :
    PureFunction (.product (Input state) item) (Output state) :=
  (call (refusal reason) (first (ref .zero))).toFunction

/-- Runtime inbox registration on keyed replay changes only the inbox. -/
def recordInbox (old : Checked (State state)) (r : Checked Request) (value : Checked state) : Checked (State state) :=
  .pair old.parts.1 (.pair (businessState old) (.pair (keyed old)
    (.pair (insert (inbox old) (event r) (.pair (identity r) value))
      (.pair (outbox old) (audits old)))))

def historical (register : Bool) (x : Checked (Input state)) (old : Checked (Receipt state)) : Checked (Output state) :=
  if requestIdentity old.parts.1 = requestIdentity (identity x.parts.2) then
    .pair (if register then recordInbox x.parts.1 x.parts.2 old.parts.2 else x.parts.1) (replay old.parts.2)
  else .pair x.parts.1 conflict

def historicalSuccess (register : Bool) : PureFunction (.product (Input state) (Receipt state)) (Output state) :=
  let x : PureTerm [.product (Input state) (Receipt state)] (Input state) := first (ref .zero)
  let old := first x
  let r := second x
  let value := second (second (ref .zero))
  let next := if register then
    pair (first old) (pair (stateT old) (pair (keyedT old)
      (pair (sequenceCons (pair (eventT r) (pair (identityT r) value)) (inboxT old))
        (pair (outboxT old) (auditsT old))))) else old
  (pair next (left (right value))).toFunction

def historicalMatch : PureFunction (.product (Input state) (Receipt state)) .boolean :=
  (call replayCompare
    (pair (first (second (ref .zero))) (identityT (second (first (ref .zero)))))).toFunction

def historicalFunction (register : Bool) : PureFunction (.product (Input state) (Receipt state)) (Output state) :=
  choose historicalMatch (historicalSuccess register) (discardRefusal conflict)

set_option backward.isDefEq.respectTransparency.types false in
theorem historicalFunction_spec (register : Bool) (x : Checked (Input state)) (old : Checked (Receipt state)) :
    (historicalFunction register).meaning (.pair x old) = historical register x old := by
  rw [historicalFunction, choose_spec]
  simp only [historicalMatch, toFunction_meaning, call_value, pair_value, first_value,
    second_value, ref_value, Environment.cons, Checked.parts_pair, identityT,
    replayCompare_spec, DomainAuthority.truth_boolean, decide_eq_true_eq]
  by_cases same : requestIdentity old.parts.1 = requestIdentity (identity x.parts.2)
  all_goals simp only [identity] at same
  · cases register <;> simp [historical, same, historicalSuccess, recordInbox,
      toFunction_meaning, pair_value, first_value, second_value, ref_value, Environment.cons,
      stateT, keyedT, inboxT, outboxT, auditsT, identityT, eventT, sequenceCons_value,
      businessState, keyed, inbox, outbox, audits, identity, event, TransactionData.insert, cons,
      left_value, right_value, replay, BinaryNatural.encode_value]
  · simp [historical, same, identity, discardRefusal, refusal, toFunction_meaning,
      call_value, pair_value, first_value, second_value, literal_value, ref_value, Environment.cons]

/-- Construct all components from the same old packet and accepted callback. -/
def finish : PureFunction (.product (Input state) state) (Output state) :=
  let x : PureTerm [.product (Input state) state] (Input state) := first (ref .zero)
  let old := first x
  let r := second x
  let next := second (ref .zero)
  let receipt := pair (identityT r) next
  (pair
    (pair (first old) (pair next
      (pair (sequenceCons (pair (keyT r) receipt) (keyedT old))
        (pair (sequenceCons (pair (eventT r) receipt) (inboxT old))
          (pair (sequenceCons (pair (outboxIdT r) receipt) (outboxT old))
            (sequenceCons (pair (identityT r) (pair (stateT old) next)) (auditsT old)))))))
    (left (left next))).toFunction

set_option backward.isDefEq.respectTransparency.types false in
theorem finish_spec (x : Checked (Input state)) (next : Checked state) :
    finish.meaning (.pair x next) = .pair (commit x.parts.1 x.parts.2 next) (fresh next) := by
  simp [finish, toFunction_meaning, pair_value, first_value, second_value, ref_value,
    Environment.cons, stateT, keyedT, inboxT, outboxT, auditsT, identityT, keyT, eventT,
    outboxIdT, sequenceCons_value, left_value, commit, TransactionData.insert, cons, fresh, businessState,
    keyed, inbox, outbox, audits, key, event, outboxId, identity, BinaryNatural.encode_value]

def invoke (business : Business state) : PureFunction (Input state) (.option state) :=
  (call business (pair (stateT (first (ref .zero))) (identityT (second (ref .zero))))).toFunction

def businessStep (business : Business state) (x : Checked (Input state)) : Option (Checked state) :=
  optionValue (business.meaning (.pair (businessState x.parts.1) (identity x.parts.2)))

def businessModel (business : Business state) (x : Checked (Input state)) : Checked (Output state) :=
  match businessStep business x with
  | none => .pair x.parts.1 rejected
  | some next => .pair (commit x.parts.1 x.parts.2 next) (fresh next)

def runBusiness (business : Business state) : PureFunction (Input state) (Output state) :=
  select (invoke business) (refusal rejected) finish

theorem runBusiness_spec (business : Business state) (x : Checked (Input state)) :
    (runBusiness business).meaning x = businessModel business x := by
  rw [runBusiness, select_spec]
  change (match businessStep business x with
    | none => (refusal rejected).meaning x
    | some next => finish.meaning (.pair x next)) = _
  cases accepted : businessStep business x <;>
    simp [businessModel, accepted, finish_spec, refusal, toFunction_meaning, pair_value,
      first_value, ref_value, literal_value, Environment.cons]

inductive TableName where
  | keyed | inbox | outbox
  deriving DecidableEq, Repr

def table (name : TableName) (old : Checked (State state)) : Checked (Table (Receipt state)) :=
  match name with
  | .keyed => keyed old
  | .inbox => inbox old
  | .outbox => outbox old

def tableKey (name : TableName) (r : Checked Request) : Nat :=
  match name with
  | .keyed => key r
  | .inbox => event r
  | .outbox => outboxId r

def find (name : TableName) : PureFunction (Input state) (.option (Receipt state)) :=
  let old : PureTerm [Input state] (State state) := first (ref .zero)
  let r := second (ref .zero)
  let storage := match name with
    | .keyed => keyedT old
    | .inbox => inboxT old
    | .outbox => outboxT old
  let k := match name with
    | .keyed => keyT r
    | .inbox => eventT r
    | .outbox => outboxIdT r
  (call (tableLookup (Receipt state)) (pair k storage)).toFunction

theorem find_spec (name : TableName) (x : Checked (Input state)) :
    optionValue ((find name).meaning x) = lookup (table name x.parts.1) (tableKey name x.parts.2) := by
  cases name <;>
    simp only [find, toFunction_meaning, call_value, pair_value, first_value, second_value,
      ref_value, Environment.cons, keyedT, inboxT, outboxT, keyT, eventT, outboxIdT, identityT,
      lookup_checked, optionValue_optional, table, tableKey, keyed, inbox, outbox, key, event, outboxId, identity]

def freshModel (business : Business state) (x : Checked (Input state)) : Checked (Output state) :=
  match lookup (outbox x.parts.1) (outboxId x.parts.2) with
  | some _ => .pair x.parts.1 rejected
  | none => businessModel business x

def runFresh (business : Business state) : PureFunction (Input state) (Output state) :=
  select (find .outbox) (runBusiness business) (discardRefusal rejected)

theorem runFresh_spec (business : Business state) (x : Checked (Input state)) :
    (runFresh business).meaning x = freshModel business x := by
  rw [runFresh, select_spec, find_spec]
  cases found : lookup (outbox x.parts.1) (outboxId x.parts.2) <;>
    simp [table, tableKey, freshModel, found, runBusiness_spec, discardRefusal,
      refusal, toFunction_meaning, call_value, pair_value, first_value, ref_value,
      literal_value, Environment.cons]

def ordinaryFind : PureFunction (Input state) (.option .unit) :=
  (call (tableLookup .unit) (pair (keyT (second (ref .zero)))
    (second (first (first (ref .zero)))))).toFunction

theorem ordinaryFind_spec (x : Checked (Input state)) :
    optionValue (ordinaryFind.meaning x) = lookup (ordinary x.parts.1) (key x.parts.2) := by
  simp only [ordinaryFind, toFunction_meaning, call_value, pair_value, first_value,
    second_value, ref_value, Environment.cons, keyT, lookup_checked, optionValue_optional]
  rfl

def namespaceModel (continuation : Checked (Input state) → Checked (Output state))
    (x : Checked (Input state)) : Checked (Output state) :=
  match lookup (ordinary x.parts.1) (key x.parts.2) with
  | none => continuation x
  | some _ => .pair x.parts.1 conflict

def namespaceGuard (continuation : PureFunction (Input state) (Output state)) :=
  select ordinaryFind continuation (discardRefusal conflict)

theorem namespaceGuard_spec (continuation : PureFunction (Input state) (Output state))
    (x : Checked (Input state)) :
    (namespaceGuard continuation).meaning x = namespaceModel continuation.meaning x := by
  rw [namespaceGuard, select_spec, ordinaryFind_spec]
  cases found : lookup (ordinary x.parts.1) (key x.parts.2) <;>
    simp only [namespaceModel, found, discardRefusal, refusal, toFunction_meaning,
      call_value, pair_value, first_value, ref_value, literal_value, Environment.cons, Checked.parts_pair]

def dispatchModel (name : TableName) (register : Bool)
    (continuation : Checked (Input state) → Checked (Output state)) (x : Checked (Input state)) : Checked (Output state) :=
  match lookup (table name x.parts.1) (tableKey name x.parts.2) with
  | none => continuation x
  | some old => historical register x old

def dispatch (name : TableName) (register : Bool)
    (continuation : PureFunction (Input state) (Output state)) : PureFunction (Input state) (Output state) :=
  select (find name) continuation (historicalFunction register)

theorem dispatch_spec (name : TableName) (register : Bool)
    (continuation : PureFunction (Input state) (Output state)) (x : Checked (Input state)) :
    (dispatch name register continuation).meaning x = dispatchModel name register continuation.meaning x := by
  rw [dispatch, select_spec, find_spec]
  cases found : lookup (table name x.parts.1) (tableKey name x.parts.2) <;>
    simp only [dispatchModel, found, historicalFunction_spec]

def coreModel (policy : Policy) (business : Business state) (x : Checked (Input state)) : Checked (Output state) :=
  match policy with
  | .keyedFirst => dispatchModel .keyed false
      (namespaceModel (dispatchModel .inbox false (freshModel business))) x
  | .inboxFirst => dispatchModel .inbox false
      (dispatchModel .keyed true (namespaceModel (freshModel business))) x

def core (policy : Policy) (business : Business state) : PureFunction (Input state) (Output state) :=
  match policy with
  | .keyedFirst => dispatch .keyed false (namespaceGuard (dispatch .inbox false (runFresh business)))
  | .inboxFirst => dispatch .inbox false (dispatch .keyed true (namespaceGuard (runFresh business)))

theorem core_spec (policy : Policy) (business : Business state) (x : Checked (Input state)) :
    (core policy business).meaning x = coreModel policy business x := by
  have freshLaw : (runFresh business).meaning = freshModel business :=
    funext (runFresh_spec business)
  have dispatchLaw (name : TableName) (register : Bool)
      (f : PureFunction (Input state) (Output state)) :
      (dispatch name register f).meaning = dispatchModel name register f.meaning :=
    funext (dispatch_spec name register f)
  have namespaceLaw (f : PureFunction (Input state) (Output state)) :
      (namespaceGuard f).meaning = namespaceModel f.meaning :=
    funext (namespaceGuard_spec f)
  cases policy <;> unfold core coreModel
  · rw [dispatch_spec, namespaceLaw, dispatchLaw, freshLaw]
  · rw [dispatch_spec, dispatchLaw, namespaceLaw, freshLaw]

/-- Current source provenance is checked before any historical result is
selected. The producer must match the live principal and physical aliases
are refused. Complete ordered snapshot acquisition remains an adapter premise. -/
def authority : PureFunction (Input state) .boolean :=
  let r : PureTerm [Input state] Request := second (ref .zero)
  let id := identityT r
  let sources := first (second id)
  let producer := first (second (second id))
  let facts := first r
  let principal := first (first (first (second facts)))
  let distinct : PureTerm [Input state] .boolean :=
    cases (call BinaryNatural.equal (pair (first sources) (second sources)))
      (literal (boolean false)) (literal (boolean true))
  (DomainAuthority.both
    (DomainAuthority.both
      (call BinaryNatural.equal (pair (keyT r) (first (second (first id)))))
      (call BinaryNatural.equal (pair (eventT r) (first (second (second (first id)))))))
    (DomainAuthority.both (call DomainAuthority.authority facts)
    (DomainAuthority.both
      (call equal (pair (call (length DomainAuthority.Row) (second (second (second facts))))
        (literal (.nat 2))))
      (DomainAuthority.both (call DomainAuthority.identityMatch (pair producer principal)) distinct)))).toFunction

def authorized (x : Checked (Input state)) : Bool :=
  let id := identity x.parts.2
  ((key x.parts.2 == BinaryNatural.value id.parts.1.parts.2.parts.1) &&
    (event x.parts.2 == BinaryNatural.value id.parts.1.parts.2.parts.2.parts.1)) &&
  (DomainAuthority.permitted x.parts.2.parts.1 &&
    (((sequenceValues x.parts.2.parts.1.parts.2.parts.2.parts.2).length == 2) &&
      (DomainAuthority.identitiesMatch (.pair id.parts.2.parts.2.parts.1
        x.parts.2.parts.1.parts.2.parts.1.parts.1.parts.1) &&
        !(BinaryNatural.value id.parts.2.parts.1.parts.1 == BinaryNatural.value id.parts.2.parts.1.parts.2))))

set_option backward.isDefEq.respectTransparency.types false in
theorem authority_spec (x : Checked (Input state)) :
    authority.meaning x = boolean (authorized x) := by
  simp only [authority, toFunction_meaning, DomainAuthority.both_value, call_value,
    pair_value, first_value, second_value, ref_value, Environment.cons, identityT, keyT, eventT,
    DomainAuthority.authority_spec, DomainAuthority.identityMatch_spec,
    DomainAuthority.truth_boolean, cases_value, DomainAuthority.nat_equal_spec,
    DomainAuthority.length_checked_spec, literal_value, Checked.asNat_nat, BinaryNatural.equal_values]
  cases h : (BinaryNatural.value (identity x.parts.2).parts.2.parts.1.parts.1 ==
    BinaryNatural.value (identity x.parts.2).parts.2.parts.1.parts.2) <;>
    simp only [identity] at h <;>
    simp [authorized, identity, key, event, h, boolean, DomainAuthority.truth]

def generationGuard : PureFunction (Input state) .boolean :=
  (call equal (pair (first (first (first (ref .zero))))
    (first (second (second (ref .zero)))))).toFunction

def currentGeneration (x : Checked (Input state)) : Bool :=
  (generation x.parts.1).asNat == x.parts.2.parts.2.parts.1.asNat

theorem generationGuard_spec (x : Checked (Input state)) :
    generationGuard.meaning x = boolean (currentGeneration x) := by
  simp only [generationGuard, toFunction_meaning, call_value, pair_value, first_value,
    second_value, ref_value, Environment.cons, DomainAuthority.nat_equal_spec,
    currentGeneration, generation]

def model (policy : Policy) (business : Business state) (x : Checked (Input state)) : Checked (Output state) :=
  if authorized x then
    if currentGeneration x then coreModel policy business x else .pair x.parts.1 stale
  else .pair x.parts.1 denied

def prepare (policy : Policy) (business : Business state) : PureFunction (Input state) (Output state) :=
  choose authority (choose generationGuard (core policy business) (refusal stale)) (refusal denied)

theorem prepare_spec (policy : Policy) (business : Business state) (x : Checked (Input state)) :
    (prepare policy business).meaning x = model policy business x := by
  simp only [prepare, choose_spec, authority_spec, generationGuard_spec,
    DomainAuthority.truth_boolean, core_spec, model]
  rfl

/-- The optional collector is deliberately outside the business decision. -/
def observed (policy : Policy) (business : Business state) (x : Checked (Input state))
    (_collectorAvailable : Bool) := model policy business x

theorem collector_independence (policy : Policy) (business : Business state) (x : Checked (Input state)) :
    observed policy business x true = observed policy business x false := rfl

theorem authority_denial (policy : Policy) (business : Business state) (x : Checked (Input state))
    (noAuthority : authorized x = false) :
    (prepare policy business).meaning x = .pair x.parts.1 denied := by
  simp [prepare_spec, model, noAuthority]

theorem stale_generation (policy : Policy) (business : Business state) (x : Checked (Input state))
    (allowed : authorized x = true) (old : currentGeneration x = false) :
    (prepare policy business).meaning x = .pair x.parts.1 stale := by
  simp [prepare_spec, model, allowed, old]

theorem keyed_precedence (business : Business state) (x : Checked (Input state))
    (allowed : authorized x = true) (current : currentGeneration x = true)
    (receipt : Checked (Receipt state)) (stored : lookup (keyed x.parts.1) (key x.parts.2) = some receipt) :
    (prepare .keyedFirst business).meaning x = historical false x receipt := by
  simp [prepare_spec, model, allowed, current, coreModel, dispatchModel, table, tableKey, stored]

theorem inbox_precedence (business : Business state) (x : Checked (Input state))
    (allowed : authorized x = true) (current : currentGeneration x = true)
    (receipt : Checked (Receipt state)) (stored : lookup (inbox x.parts.1) (event x.parts.2) = some receipt) :
    (prepare .inboxFirst business).meaning x = historical false x receipt := by
  simp [prepare_spec, model, allowed, current, coreModel, dispatchModel, table, tableKey, stored]

theorem fresh_publication (policy : Policy) (business : Business state) (x : Checked (Input state))
    (allowed : authorized x = true) (current : currentGeneration x = true)
    (newKey : lookup (keyed x.parts.1) (key x.parts.2) = none)
    (newInbox : lookup (inbox x.parts.1) (event x.parts.2) = none)
    (ordinaryFree : lookup (ordinary x.parts.1) (key x.parts.2) = none)
    (newOutbox : lookup (outbox x.parts.1) (outboxId x.parts.2) = none)
    (next : Checked state) (accepted : businessStep business x = some next) :
    (prepare policy business).meaning x = .pair (commit x.parts.1 x.parts.2 next) (fresh next) := by
  cases policy <;> simp [prepare_spec, model, allowed, current, coreModel, dispatchModel,
    namespaceModel, table, tableKey, newKey, newInbox, ordinaryFree, freshModel, newOutbox,
    businessModel, accepted]

theorem production_keyed_replay_registers_inbox (business : Business state) (x : Checked (Input state))
    (allowed : authorized x = true) (current : currentGeneration x = true)
    (newInbox : lookup (inbox x.parts.1) (event x.parts.2) = none)
    (value : Checked state)
    (stored : lookup (keyed x.parts.1) (key x.parts.2) = some (.pair (identity x.parts.2) value)) :
    (prepare .inboxFirst business).meaning x =
      .pair (recordInbox x.parts.1 x.parts.2 value) (replay value) := by
  simp [prepare_spec, model, allowed, current, coreModel, dispatchModel, table, tableKey,
    newInbox, stored, historical]

theorem registration_only_inbox (old : Checked (State state)) (r : Checked Request) (value : Checked state) :
    businessState (recordInbox old r value) = businessState old ∧
    keyed (recordInbox old r value) = keyed old ∧ outbox (recordInbox old r value) = outbox old ∧
    audits (recordInbox old r value) = audits old ∧
    lookup (inbox (recordInbox old r value)) (event r) = some (.pair (identity r) value) := by
  simp [recordInbox, businessState, keyed, outbox, audits, inbox, lookup_insert]

theorem fresh_retry_no_second_effect (policy : Policy) (business : Business state)
    (old : Checked (State state)) (r : Checked Request) (next : Checked state)
    (allowed : authorized (.pair (commit old r next) r) = true)
    (current : currentGeneration (.pair (commit old r next) r) = true) :
    (prepare policy business).meaning (.pair (commit old r next) r) =
      .pair (commit old r next) (replay next) := by
  rw [prepare_spec]
  simp only [model, allowed, current, ↓reduceIte]
  have atKey := (commit_components old r next).2.1
  have atInbox := (commit_components old r next).2.2.1
  cases policy <;>
    simp only [coreModel, dispatchModel, table, tableKey, Checked.parts_pair, atKey, atInbox]
  all_goals simp [historical]

/-- Original source Money = Int[0,1000000], not a toy capacity. All represented
values are binary naturals; negative source encodings are rejected by the
source adapter. Both old rows and arguments are range checked here. -/
def moneyLimit : Nat := 1000000
def signedLimit : Nat := 9223372036854775807

def amount (id : Checked Identity) : Checked BinaryNatural.type := id.parts.2.parts.2.parts.2.parts.1

def transferAllowed (x : Checked (.product Balances Identity)) : Bool :=
  let a := BinaryNatural.value (amount x.parts.2)
  let f := BinaryNatural.value x.parts.1.parts.1
  let t := BinaryNatural.value x.parts.1.parts.2
  decide (1 ≤ a) && (decide (a ≤ moneyLimit) &&
    (decide (f ≤ moneyLimit) && (decide (t ≤ moneyLimit) &&
      (decide (a ≤ f) && decide (t + a ≤ moneyLimit)))))

def transferGuard : PureFunction (.product Balances Identity) .boolean :=
  let x : PureTerm [.product Balances Identity] (.product Balances Identity) := ref .zero
  let a := first (second (second (second (second x))))
  let f := first (first x)
  let t := second (first x)
  let le (l r : PureTerm [.product Balances Identity] BinaryNatural.type) :=
    call BinaryNatural.lessEqual (pair l r)
  let limit := literal (BinaryNatural.encode moneyLimit)
  (DomainAuthority.both (le (literal (BinaryNatural.encode 1)) a)
    (DomainAuthority.both (le a limit) (DomainAuthority.both (le f limit)
      (DomainAuthority.both (le t limit) (DomainAuthority.both (le a f)
        (le (call BinaryNaturalAdd.add (pair t a)) limit)))))).toFunction

theorem transferGuard_spec (x : Checked (.product Balances Identity)) :
    transferGuard.meaning x = boolean (transferAllowed x) := by
  simp only [transferGuard, toFunction_meaning, DomainAuthority.both_value, call_value,
    pair_value, first_value, second_value, literal_value, ref_value, Environment.cons,
    BinaryNatural.lessEqual_checked, BinaryNaturalAdd.add_checked, BinaryNatural.value_encode,
    DomainAuthority.truth_boolean, transferAllowed, amount] <;> rfl

def transferNext (x : Checked (.product Balances Identity)) : Checked Balances :=
  .pair (BinaryNatural.encode (BinaryNatural.value x.parts.1.parts.1 - BinaryNatural.value (amount x.parts.2)))
    (BinaryNatural.encode (BinaryNatural.value x.parts.1.parts.2 + BinaryNatural.value (amount x.parts.2)))

def transferEffect : PureFunction (.product Balances Identity) (.option Balances) :=
  let x : PureTerm [.product Balances Identity] (.product Balances Identity) := ref .zero
  let a := first (second (second (second (second x))))
  (right (pair (call BinaryNaturalSubtract.subtract (pair (first (first x)) a))
    (call BinaryNaturalAdd.add (pair (second (first x)) a)))).toFunction

def transfer : Business Balances := choose transferGuard transferEffect
  (PureTerm.literal (Checked.left (b := Balances) .unit)).toFunction

theorem transfer_spec (x : Checked (.product Balances Identity)) :
    transfer.meaning x = Library.optional (if transferAllowed x then some (transferNext x) else none) := by
  rw [transfer, choose_spec, transferGuard_spec, DomainAuthority.truth_boolean]
  cases h : transferAllowed x <;>
    simp [transferEffect, transferNext, amount, toFunction_meaning, right_value,
      pair_value, call_value, first_value, second_value, ref_value, literal_value, Environment.cons,
      BinaryNaturalSubtract.subtract_checked, BinaryNaturalAdd.add_checked, Library.optional]

theorem transfer_conservation_and_ranges (x : Checked (.product Balances Identity))
    (accepted : transferAllowed x = true) :
    BinaryNatural.value (transferNext x).parts.1 + BinaryNatural.value (transferNext x).parts.2 =
      BinaryNatural.value x.parts.1.parts.1 + BinaryNatural.value x.parts.1.parts.2 ∧
    BinaryNatural.value (transferNext x).parts.1 ≤ moneyLimit ∧
    BinaryNatural.value (transferNext x).parts.2 ≤ moneyLimit ∧
    BinaryNatural.value (transferNext x).parts.1 ≤ signedLimit ∧
    BinaryNatural.value (transferNext x).parts.2 ≤ signedLimit := by
  simp only [transferAllowed, Bool.and_eq_true, decide_eq_true_eq] at accepted
  simp only [transferNext, Checked.parts_pair, BinaryNatural.value_encode]
  dsimp [moneyLimit, signedLimit] at *
  omega

/-- Callback contracts are public module laws, not a compiler name whitelist. -/
def transferDefinition : Module.Definition (Business Balances) := ⟨⟨"domain.transfer.binary", 1⟩, transfer⟩
def transferSpecification : Module.Specification (Business Balances) :=
  ⟨transferDefinition.identity, fun f => ∀ x, f.meaning x =
    Library.optional (if transferAllowed x then some (transferNext x) else none)⟩
theorem transferCertificate : Module.Certificate True transferSpecification transferDefinition :=
  ⟨fun _ => transfer_spec⟩
def transferClient : Business Balances :=
  (Module.importDefinition transferDefinition transferSpecification transferCertificate True.intro).val

/-- A reusable composition interface: a work acknowledgement may choose its
own packed business state and certified callback. Identity and receipt/audit
publication are supplied by this same implementation. -/
def specification (policy : Policy) (business : Business state) :
    Module.Specification (PureFunction (Input state) (Output state)) :=
  ⟨⟨match policy with | .keyedFirst => "domain.transaction.keyed-first" | .inboxFirst => "domain.transaction.inbox-first", 1⟩,
    fun f => ∀ x, f.meaning x = model policy business x⟩
def definition (policy : Policy) (business : Business state) :
    Module.Definition (PureFunction (Input state) (Output state)) :=
  ⟨(specification policy business).identity, prepare policy business⟩
theorem certificate (policy : Policy) (business : Business state) :
    Module.Certificate True (specification policy business) (definition policy business) :=
  ⟨fun _ => prepare_spec policy business⟩
def client (policy : Policy) (business : Business state) : PureFunction (Input state) (Output state) :=
  (Module.importDefinition (definition policy business) (specification policy business)
    (certificate policy business) True.intro).val

theorem client_spec (policy : Policy) (business : Business state) (x : Checked (Input state)) :
    (client policy business).meaning x = model policy business x :=
  Module.import_sound (definition policy business) (specification policy business) (certificate policy business) True.intro x

def baselineClient := client .keyedFirst transferClient
def combinedClient := client .inboxFirst transferClient

/-- Outcome-sensitive no-publication property, propagated through every actual
dispatch branch rather than assumed of the whole transaction. -/
def RefusalSafe (x : Checked (Input state)) (out : Checked (Output state)) : Prop :=
  (out.parts.2 = rejected ∨ out.parts.2 = conflict ∨ out.parts.2 = denied ∨ out.parts.2 = stale) →
    out.parts.1 = x.parts.1

theorem historical_refusal_safe (register : Bool) (x : Checked (Input state))
    (old : Checked (Receipt state)) : RefusalSafe x (historical register x old) := by
  unfold historical
  split
  · intro h
    rcases h with h | h | h | h <;> simp [replay, rejected, conflict, denied, stale] at h
  · intro _; rfl

theorem business_refusal_safe (business : Business state) (x : Checked (Input state)) :
    RefusalSafe x (businessModel business x) := by
  unfold businessModel
  split
  · intro _; rfl
  · intro h
    rcases h with h | h | h | h <;> simp [fresh, rejected, conflict, denied, stale] at h

theorem fresh_refusal_safe (business : Business state) (x : Checked (Input state)) :
    RefusalSafe x (freshModel business x) := by
  unfold freshModel
  split
  · intro _; rfl
  · exact business_refusal_safe business x

theorem namespace_refusal_safe (continuation : Checked (Input state) → Checked (Output state))
    (safe : ∀ x, RefusalSafe x (continuation x)) (x : Checked (Input state)) :
    RefusalSafe x (namespaceModel continuation x) := by
  unfold namespaceModel
  split
  · exact safe x
  · intro _; rfl

theorem dispatch_refusal_safe (name : TableName) (register : Bool)
    (continuation : Checked (Input state) → Checked (Output state))
    (safe : ∀ x, RefusalSafe x (continuation x)) (x : Checked (Input state)) :
    RefusalSafe x (dispatchModel name register continuation x) := by
  unfold dispatchModel
  split
  · exact safe x
  · exact historical_refusal_safe register x _

theorem core_refusal_safe (policy : Policy) (business : Business state) (x : Checked (Input state)) :
    RefusalSafe x (coreModel policy business x) := by
  cases policy
  · exact dispatch_refusal_safe _ _ _ (namespace_refusal_safe _
      (dispatch_refusal_safe _ _ _ (fresh_refusal_safe business))) x
  · exact dispatch_refusal_safe _ _ _ (dispatch_refusal_safe _ _ _
      (namespace_refusal_safe _ (fresh_refusal_safe business))) x

theorem refusal_no_identifier_consumption (policy : Policy) (business : Business state)
    (x : Checked (Input state)) :
    RefusalSafe x ((client policy business).meaning x) := by
  rw [client_spec]
  unfold model
  split
  · split
    · exact core_refusal_safe policy business x
    · intro _; rfl
  · intro _; rfl

/-- The policies coincide on fresh attempts, including all rejection cases. -/
theorem policies_agree_fresh (business : Business state) (x : Checked (Input state))
    (newKey : lookup (keyed x.parts.1) (key x.parts.2) = none)
    (newInbox : lookup (inbox x.parts.1) (event x.parts.2) = none)
    (ordinaryFree : lookup (ordinary x.parts.1) (key x.parts.2) = none) :
    (client .keyedFirst business).meaning x = (client .inboxFirst business).meaning x := by
  simp [client_spec, model, coreModel, dispatchModel, namespaceModel, table, tableKey,
    newKey, newInbox, ordinaryFree]

theorem policies_agree_recorded (business : Business state) (x : Checked (Input state))
    (receipt : Checked (Receipt state))
    (atKey : lookup (keyed x.parts.1) (key x.parts.2) = some receipt)
    (atInbox : lookup (inbox x.parts.1) (event x.parts.2) = some receipt) :
    (client .keyedFirst business).meaning x = (client .inboxFirst business).meaning x := by
  simp [client_spec, model, coreModel, dispatchModel, table, tableKey, atKey, atInbox]

/-- Immutable receipt provenance is compared before exposing the receipt.
Current source authority is recomputed on every read, including audit reads. -/
def discloseGuard (item : Ty) :
    PureFunction (.product (Input state) (.product Identity item)) .boolean :=
  (DomainAuthority.both (call authority (first (ref .zero)))
    (call provenanceCompare (pair (first (second (ref .zero)))
      (identityT (second (first (ref .zero))))))).toFunction

def disclose (item : Ty) :
    PureFunction (.product (Input state) (.product Identity item)) (.option (.product Identity item)) :=
  choose (discloseGuard item) (right (second (ref .zero))).toFunction
    (literal (Checked.left (b := .product Identity item) .unit)).toFunction

theorem disclose_spec (x : Checked (Input state)) (record : Checked (.product Identity item)) :
    (disclose item).meaning (.pair x record) =
      Library.optional (if authorized x && decide (provenanceIdentity record.parts.1 =
        provenanceIdentity (identity x.parts.2)) then some record else none) := by
  rw [disclose, choose_spec]
  simp only [discloseGuard, toFunction_meaning, DomainAuthority.both_value,
    call_value, pair_value, first_value, second_value, ref_value, Environment.cons,
    Checked.parts_pair, authority_spec, identityT, provenanceCompare_spec,
    DomainAuthority.truth_boolean, right_value, literal_value]
  have conditional (condition : Bool) :
      (if condition then Checked.right (a := .unit) record else .left .unit) =
        Library.optional (if condition then some record else none) := by
    cases condition <;> rfl
  exact conditional (authorized x && decide (provenanceIdentity record.parts.1 =
    provenanceIdentity (identity x.parts.2)))

theorem disclosure_denied (x : Checked (Input state)) (record : Checked (.product Identity item))
    (noAuthority : authorized x = false) :
    (disclose item).meaning (.pair x record) = .left .unit := by
  simp [disclose_spec, noAuthority, Library.optional]

def readOutbox : PureFunction (Input state) (.option (Receipt state)) :=
  choose authority
    (select (find .outbox) (literal (Checked.left (b := Receipt state) .unit)).toFunction
      (disclose state))
    (literal (Checked.left (b := Receipt state) .unit)).toFunction

theorem readOutbox_spec (x : Checked (Input state)) :
    readOutbox.meaning x =
      if authorized x then
        match lookup (outbox x.parts.1) (outboxId x.parts.2) with
        | none => .left .unit
        | some record => Library.optional
            (if decide (provenanceIdentity record.parts.1 =
              provenanceIdentity (identity x.parts.2)) then some record else none)
      else .left .unit := by
  rw [readOutbox, choose_spec, authority_spec, DomainAuthority.truth_boolean]
  cases allowed : authorized x with
  | false => rfl
  | true =>
    simp only [↓reduceIte, select_spec, find_spec, table, tableKey]
    cases lookup (outbox x.parts.1) (outboxId x.parts.2) <;>
      simp [disclose_spec, allowed, toFunction_meaning, literal_value]

theorem readOutbox_denied_before_lookup (x : Checked (Input state))
    (noAuthority : authorized x = false) : readOutbox.meaning x = .left .unit := by
  simp [readOutbox_spec, noAuthority]

abbrev readAudit := @disclose

/-- Reverse physical audit storage is projected to the original chronological
Observability list. This is exact list equality, not an audit counter. -/
def observable (old : Checked (State state)) : Observability.Store (Checked state) (Checked (Audit state)) :=
  ⟨businessState old, (sequenceValues (audits old)).reverse⟩

theorem observability_commit_bridge (old : Checked (State state)) (r : Checked Request)
    (next : Checked state) (collector : Bool) :
    Observability.execute
      (fun _ => some (next, .pair (identity r) (.pair (businessState old) next), next))
      (observable old) collector =
      (observable (commit old r next), .committed next) := by
  simp [Observability.execute, observable, commit, businessState, audits,
    sequence_cons_values, List.reverse_cons]

theorem observability_runtime_replay_bridge (old : Checked (State state)) (r : Checked Request)
    (value : Checked state) :
    Observability.historical (observable old) value =
      (observable (recordInbox old r value), .replay value) := rfl

theorem observability_baseline_replay_bridge (old : Checked (State state)) (value : Checked state) :
    Observability.historical (observable old) value = (observable old, .replay value) := rfl

/-- Complete finite-table abstraction into the unchanged original baseline.
A codec injective on requestIdentity (excluding producer provenance) is an
explicit bridge premise, never an equality shortcut in executable selection. -/
def abstractBalances (s : Checked Balances) : TransactionComposition.State :=
  ⟨BinaryNatural.value s.parts.1, BinaryNatural.value s.parts.2⟩

def abstractReceipt (encodeIdentity : Checked Identity → Nat) (r : Checked (Receipt Balances)) :
    TransactionComposition.Receipt := ⟨encodeIdentity r.parts.1, abstractBalances r.parts.2⟩

def abstractDurable (encodeIdentity : Checked Identity → Nat) (s : Checked (State Balances)) :
    TransactionComposition.Durable :=
  ⟨abstractBalances (businessState s),
    fun k => (lookup (keyed s) k).map (abstractReceipt encodeIdentity),
    fun k => (lookup (inbox s) k).map (abstractReceipt encodeIdentity),
    fun k => (lookup (outbox s) k).map (fun receipt => encodeIdentity receipt.parts.1)⟩

def NoDuplicates (s : Checked (State state)) : Prop :=
  ((tableValues (keyed s)).map Prod.fst).Nodup ∧
  ((tableValues (inbox s)).map Prod.fst).Nodup ∧
  ((tableValues (outbox s)).map Prod.fst).Nodup

private theorem mapped_insert {item : Ty} {result : Type} (storage : Checked (Table item))
    (key candidate : Nat) (value : Checked item) (project : Checked item → result) :
    Option.map project (lookup (insert storage key value) candidate) =
      if candidate = key then some (project value) else Option.map project (lookup storage candidate) := by
  rw [lookup_insert]
  by_cases same : candidate = key
  · subst candidate
    simp only [ite_true, Option.map_some]
  · have different : key ≠ candidate := Ne.symm same
    simp only [same, different, ↓reduceIte]

theorem abstract_commit (encodeIdentity : Checked Identity → Nat)
    (old : Checked (State Balances)) (r : Checked Request) (next : Checked Balances) :
    abstractDurable encodeIdentity (commit old r next) =
      { accounts := abstractBalances next
        keyed := fun k => if k = key r then some ⟨encodeIdentity (identity r), abstractBalances next⟩
          else (abstractDurable encodeIdentity old).keyed k
        inbox := fun k => if k = event r then some ⟨encodeIdentity (identity r), abstractBalances next⟩
          else (abstractDurable encodeIdentity old).inbox k
        outbox := fun k => if k = outboxId r then some (encodeIdentity (identity r))
          else (abstractDurable encodeIdentity old).outbox k } := by
  simp only [abstractDurable, commit, businessState, keyed, inbox, outbox, Checked.parts_pair]
  congr 1 <;> funext k <;> simp only [mapped_insert, abstractReceipt, Checked.parts_pair]

theorem original_fresh_bridge (encodeIdentity : Checked Identity → Nat)
    (x : Checked (Input Balances)) (collector : Bool)
    (_unique : NoDuplicates x.parts.1)
    (allowed : authorized x = true) (current : currentGeneration x = true)
    (newKey : lookup (keyed x.parts.1) (key x.parts.2) = none)
    (newInbox : lookup (inbox x.parts.1) (event x.parts.2) = none)
    (ordinaryFree : lookup (ordinary x.parts.1) (key x.parts.2) = none)
    (sameEvent : outboxId x.parts.2 = event x.parts.2)
    (newOutbox : lookup (outbox x.parts.1) (outboxId x.parts.2) = none)
    (accepted : transferAllowed (.pair (businessState x.parts.1) (identity x.parts.2)) = true) :
    let next := transferNext (.pair (businessState x.parts.1) (identity x.parts.2))
    (prepare .keyedFirst transfer).meaning x = .pair (commit x.parts.1 x.parts.2 next) (fresh next) ∧
    TransactionComposition.transfer (abstractDurable encodeIdentity x.parts.1)
      (key x.parts.2) (event x.parts.2) (encodeIdentity (identity x.parts.2))
      (BinaryNatural.value (amount (identity x.parts.2))) =
      (abstractDurable encodeIdentity (commit x.parts.1 x.parts.2 next), .committed (abstractBalances next)) ∧
    Observability.execute
      (fun _ => some (next, .pair (identity x.parts.2) (.pair (businessState x.parts.1) next), next))
      (observable x.parts.1) collector =
      (observable (commit x.parts.1 x.parts.2 next), .committed next) := by
  dsimp only
  refine ⟨fresh_publication _ _ _ allowed current newKey newInbox ordinaryFree newOutbox _ ?_, ?_,
    observability_commit_bridge _ _ _ _⟩
  · simp [businessStep, transfer_spec, accepted, optionValue_optional]
  · have bounds := accepted
    simp only [transferAllowed, Checked.parts_pair, Bool.and_eq_true, decide_eq_true_eq] at bounds
    have positive : 0 < BinaryNatural.value (amount (identity x.parts.2)) := by omega
    rw [sameEvent] at newOutbox
    rw [abstract_commit]
    simp [TransactionComposition.transfer, abstractDurable, newKey, newInbox, newOutbox, sameEvent,
      abstractBalances, transferNext, positive, bounds.2.2.2.2.1, BinaryNatural.value_encode]

/-- History cases retain all amounts, including zero, unfunded amounts and
occupied outbox IDs; source range restrictions are not imposed on replay. -/
theorem original_keyed_history_bridge (encodeIdentity : Checked Identity → Nat)
    (codec : ∀ a b, encodeIdentity a = encodeIdentity b ↔ requestIdentity a = requestIdentity b)
    (x : Checked (Input Balances)) (receipt : Checked (Receipt Balances))
    (_unique : NoDuplicates x.parts.1)
    (stored : lookup (keyed x.parts.1) (key x.parts.2) = some receipt) :
    TransactionComposition.transfer (abstractDurable encodeIdentity x.parts.1)
      (key x.parts.2) (event x.parts.2) (encodeIdentity (identity x.parts.2))
      (BinaryNatural.value (amount (identity x.parts.2))) =
      (abstractDurable encodeIdentity x.parts.1,
        if requestIdentity receipt.parts.1 = requestIdentity (identity x.parts.2)
          then .replay (abstractBalances receipt.parts.2) else .conflict) := by
  have same := codec receipt.parts.1 (identity x.parts.2)
  by_cases sameRequest : requestIdentity receipt.parts.1 = requestIdentity (identity x.parts.2) <;>
    simp [TransactionComposition.transfer, abstractDurable, stored, abstractReceipt, same, sameRequest]

theorem original_inbox_history_bridge (encodeIdentity : Checked Identity → Nat)
    (codec : ∀ a b, encodeIdentity a = encodeIdentity b ↔ requestIdentity a = requestIdentity b)
    (x : Checked (Input Balances)) (receipt : Checked (Receipt Balances))
    (_unique : NoDuplicates x.parts.1)
    (newKey : lookup (keyed x.parts.1) (key x.parts.2) = none)
    (stored : lookup (inbox x.parts.1) (event x.parts.2) = some receipt) :
    TransactionComposition.transfer (abstractDurable encodeIdentity x.parts.1)
      (key x.parts.2) (event x.parts.2) (encodeIdentity (identity x.parts.2))
      (BinaryNatural.value (amount (identity x.parts.2))) =
      (abstractDurable encodeIdentity x.parts.1,
        if requestIdentity receipt.parts.1 = requestIdentity (identity x.parts.2)
          then .replay (abstractBalances receipt.parts.2) else .conflict) := by
  have same := codec receipt.parts.1 (identity x.parts.2)
  by_cases sameRequest : requestIdentity receipt.parts.1 = requestIdentity (identity x.parts.2) <;>
    simp [TransactionComposition.transfer, abstractDurable, newKey, stored, abstractReceipt, same, sameRequest]

theorem original_rejection_bridge (encodeIdentity : Checked Identity → Nat)
    (x : Checked (Input Balances))
    (newKey : lookup (keyed x.parts.1) (key x.parts.2) = none)
    (newInbox : lookup (inbox x.parts.1) (event x.parts.2) = none)
    (notAllowed : ¬ (0 < BinaryNatural.value (amount (identity x.parts.2)) ∧
      BinaryNatural.value (amount (identity x.parts.2)) ≤ BinaryNatural.value (businessState x.parts.1).parts.1 ∧
      lookup (outbox x.parts.1) (event x.parts.2) = none)) :
    TransactionComposition.transfer (abstractDurable encodeIdentity x.parts.1)
      (key x.parts.2) (event x.parts.2) (encodeIdentity (identity x.parts.2))
      (BinaryNatural.value (amount (identity x.parts.2))) =
        (abstractDurable encodeIdentity x.parts.1, .rejected) := by
  simp only [TransactionComposition.transfer, abstractDurable, newKey, newInbox, Option.map_none]
  have absent : (lookup (outbox x.parts.1) (event x.parts.2)).map
      (fun receipt => encodeIdentity receipt.parts.1) = none ↔
      lookup (outbox x.parts.1) (event x.parts.2) = none := by
    cases lookup (outbox x.parts.1) (event x.parts.2) <;> simp
  simp only [abstractBalances, absent]
  simp [notAllowed]

/-- First-match finite tables preserve every old receipt when insertion is
restricted to an absent key. This does not assume an arbitrary host DB writer
obeys the protocol. -/
theorem insert_preserves (storage : Checked (Table item)) (newKey observed : Nat)
    (newValue oldValue : Checked item) (absent : lookup storage newKey = none)
    (stored : lookup storage observed = some oldValue) :
    lookup (insert storage newKey newValue) observed = some oldValue := by
  have distinct : newKey ≠ observed := by
    intro equal
    rw [equal, stored] at absent
    cases absent
  simp [lookup_insert, distinct, stored]

def RecordsPreserved (x : Checked (Input state)) (out : Checked (Output state)) : Prop :=
  ∀ k old, lookup (keyed x.parts.1) k = some old →
    lookup (keyed out.parts.1) k = some old

theorem historical_records (register : Bool) (x : Checked (Input state))
    (receipt : Checked (Receipt state)) : RecordsPreserved x (historical register x receipt) := by
  unfold historical
  split
  · cases register <;> intro k old h <;> exact h
  · intro k old h; exact h

theorem fresh_records (business : Business state) (x : Checked (Input state))
    (absent : lookup (keyed x.parts.1) (key x.parts.2) = none) :
    RecordsPreserved x (freshModel business x) := by
  unfold freshModel
  split
  · intro k old h; exact h
  · unfold businessModel
    split
    · intro k old h; exact h
    · intro k old h
      exact insert_preserves _ _ _ _ _ absent h

theorem core_records (policy : Policy) (business : Business state) (x : Checked (Input state)) :
    RecordsPreserved x (coreModel policy business x) := by
  cases policy with
  | keyedFirst =>
    simp only [coreModel, dispatchModel, table, tableKey]
    cases hk : lookup (keyed x.parts.1) (key x.parts.2) with
    | some receipt => exact historical_records false x receipt
    | none =>
      unfold namespaceModel
      cases lookup (ordinary x.parts.1) (key x.parts.2) with
      | some value => intro k old h; exact h
      | none =>
        simp only [dispatchModel, table, tableKey]
        cases lookup (inbox x.parts.1) (event x.parts.2) with
        | some receipt => exact historical_records false x receipt
        | none => exact fresh_records business x hk
  | inboxFirst =>
    simp only [coreModel, dispatchModel, table, tableKey]
    cases lookup (inbox x.parts.1) (event x.parts.2) with
    | some receipt => exact historical_records false x receipt
    | none =>
      cases hk : lookup (keyed x.parts.1) (key x.parts.2) with
      | some receipt => exact historical_records true x receipt
      | none =>
        unfold namespaceModel
        cases lookup (ordinary x.parts.1) (key x.parts.2) with
        | some value => intro k old h; exact h
        | none => exact fresh_records business x hk

theorem model_records (policy : Policy) (business : Business state) (x : Checked (Input state)) :
    RecordsPreserved x (model policy business x) := by
  unfold model
  split
  · split
    · exact core_records policy business x
    · intro k old h; exact h
  · intro k old h; exact h

theorem historical_not_fresh (register : Bool) (x : Checked (Input state))
    (receipt : Checked (Receipt state)) (next : Checked state) :
    (historical register x receipt).parts.2 ≠ fresh next := by
  unfold historical
  split <;> simp [fresh, replay, conflict]

theorem recorded_not_fresh (policy : Policy) (business : Business state) (x : Checked (Input state))
    (receipt : Checked (Receipt state))
    (stored : lookup (keyed x.parts.1) (key x.parts.2) = some receipt) (next : Checked state) :
    (model policy business x).parts.2 ≠ fresh next := by
  unfold model
  split
  · split
    · cases policy with
      | keyedFirst =>
        simpa only [coreModel, dispatchModel, table, tableKey, stored] using
          historical_not_fresh false x receipt next
      | inboxFirst =>
        simp only [coreModel, dispatchModel, table, tableKey, stored]
        cases lookup (inbox x.parts.1) (event x.parts.2) with
        | none => exact historical_not_fresh true x receipt next
        | some prior => exact historical_not_fresh false x prior next
    · simp [stale, fresh]
  · simp [denied, fresh]

/-- Traces contain calls of this implementation, with no ledger deletion,
backup restore or out-of-band database mutation constructor. -/
inductive Trace (policy : Policy) (business : Business state) :
    Checked (State state) → Checked (State state) → Prop where
  | refl (old) : Trace policy business old old
  | step (old : Checked (State state)) (r : Checked Request) :
      Trace policy business old (model policy business (.pair old r)).parts.1
  | trans {a b c} : Trace policy business a b → Trace policy business b c → Trace policy business a c

theorem trace_preserves_receipt (policy : Policy) (business : Business state)
    {before after : Checked (State state)} (trace : Trace policy business before after)
    (k : Nat) (receipt : Checked (Receipt state)) :
    lookup (keyed before) k = some receipt → lookup (keyed after) k = some receipt := by
  induction trace with
  | refl => exact id
  | step old r => exact model_records policy business (.pair old r) k receipt
  | trans first second ih₁ ih₂ => exact fun h => ih₂ (ih₁ h)

/-- At most one fresh effect for a key throughout any legal persistent trace:
after the first complete commit, intervening transactions cannot enable a
second fresh effect, even with a different immutable identity. -/
theorem at_most_once_fresh (policy : Policy) (business : Business state)
    (old : Checked (State state)) (r : Checked Request) (next : Checked state)
    (after : Checked (State state)) (trace : Trace policy business (commit old r next) after)
    (retry : Checked Request) (sameKey : key retry = key r) (again : Checked state) :
    ((client policy business).meaning (.pair after retry)).parts.2 ≠ fresh again := by
  rw [client_spec]
  apply recorded_not_fresh policy business (.pair after retry) (.pair (identity r) next)
  have recorded := (commit_components old r next).2.1
  have preserved := trace_preserves_receipt policy business trace (key r) (.pair (identity r) next) recorded
  simpa only [Checked.parts_pair, sameKey] using preserved

/-- Conservation and declared/i64 bounds belong to the real binary callback,
not merely the original unbounded-Nat model. -/
theorem accepted_transfer_laws (x : Checked (.product Balances Identity)) (next : Checked Balances)
    (accepted : transfer.meaning x = Library.optional (some next)) :
    BinaryNatural.value next.parts.1 + BinaryNatural.value next.parts.2 =
      BinaryNatural.value x.parts.1.parts.1 + BinaryNatural.value x.parts.1.parts.2 ∧
    BinaryNatural.value next.parts.1 ≤ moneyLimit ∧ BinaryNatural.value next.parts.2 ≤ moneyLimit ∧
    BinaryNatural.value next.parts.1 ≤ signedLimit ∧ BinaryNatural.value next.parts.2 ≤ signedLimit := by
  rw [transfer_spec] at accepted
  cases allowed : transferAllowed x with
  | false =>
    simp only [allowed, ↓reduceIte, Library.optional] at accepted
    exact False.elim (checked_left_ne_right Checked.unit next accepted)
  | true =>
    simp only [allowed, ↓reduceIte, Library.optional] at accepted
    have equal : transferNext x = next := (checked_right_eq (a := .unit) (transferNext x) next).mp accepted
    rw [← equal]
    exact transfer_conservation_and_ranges x allowed

def FreshSound (business : Business state) (x : Checked (Input state)) (out : Checked (Output state)) : Prop :=
  ∀ next, out.parts.2 = fresh next →
    businessStep business x = some next ∧ out.parts.1 = commit x.parts.1 x.parts.2 next

theorem historical_fresh_sound (business : Business state) (register : Bool)
    (x : Checked (Input state)) (old : Checked (Receipt state)) :
    FreshSound business x (historical register x old) := by
  intro next observed
  exact False.elim (historical_not_fresh register x old next observed)

theorem business_fresh_sound (business : Business state) (x : Checked (Input state)) :
    FreshSound business x (businessModel business x) := by
  intro next observed
  cases step : businessStep business x with
  | none => simp [businessModel, step, rejected, fresh] at observed
  | some value =>
    have same : value = next := by simpa [businessModel, step, fresh] using observed
    subst value
    simp [businessModel, step]

theorem fresh_fresh_sound (business : Business state) (x : Checked (Input state)) :
    FreshSound business x (freshModel business x) := by
  unfold freshModel
  split
  · intro next observed; simp [rejected, fresh] at observed
  · exact business_fresh_sound business x

theorem namespace_fresh_sound (business : Business state)
    (continuation : Checked (Input state) → Checked (Output state))
    (sound : ∀ x, FreshSound business x (continuation x)) (x : Checked (Input state)) :
    FreshSound business x (namespaceModel continuation x) := by
  unfold namespaceModel
  split
  · exact sound x
  · intro next observed; simp [conflict, fresh] at observed

theorem dispatch_fresh_sound (business : Business state) (name : TableName) (register : Bool)
    (continuation : Checked (Input state) → Checked (Output state))
    (sound : ∀ x, FreshSound business x (continuation x)) (x : Checked (Input state)) :
    FreshSound business x (dispatchModel name register continuation x) := by
  unfold dispatchModel
  split
  · exact sound x
  · exact historical_fresh_sound business register x _

theorem core_fresh_sound (policy : Policy) (business : Business state) (x : Checked (Input state)) :
    FreshSound business x (coreModel policy business x) := by
  cases policy
  · exact dispatch_fresh_sound business _ _ _ (namespace_fresh_sound business _
      (dispatch_fresh_sound business _ _ _ (fresh_fresh_sound business))) x
  · exact dispatch_fresh_sound business _ _ _ (dispatch_fresh_sound business _ _ _
      (namespace_fresh_sound business _ (fresh_fresh_sound business))) x

theorem client_fresh_sound (policy : Policy) (business : Business state) (x : Checked (Input state)) :
    FreshSound business x ((client policy business).meaning x) := by
  rw [client_spec]
  unfold model
  split
  · split
    · exact core_fresh_sound policy business x
    · intro next observed; simp [stale, fresh] at observed
  · intro next observed; simp [denied, fresh] at observed

theorem client_transfer_conserved_and_bounded (policy : Policy) (x : Checked (Input Balances))
    (next : Checked Balances) (accepted : ((client policy transfer).meaning x).parts.2 = fresh next) :
    ((client policy transfer).meaning x).parts.1 = commit x.parts.1 x.parts.2 next ∧
    BinaryNatural.value next.parts.1 + BinaryNatural.value next.parts.2 =
      BinaryNatural.value (businessState x.parts.1).parts.1 + BinaryNatural.value (businessState x.parts.1).parts.2 ∧
    BinaryNatural.value next.parts.1 ≤ moneyLimit ∧ BinaryNatural.value next.parts.2 ≤ moneyLimit ∧
    BinaryNatural.value next.parts.1 ≤ signedLimit ∧ BinaryNatural.value next.parts.2 ≤ signedLimit := by
  obtain ⟨callback, publication⟩ := client_fresh_sound policy transfer x next accepted
  refine ⟨publication, accepted_transfer_laws (.pair (businessState x.parts.1) (identity x.parts.2)) next ?_⟩
  have encoded := optional_optionValue
    (transfer.meaning (.pair (businessState x.parts.1) (identity x.parts.2)))
  change optionValue (transfer.meaning (.pair (businessState x.parts.1) (identity x.parts.2))) = some next at callback
  rw [callback] at encoded
  exact encoded.symm

/-- A rejection in the original unbounded model is also a rejection here;
extra source/i64 checks may reject additional fresh requests, never admit one
that the original positive/funded/unused-outbox checks refused. -/
theorem baseline_rejection_preserved (x : Checked (Input Balances))
    (allowed : authorized x = true) (current : currentGeneration x = true)
    (newKey : lookup (keyed x.parts.1) (key x.parts.2) = none)
    (newInbox : lookup (inbox x.parts.1) (event x.parts.2) = none)
    (ordinaryFree : lookup (ordinary x.parts.1) (key x.parts.2) = none)
    (notAllowed : ¬ (0 < BinaryNatural.value (amount (identity x.parts.2)) ∧
      BinaryNatural.value (amount (identity x.parts.2)) ≤ BinaryNatural.value (businessState x.parts.1).parts.1 ∧
      lookup (outbox x.parts.1) (outboxId x.parts.2) = none)) :
    (client .keyedFirst transfer).meaning x = .pair x.parts.1 rejected := by
  rw [client_spec]
  simp only [model, allowed, current, ↓reduceIte, coreModel, dispatchModel, table, tableKey,
    newKey, namespaceModel, ordinaryFree, newInbox]
  unfold freshModel
  cases occupied : lookup (outbox x.parts.1) (outboxId x.parts.2) with
  | some receipt => rfl
  | none =>
    have refused : transferAllowed (.pair (businessState x.parts.1) (identity x.parts.2)) = false := by
      cases accepted : transferAllowed (.pair (businessState x.parts.1) (identity x.parts.2)) with
      | false => rfl
      | true =>
        have bounds := accepted
        simp only [transferAllowed, Checked.parts_pair, Bool.and_eq_true, decide_eq_true_eq] at bounds
        exact False.elim (notAllowed ⟨by omega, bounds.2.2.2.2.1, occupied⟩)
    simp [businessModel, businessStep, transfer_spec, refused, optionValue_optional]

def InboxPreserved (x : Checked (Input state)) (out : Checked (Output state)) : Prop :=
  ∀ e old, lookup (inbox x.parts.1) e = some old →
    lookup (inbox out.parts.1) e = some old

theorem historical_inbox (register : Bool) (x : Checked (Input state))
    (receipt : Checked (Receipt state))
    (absent : register = true → lookup (inbox x.parts.1) (event x.parts.2) = none) :
    InboxPreserved x (historical register x receipt) := by
  unfold historical
  split
  · cases register with
    | false => intro e old h; exact h
    | true =>
      intro e old h
      exact insert_preserves _ _ _ _ _ (absent rfl) h
  · intro e old h; exact h

theorem fresh_inbox (business : Business state) (x : Checked (Input state))
    (absent : lookup (inbox x.parts.1) (event x.parts.2) = none) :
    InboxPreserved x (freshModel business x) := by
  unfold freshModel
  split
  · intro e old h; exact h
  · unfold businessModel
    split
    · intro e old h; exact h
    · intro e old h
      exact insert_preserves _ _ _ _ _ absent h

theorem core_inbox (policy : Policy) (business : Business state) (x : Checked (Input state)) :
    InboxPreserved x (coreModel policy business x) := by
  have historicalSilent (receipt : Checked (Receipt state)) :
      InboxPreserved x (historical false x receipt) :=
    historical_inbox false x receipt (by intro impossible; cases impossible)
  cases policy with
  | keyedFirst =>
    simp only [coreModel, dispatchModel, table, tableKey]
    cases lookup (keyed x.parts.1) (key x.parts.2) with
    | some receipt => exact historicalSilent receipt
    | none =>
      unfold namespaceModel
      cases lookup (ordinary x.parts.1) (key x.parts.2) with
      | some value => intro e old h; exact h
      | none =>
        simp only [dispatchModel, table, tableKey]
        cases hi : lookup (inbox x.parts.1) (event x.parts.2) with
        | some receipt => exact historicalSilent receipt
        | none => exact fresh_inbox business x hi
  | inboxFirst =>
    simp only [coreModel, dispatchModel, table, tableKey]
    cases hi : lookup (inbox x.parts.1) (event x.parts.2) with
    | some receipt => exact historicalSilent receipt
    | none =>
      cases lookup (keyed x.parts.1) (key x.parts.2) with
      | some receipt => exact historical_inbox true x receipt (fun _ => hi)
      | none =>
        unfold namespaceModel
        cases lookup (ordinary x.parts.1) (key x.parts.2) with
        | some value => intro e old h; exact h
        | none => exact fresh_inbox business x hi

theorem model_inbox (policy : Policy) (business : Business state) (x : Checked (Input state)) :
    InboxPreserved x (model policy business x) := by
  unfold model
  split
  · split
    · exact core_inbox policy business x
    · intro e old h; exact h
  · intro e old h; exact h

theorem inbox_recorded_not_fresh (policy : Policy) (business : Business state) (x : Checked (Input state))
    (receipt : Checked (Receipt state))
    (stored : lookup (inbox x.parts.1) (event x.parts.2) = some receipt) (next : Checked state) :
    (model policy business x).parts.2 ≠ fresh next := by
  unfold model
  split
  · split
    · cases policy with
      | inboxFirst =>
        simpa only [coreModel, dispatchModel, table, tableKey, stored] using
          historical_not_fresh false x receipt next
      | keyedFirst =>
        simp only [coreModel, dispatchModel, table, tableKey, stored]
        cases lookup (keyed x.parts.1) (key x.parts.2) with
        | some prior => exact historical_not_fresh false x prior next
        | none =>
          unfold namespaceModel
          cases lookup (ordinary x.parts.1) (key x.parts.2) with
          | some value => simp [conflict, fresh]
          | none =>
            simpa only [dispatchModel, table, tableKey, stored] using historical_not_fresh false x receipt next
    · simp [stale, fresh]
  · simp [denied, fresh]

theorem trace_preserves_event (policy : Policy) (business : Business state)
    {before after : Checked (State state)} (trace : Trace policy business before after)
    (e : Nat) (receipt : Checked (Receipt state)) :
    lookup (inbox before) e = some receipt → lookup (inbox after) e = some receipt := by
  induction trace with
  | refl => exact id
  | step old r => exact model_inbox policy business (.pair old r) e receipt
  | trans first second ih₁ ih₂ => exact fun h => ih₂ (ih₁ h)

theorem at_most_once_event (policy : Policy) (business : Business state)
    (old : Checked (State state)) (r : Checked Request) (next : Checked state)
    (after : Checked (State state)) (trace : Trace policy business (commit old r next) after)
    (retry : Checked Request) (sameEvent : event retry = event r) (again : Checked state) :
    ((client policy business).meaning (.pair after retry)).parts.2 ≠ fresh again := by
  rw [client_spec]
  apply inbox_recorded_not_fresh policy business (.pair after retry) (.pair (identity r) next)
  have recorded := (commit_components old r next).2.2.1
  have preserved := trace_preserves_event policy business trace (event r) (.pair (identity r) next) recorded
  simpa only [Checked.parts_pair, sameEvent] using preserved

end Ral.DomainTransaction
