import Ral.DomainTransaction
import Ral.AtomicPreparation

/- Source-level optional key/event composition. The all-present historical
baseline remains in DomainTransaction. No absent event is represented by a
sentinel key: typed option constructors are compared and dispatched directly.
The declaration is a compile-time module parameter, not a request allow flag.
Keyed source declarations require keys; unkeyed declarations forbid them.
Audit publication is enabled only for an audited declaration. -/
namespace Ral.SourceTransaction
open PureTerm Library TransactionData
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
attribute [local simp] Checked.parts_pair
local notation "lookup" => TransactionData.lookup
local notation "insert" => TransactionData.insert
attribute [local simp] DomainTransaction.checked_left_eq DomainTransaction.checked_right_eq
attribute [local simp] DomainTransaction.checked_left_ne_right DomainTransaction.checked_right_ne_left
attribute [local simp] Checked.branch_left Checked.branch_right

abbrev Key := Ty.sum .unit BinaryNatural.type
abbrev Metadata := Ty.product BinaryNatural.type (.product Key (.product Key Key))
abbrev Identity := Ty.product Metadata
  (.product (.product BinaryNatural.type BinaryNatural.type)
    (.product DomainAuthority.Identity (.product BinaryNatural.type (.list .nat))))
abbrev Receipt (state : Ty) := Ty.product Identity state
abbrev Audit (state : Ty) := Ty.product Identity (.product state state)
abbrev State (state : Ty) := Ty.product (.product .nat (Table .unit)) (.product state
  (.product (Table (Receipt state)) (.product (Table (Receipt state))
    (.product (Table (Receipt state)) (.list (Audit state))))))
abbrev Request := Ty.product DomainAuthority.Facts (.product .nat (.product Key (.product Key Identity)))
abbrev Input (state : Ty) := Ty.product (State state) Request
/-- The additional branch preserves the source's distinct late event_conflict. -/
abbrev Result (state : Ty) := Ty.sum (TransactionData.Result state) .unit
abbrev Output (state : Ty) := Ty.product (State state) (Result state)
def fresh (value : Checked state) : Checked (Result state) := .left (.left (.left value))
def replay (value : Checked state) : Checked (Result state) := .left (.left (.right value))
def conflict : Checked (Result state) := .left (.right (.left (.left .unit)))
def rejected : Checked (Result state) := .left (.right (.left (.right .unit)))
def denied : Checked (Result state) := .left (.right (.right (.left .unit)))
def stale : Checked (Result state) := .left (.right (.right (.right .unit)))
def eventConflict : Checked (Result state) := .right .unit
abbrev Business (state : Ty) := PureFunction (.product state Identity) (.option state)
abbrev ReplayIdentity := Ty.product Metadata
  (.product (.product BinaryNatural.type BinaryNatural.type) (.product BinaryNatural.type (.list .nat)))

inductive Declaration where
  | keyed | keyedObserved | unkeyed | unkeyedObserved
  deriving DecidableEq, Repr

def requiresKey : Declaration → Bool
  | .keyed | .keyedObserved => true
  | _ => false

def audited : Declaration → Bool
  | .keyedObserved | .unkeyedObserved => true
  | _ => false

def generation (s : Checked (State state)) := s.parts.1.parts.1
def ordinary (s : Checked (State state)) := s.parts.1.parts.2
def businessState (s : Checked (State state)) := s.parts.2.parts.1
def keyed (s : Checked (State state)) := s.parts.2.parts.2.parts.1
def inbox (s : Checked (State state)) := s.parts.2.parts.2.parts.2.parts.1
def outbox (s : Checked (State state)) := s.parts.2.parts.2.parts.2.parts.2.parts.1
def audits (s : Checked (State state)) := s.parts.2.parts.2.parts.2.parts.2.parts.2
def identity (r : Checked Request) := r.parts.2.parts.2.parts.2.parts.2
def key (r : Checked Request) := r.parts.2.parts.2.parts.1
def event (r : Checked Request) := r.parts.2.parts.2.parts.2.parts.1
def outboxId (r : Checked Request) := (identity r).parts.1.parts.2.parts.2.parts.2

def identityT (r : PureTerm context Request) := second (second (second (second r)))
def keyT (r : PureTerm context Request) := first (second (second r))
def eventT (r : PureTerm context Request) := first (second (second (second r)))
def outboxIdT (r : PureTerm context Request) := second (second (second (first (identityT r))))
def stateT (s : PureTerm context (State state)) := first (second s)
def keyedT (s : PureTerm context (State state)) := first (second (second s))
def inboxT (s : PureTerm context (State state)) := first (second (second (second s)))
def outboxT (s : PureTerm context (State state)) := first (second (second (second (second s))))
def auditsT (s : PureTerm context (State state)) := second (second (second (second (second s))))

def keyEquality : Equality Key where
  compare := (cases (first (ref .zero))
    (cases (second (ref (.successor .zero))) (literal (boolean true)) (literal (boolean false)))
    (cases (second (ref (.successor .zero))) (literal (boolean false))
      (call BinaryNatural.equal (pair (ref (.successor .zero)) (ref .zero))))).toFunction
  correct := by
    intro a b
    rcases Domain.FiniteHistoryCore.sum_cases a with ⟨u, rfl⟩ | ⟨a, rfl⟩ <;>
      rcases Domain.FiniteHistoryCore.sum_cases b with ⟨v, rfl⟩ | ⟨b, rfl⟩
    · rw [Domain.FiniteHistoryCore.unit_eta u, Domain.FiniteHistoryCore.unit_eta v]; rfl
    · rw [Domain.FiniteHistoryCore.unit_eta u]; rfl
    · rw [Domain.FiniteHistoryCore.unit_eta v]; rfl
    · simp only [toFunction_meaning, cases_value, first_value, second_value, ref_value,
        Environment.cons, Checked.parts_pair, Checked.branch_right, call_value, pair_value,
        BinaryNatural.equal_checked] <;>
      simp only [Checked.parts_pair (Checked.right (a := .unit) a) (Checked.right (a := .unit) b),
        Checked.branch_right, literal_value, DomainTransaction.checked_right_eq (a := .unit) a b]

def requestIdentity (id : Checked Identity) : Checked ReplayIdentity :=
  .pair id.parts.1 (.pair id.parts.2.parts.1 id.parts.2.parts.2.parts.2)

def replayEquality : Equality ReplayIdentity :=
  productEquality (productEquality binaryEquality (productEquality keyEquality (productEquality keyEquality keyEquality)))
    (productEquality (productEquality binaryEquality binaryEquality)
      (productEquality binaryEquality (sequenceEquality natEquality)))

def replayProjection : PureFunction Identity ReplayIdentity :=
  (pair (first (ref .zero)) (pair (first (second (ref .zero)))
    (second (second (second (ref .zero)))))).toFunction

def replayCompare : PureFunction (.product Identity Identity) .boolean :=
  (call replayEquality.compare (pair (call replayProjection (first (ref .zero)))
    (call replayProjection (second (ref .zero))))).toFunction

theorem replayCompare_spec (a b : Checked Identity) : replayCompare.meaning (.pair a b) =
    boolean (decide (requestIdentity a = requestIdentity b)) := by
  simp only [replayCompare, toFunction_meaning, call_value, pair_value, first_value, second_value,
    ref_value, Environment.cons, Checked.parts_pair, replayProjection]
  exact replayEquality.correct _ _

def lookupOptional (table : Checked (Table item)) (id : Checked Key) : Option (Checked item) :=
  match optionValue id with
  | none => none
  | some k => lookup table (BinaryNatural.value k)

def findOptional (item : Ty) : PureFunction (.product Key (Table item)) (.option item) :=
  (cases (first (ref .zero)) (literal (Checked.left (b := item) .unit))
    (call (tableLookup item) (pair (ref .zero) (second (ref (.successor .zero)))))).toFunction

theorem findOptional_spec (id : Checked Key) (table : Checked (Table item)) :
    (findOptional item).meaning (.pair id table) = Library.optional (lookupOptional table id) := by
  rcases Domain.FiniteHistoryCore.sum_cases id with ⟨u, rfl⟩ | ⟨k, rfl⟩
  · rw [Domain.FiniteHistoryCore.unit_eta u]; rfl
  · simp only [findOptional, toFunction_meaning, cases_value, first_value, second_value,
      ref_value, Environment.cons, Checked.parts_pair, Checked.branch_right, call_value,
      pair_value, lookup_checked, lookupOptional, optionValue] <;>
    simp only [Checked.parts_pair (Checked.right (a := .unit) k) table,
      Checked.branch_right, literal_value]

def insertOptional (table : Checked (Table item)) (id : Checked Key) (value : Checked item) : Checked (Table item) :=
  match optionValue id with
  | none => table
  | some k => insert table (BinaryNatural.value k) value

def putOptional (item : Ty) : PureFunction (.product Key (.product item (Table item))) (Table item) :=
  (cases (first (ref .zero)) (second (second (ref (.successor .zero))))
    (sequenceCons (pair (ref .zero) (first (second (ref (.successor .zero)))))
      (second (second (ref (.successor .zero)))))).toFunction

theorem putOptional_spec (id : Checked Key) (value : Checked item) (table : Checked (Table item)) :
    (putOptional item).meaning (.pair id (.pair value table)) = insertOptional table id value := by
  rcases Domain.FiniteHistoryCore.sum_cases id with ⟨u, rfl⟩ | ⟨k, rfl⟩
  · rw [Domain.FiniteHistoryCore.unit_eta u]; rfl
  · simp [putOptional, toFunction_meaning, cases_value, first_value, second_value, ref_value,
      Environment.cons, sequenceCons_value, pair_value, insertOptional, optionValue,
      TransactionData.insert, cons, BinaryNatural.encode_value] <;>
    simp only [Checked.parts_pair (Checked.right (a := .unit) k) (.pair value table),
      Checked.parts_pair, Checked.branch_right, BinaryNatural.encode_value]

theorem absent_key_has_no_lookup (table : Checked (Table item)) :
    lookupOptional table (.left .unit) = none := rfl

theorem absent_key_has_no_insertion (table : Checked (Table item)) (value : Checked item) :
    insertOptional table (.left .unit) value = table := rfl

def commit (declaration : Declaration) (old : Checked (State state)) (r : Checked Request)
    (next : Checked state) : Checked (State state) :=
  let receipt := Checked.pair (identity r) next
  .pair old.parts.1 (.pair next (.pair (insertOptional (keyed old) (key r) receipt)
    (.pair (insertOptional (inbox old) (event r) receipt)
      (.pair (insertOptional (outbox old) (outboxId r) receipt)
        (if audited declaration then cons (.pair (identity r) (.pair (businessState old) next)) (audits old)
         else audits old)))))

def recordInbox (old : Checked (State state)) (r : Checked Request) (result : Checked state) : Checked (State state) :=
  .pair old.parts.1 (.pair (businessState old) (.pair (keyed old)
    (.pair (insertOptional (inbox old) (event r) (.pair (identity r) result))
      (.pair (outbox old) (audits old)))))

def historical (register : Bool) (x : Checked (Input state)) (receipt : Checked (Receipt state))
    (eventMismatch : Bool := false) : Checked (Output state) :=
  if requestIdentity receipt.parts.1 = requestIdentity (identity x.parts.2) then
    .pair (if register then recordInbox x.parts.1 x.parts.2 receipt.parts.2 else x.parts.1) (replay receipt.parts.2)
  else .pair x.parts.1 (if eventMismatch then eventConflict else conflict)

def refusal (reason : Checked (Result state)) : PureFunction (Input state) (Output state) :=
  (pair (first (ref .zero)) (literal reason)).toFunction

def discardRefusal (reason : Checked (Result state)) :
    PureFunction (.product (Input state) item) (Output state) :=
  (call (refusal reason) (first (ref .zero))).toFunction

def finish (declaration : Declaration) : PureFunction (.product (Input state) state) (Output state) :=
  let x : PureTerm [.product (Input state) state] (Input state) := first (ref .zero)
  let old := first x
  let r := second x
  let next := second (ref .zero)
  let receipt := pair (identityT r) next
  let put (id : PureTerm [.product (Input state) state] Key) table :=
    call (putOptional (Receipt state)) (pair id (pair receipt table))
  let audit := if audited declaration then
    sequenceCons (pair (identityT r) (pair (stateT old) next)) (auditsT old) else auditsT old
  (pair (pair (first old) (pair next (pair (put (keyT r) (keyedT old))
    (pair (put (eventT r) (inboxT old)) (pair (put (outboxIdT r) (outboxT old)) audit)))))
    (left (left (left next)))).toFunction

theorem finish_spec (declaration : Declaration) (x : Checked (Input state)) (next : Checked state) :
    (finish declaration).meaning (.pair x next) = .pair (commit declaration x.parts.1 x.parts.2 next) (fresh next) := by
  cases declaration <;>
    simp [finish, commit, audited, toFunction_meaning, pair_value, first_value, second_value,
      ref_value, Environment.cons, call_value, putOptional_spec, sequenceCons_value, left_value,
      stateT, keyedT, inboxT, outboxT, auditsT, identityT, keyT, eventT, outboxIdT,
      key, event, outboxId, identity, businessState, keyed, inbox, outbox, audits, cons, fresh]

def historicalFunction (register : Bool) (eventMismatch : Bool := false) :
    PureFunction (.product (Input state) (Receipt state)) (Output state) :=
  let x : PureTerm [.product (Input state) (Receipt state)] (Input state) := first (ref .zero)
  let old := first x
  let r := second x
  let value := second (second (ref .zero))
  let next := if register then pair (first old) (pair (stateT old) (pair (keyedT old)
    (pair (call (putOptional (Receipt state)) (pair (eventT r) (pair (pair (identityT r) value) (inboxT old))))
      (pair (outboxT old) (auditsT old))))) else old
  choose (call replayCompare (pair (first (second (ref .zero))) (identityT r))).toFunction
    (pair next (left (left (right value)))).toFunction
    (discardRefusal (if eventMismatch then eventConflict else conflict))

theorem historicalFunction_spec (register : Bool) (x : Checked (Input state))
    (receipt : Checked (Receipt state)) (eventMismatch : Bool := false) :
    (historicalFunction register eventMismatch).meaning (.pair x receipt) =
      historical register x receipt eventMismatch := by
  simp only [historicalFunction, choose_spec, toFunction_meaning, call_value, pair_value,
    first_value, second_value, ref_value, Environment.cons, Checked.parts_pair, identityT,
    replayCompare_spec, DomainAuthority.truth_boolean, decide_eq_true_eq]
  by_cases same : requestIdentity receipt.parts.1 = requestIdentity (identity x.parts.2)
  all_goals simp only [identity] at same
  · cases register <;> simp [historical, same, identity, recordInbox, toFunction_meaning,
      pair_value, first_value, second_value, ref_value, Environment.cons, call_value,
      putOptional_spec, left_value, right_value, stateT, keyedT, inboxT, outboxT, auditsT,
      eventT, businessState, keyed, inbox, outbox, audits, event, replay]
  · simp [historical, same, identity, discardRefusal, refusal, toFunction_meaning,
      call_value, pair_value, first_value, literal_value, ref_value, Environment.cons]

abbrev TableName := DomainTransaction.TableName

def table (name : TableName) (s : Checked (State state)) := match name with
  | .keyed => keyed s
  | .inbox => inbox s
  | .outbox => outbox s

def tableKey (name : TableName) (r : Checked Request) := match name with
  | .keyed => key r
  | .inbox => event r
  | .outbox => outboxId r

def find (name : TableName) : PureFunction (Input state) (.option (Receipt state)) :=
  let old : PureTerm [Input state] (State state) := first (ref .zero)
  let r := second (ref .zero)
  let table := match name with | .keyed => keyedT old | .inbox => inboxT old | .outbox => outboxT old
  let id := match name with | .keyed => keyT r | .inbox => eventT r | .outbox => outboxIdT r
  (call (findOptional (Receipt state)) (pair id table)).toFunction

theorem find_spec (name : TableName) (x : Checked (Input state)) :
    optionValue ((find name).meaning x) = lookupOptional (table name x.parts.1) (tableKey name x.parts.2) := by
  cases name <;> simp only [find, toFunction_meaning, call_value, pair_value, first_value,
    second_value, ref_value, Environment.cons, keyedT, inboxT, outboxT, keyT, eventT, outboxIdT,
    identityT, findOptional_spec, optionValue_optional, table, tableKey, keyed, inbox, outbox, key, event, outboxId, identity]

def businessStep (business : Business state) (x : Checked (Input state)) :=
  optionValue (business.meaning (.pair (businessState x.parts.1) (identity x.parts.2)))

def businessModel (declaration : Declaration) (business : Business state) (x : Checked (Input state)) : Checked (Output state) :=
  match businessStep business x with
  | none => .pair x.parts.1 rejected
  | some next =>
    match lookupOptional (outbox x.parts.1) (outboxId x.parts.2) with
    | none => .pair (commit declaration x.parts.1 x.parts.2 next) (fresh next)
    | some _ => .pair x.parts.1 eventConflict

/-- Business evaluation has completed before this guard runs. The candidate
remains pure; an outbox collision publishes neither it nor any receipt/audit. -/
def guardedFinish (declaration : Declaration) :
    PureFunction (.product (Input state) state) (Output state) :=
  select (call (find .outbox) (first (ref .zero))).toFunction (finish declaration)
    (call (discardRefusal eventConflict) (first (ref .zero))).toFunction

theorem guardedFinish_spec (declaration : Declaration) (x : Checked (Input state)) (next : Checked state) :
    (guardedFinish declaration).meaning (.pair x next) =
      match lookupOptional (outbox x.parts.1) (outboxId x.parts.2) with
      | none => .pair (commit declaration x.parts.1 x.parts.2 next) (fresh next)
      | some _ => .pair x.parts.1 eventConflict := by
  rw [guardedFinish, select_spec]
  simp only [toFunction_meaning, call_value, first_value, ref_value, Environment.cons,
    Checked.parts_pair, find_spec, table, tableKey]
  cases h : lookupOptional (outbox x.parts.1) (outboxId x.parts.2) <;>
    simp only [finish_spec, discardRefusal, refusal, toFunction_meaning, call_value,
      first_value, ref_value, Environment.cons, Checked.parts_pair, pair_value, literal_value]

def runBusiness (declaration : Declaration) (business : Business state) : PureFunction (Input state) (Output state) :=
  select (call business (pair (stateT (first (ref .zero))) (identityT (second (ref .zero))))).toFunction
    (refusal rejected) (guardedFinish declaration)

theorem runBusiness_spec (declaration : Declaration) (business : Business state) (x : Checked (Input state)) :
    (runBusiness declaration business).meaning x = businessModel declaration business x := by
  rw [runBusiness, select_spec]
  change (match businessStep business x with
    | none => (refusal rejected).meaning x
    | some next => (guardedFinish declaration).meaning (.pair x next)) = _
  cases h : businessStep business x <;> simp [businessModel, h, guardedFinish_spec, refusal,
    toFunction_meaning, pair_value, first_value, ref_value, literal_value, Environment.cons]

def freshModel (declaration : Declaration) (business : Business state) (x : Checked (Input state)) : Checked (Output state) :=
  businessModel declaration business x

def runFresh (declaration : Declaration) (business : Business state) :=
  runBusiness declaration business

theorem runFresh_spec (declaration : Declaration) (business : Business state) (x : Checked (Input state)) :
    (runFresh declaration business).meaning x = freshModel declaration business x := by
  exact runBusiness_spec declaration business x

def namespaceModel (continuation : Checked (Input state) → Checked (Output state)) (x : Checked (Input state)) : Checked (Output state) :=
  match lookupOptional (ordinary x.parts.1) (key x.parts.2) with
  | none => continuation x
  | some _ => .pair x.parts.1 conflict

def ordinaryFind : PureFunction (Input state) (.option .unit) :=
  (call (findOptional .unit) (pair (keyT (second (ref .zero)))
    (second (first (first (ref .zero)))))).toFunction

theorem ordinaryFind_spec (x : Checked (Input state)) :
    optionValue (ordinaryFind.meaning x) = lookupOptional (ordinary x.parts.1) (key x.parts.2) := by
  simp only [ordinaryFind, toFunction_meaning, call_value, pair_value, first_value, second_value,
    ref_value, Environment.cons, keyT, findOptional_spec, optionValue_optional]
  rfl

def namespaceGuard (continuation : PureFunction (Input state) (Output state)) :=
  select ordinaryFind continuation (discardRefusal conflict)

theorem namespaceGuard_spec (continuation : PureFunction (Input state) (Output state)) (x : Checked (Input state)) :
    (namespaceGuard continuation).meaning x = namespaceModel continuation.meaning x := by
  rw [namespaceGuard, select_spec, ordinaryFind_spec]
  cases h : lookupOptional (ordinary x.parts.1) (key x.parts.2) <;>
    simp only [namespaceModel, h, discardRefusal, refusal, toFunction_meaning,
      call_value, pair_value, first_value, literal_value, ref_value, Environment.cons, Checked.parts_pair]

def eventNamespace : TableName → Bool
  | .inbox => true
  | _ => false

def dispatchModel (name : TableName) (register : Bool)
    (continuation : Checked (Input state) → Checked (Output state)) (x : Checked (Input state)) : Checked (Output state) :=
  match lookupOptional (table name x.parts.1) (tableKey name x.parts.2) with
  | none => continuation x
  | some old => historical register x old (eventNamespace name)

def dispatch (name : TableName) (register : Bool) (continuation : PureFunction (Input state) (Output state)) :=
  select (find name) continuation (historicalFunction register (eventNamespace name))

theorem dispatch_spec (name : TableName) (register : Bool) (continuation : PureFunction (Input state) (Output state))
    (x : Checked (Input state)) : (dispatch name register continuation).meaning x =
      dispatchModel name register continuation.meaning x := by
  rw [dispatch, select_spec, find_spec]
  cases h : lookupOptional (table name x.parts.1) (tableKey name x.parts.2) <;>
    simp only [dispatchModel, h, historicalFunction_spec]

def coreModel (declaration : Declaration) (policy : DomainTransaction.Policy) (business : Business state)
    (x : Checked (Input state)) : Checked (Output state) :=
  match policy with
  | .keyedFirst => dispatchModel .keyed false
      (namespaceModel (dispatchModel .inbox false (freshModel declaration business))) x
  | .inboxFirst => dispatchModel .inbox false
      (dispatchModel .keyed true (namespaceModel (freshModel declaration business))) x

def core (declaration : Declaration) (policy : DomainTransaction.Policy) (business : Business state) :=
  match policy with
  | .keyedFirst => dispatch .keyed false
      (namespaceGuard (dispatch .inbox false (runFresh declaration business)))
  | .inboxFirst => dispatch .inbox false
      (dispatch .keyed true (namespaceGuard (runFresh declaration business)))

theorem core_spec (declaration : Declaration) (policy : DomainTransaction.Policy) (business : Business state)
    (x : Checked (Input state)) : (core declaration policy business).meaning x = coreModel declaration policy business x := by
  have a := funext (runFresh_spec declaration business)
  have b (name : TableName) (register : Bool) (f : PureFunction (Input state) (Output state)) :=
    funext (dispatch_spec name register f)
  have c (f : PureFunction (Input state) (Output state)) := funext (namespaceGuard_spec f)
  cases policy <;> unfold core coreModel
  · rw [dispatch_spec, c, b, a]
  · rw [dispatch_spec, b, c, a]

/-- Only the numeric callback receives erased optional metadata, because its
proven arithmetic reads solely balances/amount. Receipt matching never erases
presence, and lookup/publication never uses these zeros as sentinel keys. -/
def arithmeticIdentity (id : Checked Identity) : Checked TransactionData.Identity :=
  .pair (.pair id.parts.1.parts.1 (.pair BinaryNatural.zero (.pair BinaryNatural.zero BinaryNatural.zero))) id.parts.2

def arithmeticProjection : PureFunction Identity TransactionData.Identity :=
  (pair (pair (first (first (ref .zero)))
    (literal (.pair BinaryNatural.zero (.pair BinaryNatural.zero BinaryNatural.zero)))) (second (ref .zero))).toFunction

theorem arithmeticProjection_spec (id : Checked Identity) :
    arithmeticProjection.meaning id = arithmeticIdentity id := by
  simp only [arithmeticProjection, toFunction_meaning, pair_value, first_value, second_value,
    literal_value, ref_value, Environment.cons, arithmeticIdentity]

def transfer : Business Balances :=
  (call DomainTransaction.transferClient (pair (first (ref .zero))
    (call arithmeticProjection (second (ref .zero))))).toFunction

theorem transfer_spec (x : Checked (.product Balances Identity)) :
    transfer.meaning x = DomainTransaction.transfer.meaning (.pair x.parts.1 (arithmeticIdentity x.parts.2)) := by
  simp only [transfer, toFunction_meaning, call_value, pair_value, first_value, second_value,
    ref_value, Environment.cons, arithmeticProjection_spec, DomainTransaction.transferClient]
  rw [DomainTransaction.transfer_spec]
  exact Module.import_sound DomainTransaction.transferDefinition DomainTransaction.transferSpecification
    DomainTransaction.transferCertificate True.intro (.pair x.parts.1 (arithmeticIdentity x.parts.2))

/-- Reuse the certified authority calculation on the same facts and physical
identity. The numeric metadata erasure here is checked against the separately
compared optional key/inbox fields; no permission is supplied as a bit. -/
def authority : PureFunction (Input state) .boolean :=
  let x : PureTerm [Input state] (Input state) := ref .zero
  let r := second x
  let id := identityT r
  let facts := first r
  let sourceIds := first (second id)
  let producer := first (second (second id))
  let principal := first (first (first (second facts)))
  let distinct := cases (call BinaryNatural.equal (pair (first sourceIds) (second sourceIds)))
    (literal (boolean false)) (literal (boolean true))
  (DomainAuthority.both
    (DomainAuthority.both (call keyEquality.compare (pair (keyT r) (first (second (first id)))))
      (call keyEquality.compare (pair (eventT r) (first (second (second (first id)))))))
    (DomainAuthority.both (call DomainAuthority.authority facts)
      (DomainAuthority.both
        (call equal (pair (call (length DomainAuthority.Row) (second (second (second facts)))) (literal (.nat 2))))
        (DomainAuthority.both (call DomainAuthority.identityMatch (pair producer principal)) distinct)))).toFunction

def authorized (x : Checked (Input state)) : Bool :=
  let r := x.parts.2
  let id := identity r
  decide (key r = id.parts.1.parts.2.parts.1) &&
    decide (event r = id.parts.1.parts.2.parts.2.parts.1) &&
    (DomainAuthority.permitted r.parts.1 &&
      (((sequenceValues r.parts.1.parts.2.parts.2.parts.2).length == 2) &&
        (DomainAuthority.identitiesMatch (.pair id.parts.2.parts.2.parts.1
          r.parts.1.parts.2.parts.1.parts.1.parts.1) &&
          !(BinaryNatural.value id.parts.2.parts.1.parts.1 == BinaryNatural.value id.parts.2.parts.1.parts.2))))

theorem authority_spec (x : Checked (Input state)) : authority.meaning x = boolean (authorized x) := by
  simp only [authority, toFunction_meaning, DomainAuthority.both_value, call_value, pair_value,
    first_value, second_value, ref_value, Environment.cons, identityT, keyT, eventT,
    keyEquality.correct, DomainAuthority.authority_spec, DomainAuthority.identityMatch_spec,
    DomainAuthority.truth_boolean, cases_value, DomainAuthority.nat_equal_spec,
    DomainAuthority.length_checked_spec, literal_value, Checked.asNat_nat, BinaryNatural.equal_values]
  cases h : (BinaryNatural.value (identity x.parts.2).parts.2.parts.1.parts.1 ==
    BinaryNatural.value (identity x.parts.2).parts.2.parts.1.parts.2) <;>
    simp only [identity] at h <;>
    simp [authorized, identity, key, event, h, boolean, DomainAuthority.truth]

def shape (declaration : Declaration) : PureFunction (Input state) .boolean :=
  (cases (keyT (second (ref .zero))) (literal (boolean (!requiresKey declaration)))
    (literal (boolean (requiresKey declaration)))).toFunction

def shapeValid (declaration : Declaration) (x : Checked (Input state)) : Bool :=
  match optionValue (key x.parts.2) with
  | none => !requiresKey declaration
  | some _ => requiresKey declaration

theorem shape_spec (declaration : Declaration) (x : Checked (Input state)) :
    (shape declaration).meaning x = boolean (shapeValid declaration x) := by
  simp only [shape, toFunction_meaning, cases_value, keyT, first_value, second_value, ref_value,
    Environment.cons, literal_value]
  simp only [shapeValid, optionValue, key]
  cases x.parts.2.parts.2.parts.2.parts.1.branch <;> rfl

def generationGuard : PureFunction (Input state) .boolean :=
  (call equal (pair (first (first (first (ref .zero))))
    (first (second (second (ref .zero)))))).toFunction

def currentGeneration (x : Checked (Input state)) : Bool :=
  (generation x.parts.1).asNat == x.parts.2.parts.2.parts.1.asNat

theorem generationGuard_spec (x : Checked (Input state)) : generationGuard.meaning x = boolean (currentGeneration x) := by
  simp only [generationGuard, toFunction_meaning, call_value, pair_value, first_value, second_value,
    ref_value, Environment.cons, DomainAuthority.nat_equal_spec, currentGeneration, generation]

def model (declaration : Declaration) (policy : DomainTransaction.Policy) (business : Business state)
    (x : Checked (Input state)) : Checked (Output state) :=
  if shapeValid declaration x then
    if authorized x then
      if currentGeneration x then coreModel declaration policy business x else .pair x.parts.1 stale
    else .pair x.parts.1 denied
  else .pair x.parts.1 rejected

def prepare (declaration : Declaration) (policy : DomainTransaction.Policy) (business : Business state) :=
  choose (shape declaration) (choose authority
    (choose generationGuard (core declaration policy business) (refusal stale)) (refusal denied)) (refusal rejected)

theorem prepare_spec (declaration : Declaration) (policy : DomainTransaction.Policy) (business : Business state)
    (x : Checked (Input state)) : (prepare declaration policy business).meaning x = model declaration policy business x := by
  simp only [prepare, choose_spec, shape_spec, authority_spec, generationGuard_spec,
    DomainAuthority.truth_boolean, core_spec, model]
  rfl

def specification (declaration : Declaration) (policy : DomainTransaction.Policy) (business : Business state) :
    Module.Specification (PureFunction (Input state) (Output state)) :=
  ⟨⟨"domain.transaction.source-options", 1⟩, fun f => ∀ x, f.meaning x = model declaration policy business x⟩

def definition (declaration : Declaration) (policy : DomainTransaction.Policy) (business : Business state) :
    Module.Definition (PureFunction (Input state) (Output state)) :=
  ⟨(specification declaration policy business).identity, prepare declaration policy business⟩

theorem certificate (declaration : Declaration) (policy : DomainTransaction.Policy) (business : Business state) :
    Module.Certificate True (specification declaration policy business) (definition declaration policy business) :=
  ⟨fun _ => prepare_spec declaration policy business⟩

def client (declaration : Declaration) (policy : DomainTransaction.Policy) (business : Business state) :
    PureFunction (Input state) (Output state) :=
  (Module.importDefinition (definition declaration policy business) (specification declaration policy business)
    (certificate declaration policy business) True.intro).val

theorem client_spec (declaration : Declaration) (policy : DomainTransaction.Policy) (business : Business state)
    (x : Checked (Input state)) : (client declaration policy business).meaning x = model declaration policy business x :=
  Module.import_sound (definition declaration policy business) (specification declaration policy business)
    (certificate declaration policy business) True.intro x

def productionClient := client .keyed .inboxFirst transfer

theorem fresh_publication (declaration : Declaration) (policy : DomainTransaction.Policy) (business : Business state)
    (x : Checked (Input state)) (valid : shapeValid declaration x = true)
    (allowed : authorized x = true) (current : currentGeneration x = true)
    (noKey : lookupOptional (keyed x.parts.1) (key x.parts.2) = none)
    (noInbox : lookupOptional (inbox x.parts.1) (event x.parts.2) = none)
    (noOrdinary : lookupOptional (ordinary x.parts.1) (key x.parts.2) = none)
    (noOutbox : lookupOptional (outbox x.parts.1) (outboxId x.parts.2) = none)
    (next : Checked state) (accepted : businessStep business x = some next) :
    (client declaration policy business).meaning x = .pair (commit declaration x.parts.1 x.parts.2 next) (fresh next) := by
  cases policy <;> simp [client_spec, model, valid, allowed, current, coreModel, dispatchModel,
    namespaceModel, table, tableKey, noKey, noInbox, noOrdinary, freshModel, noOutbox, businessModel, accepted]

theorem unrecorded_runs_business (declaration : Declaration) (policy : DomainTransaction.Policy)
    (business : Business state) (x : Checked (Input state)) (valid : shapeValid declaration x = true)
    (allowed : authorized x = true) (current : currentGeneration x = true)
    (noKey : lookupOptional (keyed x.parts.1) (key x.parts.2) = none)
    (noInbox : lookupOptional (inbox x.parts.1) (event x.parts.2) = none)
    (noOrdinary : lookupOptional (ordinary x.parts.1) (key x.parts.2) = none) :
    (client declaration policy business).meaning x = businessModel declaration business x := by
  cases policy <;> simp [client_spec, model, valid, allowed, current, coreModel, dispatchModel,
    namespaceModel, table, tableKey, noKey, noInbox, noOrdinary, freshModel]

theorem rejected_business_precedes_outbox (declaration : Declaration) (business : Business state)
    (x : Checked (Input state)) (refused : businessStep business x = none) :
    businessModel declaration business x = .pair x.parts.1 rejected := by simp [businessModel, refused]

theorem accepted_business_outbox_collision_rolls_back (declaration : Declaration) (business : Business state)
    (x : Checked (Input state)) (next : Checked state) (accepted : businessStep business x = some next)
    (receipt : Checked (Receipt state))
    (occupied : lookupOptional (outbox x.parts.1) (outboxId x.parts.2) = some receipt) :
    businessModel declaration business x = .pair x.parts.1 eventConflict := by
  simp [businessModel, accepted, occupied]

theorem event_conflict_distinct_from_guard_rejection :
    (eventConflict : Checked (Result state)) ≠ rejected := by
  exact DomainTransaction.checked_right_ne_left .unit _

theorem current_authority_before_history (declaration : Declaration) (policy : DomainTransaction.Policy)
    (business : Business state) (x : Checked (Input state)) (valid : shapeValid declaration x = true)
    (revoked : authorized x = false) :
    (client declaration policy business).meaning x = .pair x.parts.1 denied := by
  simp [client_spec, model, valid, revoked]

theorem inbox_precedes_key_and_namespace (declaration : Declaration) (business : Business state)
    (x : Checked (Input state)) (valid : shapeValid declaration x = true)
    (allowed : authorized x = true) (current : currentGeneration x = true)
    (receipt : Checked (Receipt state))
    (found : lookupOptional (inbox x.parts.1) (event x.parts.2) = some receipt) :
    (client declaration .inboxFirst business).meaning x = historical false x receipt true := by
  simp [client_spec, model, valid, allowed, current, coreModel, dispatchModel, table, tableKey, eventNamespace, found]

theorem missing_inbox_key_replay_registers (declaration : Declaration) (business : Business state)
    (x : Checked (Input state)) (valid : shapeValid declaration x = true)
    (allowed : authorized x = true) (current : currentGeneration x = true)
    (absent : lookupOptional (inbox x.parts.1) (event x.parts.2) = none)
    (receipt : Checked (Receipt state))
    (found : lookupOptional (keyed x.parts.1) (key x.parts.2) = some receipt) :
    (client declaration .inboxFirst business).meaning x = historical true x receipt := by
  simp [client_spec, model, valid, allowed, current, coreModel, dispatchModel, table, tableKey, eventNamespace, absent, found]

theorem keyed_first_history_unchanged (declaration : Declaration) (business : Business state)
    (x : Checked (Input state)) (valid : shapeValid declaration x = true)
    (allowed : authorized x = true) (current : currentGeneration x = true)
    (receipt : Checked (Receipt state))
    (found : lookupOptional (keyed x.parts.1) (key x.parts.2) = some receipt)
    (same : requestIdentity receipt.parts.1 = requestIdentity (identity x.parts.2)) :
    (client declaration .keyedFirst business).meaning x = .pair x.parts.1 (replay receipt.parts.2) := by
  simp [client_spec, model, valid, allowed, current, coreModel, dispatchModel, table, tableKey,
    found, historical, same]

theorem historical_conflict_unchanged (register : Bool) (x : Checked (Input state))
    (receipt : Checked (Receipt state))
    (different : requestIdentity receipt.parts.1 ≠ requestIdentity (identity x.parts.2)) :
    historical register x receipt = .pair x.parts.1 conflict := by simp [historical, different]

theorem replay_changes_only_optional_inbox (old : Checked (State state)) (r : Checked Request)
    (result : Checked state) :
    generation (recordInbox old r result) = generation old ∧
    ordinary (recordInbox old r result) = ordinary old ∧
    businessState (recordInbox old r result) = businessState old ∧
    keyed (recordInbox old r result) = keyed old ∧ outbox (recordInbox old r result) = outbox old ∧
    audits (recordInbox old r result) = audits old := by
  simp [recordInbox, generation, ordinary, businessState, keyed, outbox, audits]

def RefusalSafe (x : Checked (Input state)) (out : Checked (Output state)) : Prop :=
  (out.parts.2 = rejected ∨ out.parts.2 = conflict ∨ out.parts.2 = denied ∨ out.parts.2 = stale ∨
    out.parts.2 = eventConflict) →
    out.parts.1 = x.parts.1

theorem historical_refusal_safe (register : Bool) (x : Checked (Input state))
    (old : Checked (Receipt state)) (eventMismatch : Bool := false) :
    RefusalSafe x (historical register x old eventMismatch) := by
  unfold historical
  split
  · intro h
    rcases h with h | h | h | h | h <;> simp [replay, rejected, conflict, denied, stale, eventConflict] at h
  · intro _; rfl

theorem business_refusal_safe (declaration : Declaration) (business : Business state) (x : Checked (Input state)) :
    RefusalSafe x (businessModel declaration business x) := by
  unfold businessModel
  split
  · intro _; rfl
  · split
    · intro h
      rcases h with h | h | h | h | h <;> simp [fresh, rejected, conflict, denied, stale, eventConflict] at h
    · intro _; rfl

theorem fresh_refusal_safe (declaration : Declaration) (business : Business state) (x : Checked (Input state)) :
    RefusalSafe x (freshModel declaration business x) := by
  exact business_refusal_safe declaration business x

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
  · exact historical_refusal_safe register x _ (eventNamespace name)

theorem core_refusal_safe (declaration : Declaration) (policy : DomainTransaction.Policy)
    (business : Business state) (x : Checked (Input state)) :
    RefusalSafe x (coreModel declaration policy business x) := by
  cases policy
  · exact dispatch_refusal_safe _ _ _ (namespace_refusal_safe _
      (dispatch_refusal_safe _ _ _ (fresh_refusal_safe declaration business))) x
  · exact dispatch_refusal_safe _ _ _ (dispatch_refusal_safe _ _ _
      (namespace_refusal_safe _ (fresh_refusal_safe declaration business))) x

theorem refusal_no_identifier_consumption (declaration : Declaration) (policy : DomainTransaction.Policy)
    (business : Business state) (x : Checked (Input state)) :
    RefusalSafe x ((client declaration policy business).meaning x) := by
  rw [client_spec]
  unfold model
  split
  · split
    · split
      · exact core_refusal_safe declaration policy business x
      · intro _; rfl
    · intro _; rfl
  · intro _; rfl

theorem absent_operation_key_does_not_consume_identifier (declaration : Declaration)
    (old : Checked (State state)) (r : Checked Request) (next : Checked state)
    (absent : key r = .left .unit) :
    keyed (commit declaration old r next) = keyed old := by
  simp [commit, keyed, absent, insertOptional, optionValue]

theorem absent_events_do_not_consume_identifiers (declaration : Declaration) (old : Checked (State state))
    (r : Checked Request) (next : Checked state) (noInbox : event r = .left .unit)
    (noOutbox : outboxId r = .left .unit) :
    inbox (commit declaration old r next) = inbox old ∧ outbox (commit declaration old r next) = outbox old := by
  simp [commit, inbox, outbox, noInbox, noOutbox, insertOptional, optionValue]

theorem unobserved_has_no_audit (declaration : Declaration) (old : Checked (State state))
    (r : Checked Request) (next : Checked state) (disabled : audited declaration = false) :
    audits (commit declaration old r next) = audits old := by simp [commit, audits, disabled]

theorem observed_audit_together (declaration : Declaration) (old : Checked (State state))
    (r : Checked Request) (next : Checked state) (enabled : audited declaration = true) :
    businessState (commit declaration old r next) = next ∧
    audits (commit declaration old r next) = cons (.pair (identity r) (.pair (businessState old) next)) (audits old) := by
  simp [commit, businessState, audits, enabled]

theorem absent_inbox_replay_does_not_insert (old : Checked (State state)) (r : Checked Request)
    (historicalResult : Checked state) (absent : event r = .left .unit) :
    recordInbox old r historicalResult = old := by
  simp [recordInbox, absent, insertOptional, optionValue, businessState, keyed, inbox, outbox, audits,
    Domain.FiniteHistoryCore.pair_eta]

theorem absence_is_not_present_zero : (Checked.left (b := BinaryNatural.type) .unit) ≠ .right BinaryNatural.zero := by
  intro impossible; cases impossible

def ledger (isInbox : Bool) (s : Checked (State state)) : Checked (Table (Receipt state)) :=
  if isInbox then inbox s else keyed s

def ledgerKey (isInbox : Bool) (r : Checked Request) : Checked Key :=
  if isInbox then event r else key r

theorem insert_optional_preserves (storage : Checked (Table item)) (id : Checked Key)
    (observed : Nat) (newValue oldValue : Checked item)
    (absent : lookupOptional storage id = none) (stored : lookup storage observed = some oldValue) :
    lookup (insertOptional storage id newValue) observed = some oldValue := by
  rcases Domain.FiniteHistoryCore.sum_cases id with ⟨u, rfl⟩ | ⟨k, rfl⟩
  · rw [Domain.FiniteHistoryCore.unit_eta u]; exact stored
  · exact DomainTransaction.insert_preserves storage (BinaryNatural.value k) observed newValue oldValue absent stored

def HistoriesPreserved (x : Checked (Input state)) (out : Checked (Output state)) : Prop :=
  ∀ isInbox k old, lookup (ledger isInbox x.parts.1) k = some old →
    lookup (ledger isInbox out.parts.1) k = some old

theorem historical_histories (register : Bool) (x : Checked (Input state))
    (receipt : Checked (Receipt state))
    (absent : register = true → lookupOptional (inbox x.parts.1) (event x.parts.2) = none)
    (eventMismatch : Bool := false) :
    HistoriesPreserved x (historical register x receipt eventMismatch) := by
  unfold historical
  split
  · cases register
    · intro isInbox k old h; exact h
    · intro isInbox k old h
      cases isInbox
      · exact h
      · exact insert_optional_preserves _ _ k _ old (absent rfl) h
  · intro isInbox k old h; exact h

theorem fresh_histories (declaration : Declaration) (business : Business state) (x : Checked (Input state))
    (noKey : lookupOptional (keyed x.parts.1) (key x.parts.2) = none)
    (noInbox : lookupOptional (inbox x.parts.1) (event x.parts.2) = none) :
    HistoriesPreserved x (freshModel declaration business x) := by
  unfold freshModel businessModel
  split
  · intro isInbox k old h; exact h
  · split
    · intro isInbox k old h
      cases isInbox
      · exact insert_optional_preserves _ _ k _ old noKey h
      · exact insert_optional_preserves _ _ k _ old noInbox h
    · intro isInbox k old h; exact h

theorem core_histories (declaration : Declaration) (policy : DomainTransaction.Policy)
    (business : Business state) (x : Checked (Input state)) :
    HistoriesPreserved x (coreModel declaration policy business x) := by
  cases policy with
  | keyedFirst =>
    simp only [coreModel, dispatchModel, table, tableKey]
    cases hk : lookupOptional (keyed x.parts.1) (key x.parts.2) with
    | some receipt => exact historical_histories false x receipt (by intro h; cases h)
    | none =>
      unfold namespaceModel
      cases lookupOptional (ordinary x.parts.1) (key x.parts.2) with
      | some value => intro isInbox k old h; exact h
      | none =>
        simp only [dispatchModel, table, tableKey]
        cases hi : lookupOptional (inbox x.parts.1) (event x.parts.2) with
        | some receipt => exact historical_histories false x receipt (by intro h; cases h) true
        | none => exact fresh_histories declaration business x hk hi
  | inboxFirst =>
    simp only [coreModel, dispatchModel, table, tableKey]
    cases hi : lookupOptional (inbox x.parts.1) (event x.parts.2) with
    | some receipt => exact historical_histories false x receipt (by intro h; cases h) true
    | none =>
      cases hk : lookupOptional (keyed x.parts.1) (key x.parts.2) with
      | some receipt => exact historical_histories true x receipt (fun _ => hi)
      | none =>
        unfold namespaceModel
        cases lookupOptional (ordinary x.parts.1) (key x.parts.2) with
        | some value => intro isInbox k old h; exact h
        | none => exact fresh_histories declaration business x hk hi

theorem model_histories (declaration : Declaration) (policy : DomainTransaction.Policy)
    (business : Business state) (x : Checked (Input state)) :
    HistoriesPreserved x (model declaration policy business x) := by
  unfold model
  split
  · split
    · split
      · exact core_histories declaration policy business x
      · intro isInbox k old h; exact h
    · intro isInbox k old h; exact h
  · intro isInbox k old h; exact h

theorem historical_not_fresh (register : Bool) (x : Checked (Input state))
    (receipt : Checked (Receipt state)) (next : Checked state) (eventMismatch : Bool := false) :
    (historical register x receipt eventMismatch).parts.2 ≠ fresh next := by
  cases eventMismatch <;> unfold historical <;>
    split <;> simp [fresh, replay, conflict, eventConflict]

theorem recorded_not_fresh (declaration : Declaration) (policy : DomainTransaction.Policy)
    (business : Business state) (x : Checked (Input state)) (isInbox : Bool)
    (receipt : Checked (Receipt state))
    (stored : lookupOptional (ledger isInbox x.parts.1) (ledgerKey isInbox x.parts.2) = some receipt)
    (next : Checked state) : (model declaration policy business x).parts.2 ≠ fresh next := by
  unfold model
  split
  · split
    · split
      · cases isInbox <;> simp only [ledger, ledgerKey, Bool.false_eq_true, ↓reduceIte] at stored <;> cases policy
        · simpa only [coreModel, dispatchModel, table, tableKey, eventNamespace, stored] using
            historical_not_fresh false x receipt next
        · simp only [coreModel, dispatchModel, table, tableKey, stored]
          cases lookupOptional (inbox x.parts.1) (event x.parts.2) with
          | some prior => exact historical_not_fresh false x prior next true
          | none => exact historical_not_fresh true x receipt next
        · simp only [coreModel, dispatchModel, table, tableKey]
          cases lookupOptional (keyed x.parts.1) (key x.parts.2) with
          | some prior => exact historical_not_fresh false x prior next
          | none =>
            unfold namespaceModel
            cases lookupOptional (ordinary x.parts.1) (key x.parts.2) with
            | some value => simp [conflict, fresh]
            | none => simpa only [dispatchModel, table, tableKey, eventNamespace, stored] using historical_not_fresh false x receipt next true
        · simpa only [coreModel, dispatchModel, table, tableKey, eventNamespace, stored] using
            historical_not_fresh false x receipt next true
      · simp [stale, fresh]
    · simp [denied, fresh]
  · simp [rejected, fresh]

/-- Legal traces exclude restore, ledger deletion and out-of-band DB writers. -/
inductive Trace (declaration : Declaration) (policy : DomainTransaction.Policy) (business : Business state) :
    Checked (State state) → Checked (State state) → Prop where
  | refl (old) : Trace declaration policy business old old
  | step (old : Checked (State state)) (r : Checked Request) :
      Trace declaration policy business old (model declaration policy business (.pair old r)).parts.1
  | trans {a b c} : Trace declaration policy business a b → Trace declaration policy business b c →
      Trace declaration policy business a c

theorem trace_preserves_receipt (declaration : Declaration) (policy : DomainTransaction.Policy)
    (business : Business state) {before after : Checked (State state)}
    (trace : Trace declaration policy business before after) (isInbox : Bool)
    (k : Nat) (receipt : Checked (Receipt state)) :
    lookup (ledger isInbox before) k = some receipt → lookup (ledger isInbox after) k = some receipt := by
  induction trace with
  | refl => exact id
  | step old r => exact model_histories declaration policy business (.pair old r) isInbox k receipt
  | trans first second ih₁ ih₂ => exact fun h => ih₂ (ih₁ h)

theorem commit_records_present_identifier (declaration : Declaration) (old : Checked (State state))
    (r : Checked Request) (next : Checked state) (isInbox : Bool) (id : Checked BinaryNatural.type)
    (present : ledgerKey isInbox r = .right id) :
    lookup (ledger isInbox (commit declaration old r next)) (BinaryNatural.value id) =
      some (.pair (identity r) next) := by
  cases isInbox <;> simp_all [ledgerKey, ledger, commit, keyed, inbox, insertOptional, optionValue, lookup_insert]

/-- Exactly-once requires a present key OR inbox ID, never an absence sentinel. -/
theorem at_most_once_fresh (declaration : Declaration) (policy : DomainTransaction.Policy)
    (business : Business state) (old : Checked (State state)) (r : Checked Request) (next : Checked state)
    (after : Checked (State state)) (trace : Trace declaration policy business (commit declaration old r next) after)
    (isInbox : Bool) (id : Checked BinaryNatural.type) (present : ledgerKey isInbox r = .right id)
    (retry : Checked Request) (same : ledgerKey isInbox retry = .right id) (again : Checked state) :
    ((client declaration policy business).meaning (.pair after retry)).parts.2 ≠ fresh again := by
  rw [client_spec]
  apply recorded_not_fresh declaration policy business (.pair after retry) isInbox (.pair (identity r) next)
  have recorded := commit_records_present_identifier declaration old r next isInbox id present
  have preserved := trace_preserves_receipt declaration policy business trace isInbox (BinaryNatural.value id)
    (.pair (identity r) next) recorded
  simpa [lookupOptional, optionValue, same] using preserved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem transfer_silent (declaration : Declaration) (policy : DomainTransaction.Policy) :
    Native.Effects.codeAllowed PureWorld.permissions (Native.compile (client declaration policy transfer).code) = true := by
  cases declaration <;> cases policy <;> rfl

def publication (declaration : Declaration) (policy : DomainTransaction.Policy) :
    Term [State Balances, Request] eventTy [] (Result Balances) :=
  AtomicPreparation.code (client declaration policy transfer) (transfer_silent declaration policy)

theorem executes (declaration : Declaration) (policy : DomainTransaction.Policy)
    (world : World [State Balances, Request] eventTy) (extraSteps extraCells : Nat) :
    evaluate ((client declaration policy transfer).steps (AtomicPreparation.input world) + 19 + extraSteps)
      ((client declaration policy transfer).cells (AtomicPreparation.input world) + 14 + extraCells)
      (publication declaration policy) Environment.empty world =
      .success ((client declaration policy transfer).meaning (AtomicPreparation.input world)).parts.2
        (AtomicPreparation.commit world ((client declaration policy transfer).meaning (AtomicPreparation.input world)).parts.1)
        extraSteps extraCells :=
  AtomicPreparation.executes (client declaration policy transfer) (transfer_silent declaration policy) world extraSteps extraCells

theorem before_put_exhaustion (declaration : Declaration) (policy : DomainTransaction.Policy)
    (world : World [State Balances, Request] eventTy) :
    evaluate ((client declaration policy transfer).steps (AtomicPreparation.input world) + 14)
      ((client declaration policy transfer).cells (AtomicPreparation.input world) + 14)
      (publication declaration policy) Environment.empty world = .resource .steps world 0 4 :=
  AtomicPreparation.before_put_exhaustion (client declaration policy transfer) (transfer_silent declaration policy) world

theorem after_put_exhaustion (declaration : Declaration) (policy : DomainTransaction.Policy)
    (world : World [State Balances, Request] eventTy) :
    evaluate ((client declaration policy transfer).steps (AtomicPreparation.input world) + 15)
      ((client declaration policy transfer).cells (AtomicPreparation.input world) + 14)
      (publication declaration policy) Environment.empty world = .resource .steps
        (AtomicPreparation.commit world ((client declaration policy transfer).meaning (AtomicPreparation.input world)).parts.1) 0 2 :=
  AtomicPreparation.after_put_exhaustion (client declaration policy transfer) (transfer_silent declaration policy) world

theorem publication_credit_refusal (declaration : Declaration) (policy : DomainTransaction.Policy)
    (world : World [State Balances, Request] eventTy) :
    evaluate ((client declaration policy transfer).steps (AtomicPreparation.input world) + 19)
      ((client declaration policy transfer).cells (AtomicPreparation.input world) + 11)
      (publication declaration policy) Environment.empty world = .resource .cells world 4 1 :=
  AtomicPreparation.publication_credit_refusal (client declaration policy transfer) (transfer_silent declaration policy) world

def provenance (id : Checked Identity) : Checked TransactionData.Provenance :=
  .pair id.parts.2.parts.1 id.parts.2.parts.2.parts.1

def provenanceFunction : PureFunction Identity TransactionData.Provenance :=
  (pair (first (second (ref .zero))) (first (second (second (ref .zero))))).toFunction

def disclose (item : Ty) :
    PureFunction (.product (Input state) (.product Identity item)) (.option (.product Identity item)) :=
  let guard := (DomainAuthority.both (call authority (first (ref .zero)))
    (call TransactionData.provenanceEquality.compare
      (pair (call provenanceFunction (first (second (ref .zero))))
        (call provenanceFunction (identityT (second (first (ref .zero)))))))).toFunction
  choose guard (right (second (ref .zero))).toFunction
    (literal (Checked.left (b := .product Identity item) .unit)).toFunction

theorem disclose_spec (x : Checked (Input state)) (record : Checked (.product Identity item)) :
    (disclose item).meaning (.pair x record) = Library.optional
      (if authorized x && decide (provenance record.parts.1 = provenance (identity x.parts.2))
       then some record else none) := by
  simp only [disclose, choose_spec, toFunction_meaning, DomainAuthority.both_value,
    call_value, pair_value, first_value, second_value, ref_value, Environment.cons,
    Checked.parts_pair, authority_spec, identityT, provenanceFunction,
    TransactionData.provenanceEquality.correct, DomainAuthority.truth_boolean, right_value, literal_value]
  have conditional (condition : Bool) :
      (if condition then Checked.right (a := .unit) record else .left .unit) =
        Library.optional (if condition then some record else none) := by
    cases condition <;> rfl
  exact conditional (authorized x && decide (provenance record.parts.1 = provenance (identity x.parts.2)))

def readOutbox : PureFunction (Input state) (.option (Receipt state)) :=
  choose authority
    (select (find .outbox) (literal (Checked.left (b := Receipt state) .unit)).toFunction (disclose state))
    (literal (Checked.left (b := Receipt state) .unit)).toFunction

theorem readOutbox_spec (x : Checked (Input state)) :
    readOutbox.meaning x = if authorized x then
      match lookupOptional (outbox x.parts.1) (outboxId x.parts.2) with
      | none => .left .unit
      | some record => Library.optional
          (if decide (provenance record.parts.1 = provenance (identity x.parts.2)) then some record else none)
      else .left .unit := by
  rw [readOutbox, choose_spec, authority_spec, DomainAuthority.truth_boolean]
  cases allowed : authorized x with
  | false => rfl
  | true =>
    simp only [↓reduceIte, select_spec, find_spec, table, tableKey]
    cases h : lookupOptional (outbox x.parts.1) (outboxId x.parts.2) <;>
      simp [h, disclose_spec, allowed, toFunction_meaning, literal_value]

theorem transfer_conserved_and_bounded (x : Checked (.product Balances Identity))
    (next : Checked Balances) (accepted : transfer.meaning x = Library.optional (some next)) :
    BinaryNatural.value next.parts.1 + BinaryNatural.value next.parts.2 =
      BinaryNatural.value x.parts.1.parts.1 + BinaryNatural.value x.parts.1.parts.2 ∧
    BinaryNatural.value next.parts.1 ≤ DomainTransaction.moneyLimit ∧
    BinaryNatural.value next.parts.2 ≤ DomainTransaction.moneyLimit ∧
    BinaryNatural.value next.parts.1 ≤ DomainTransaction.signedLimit ∧
    BinaryNatural.value next.parts.2 ≤ DomainTransaction.signedLimit := by
  rw [transfer_spec] at accepted
  exact DomainTransaction.accepted_transfer_laws _ next accepted

def FreshSound (declaration : Declaration) (business : Business state)
    (x : Checked (Input state)) (out : Checked (Output state)) : Prop :=
  ∀ next, out.parts.2 = fresh next →
    businessStep business x = some next ∧ out.parts.1 = commit declaration x.parts.1 x.parts.2 next

theorem historical_fresh_sound (declaration : Declaration) (business : Business state)
    (register : Bool) (x : Checked (Input state)) (old : Checked (Receipt state))
    (eventMismatch : Bool := false) :
    FreshSound declaration business x (historical register x old eventMismatch) := by
  intro next observed
  exact False.elim (historical_not_fresh register x old next eventMismatch observed)

theorem business_fresh_sound (declaration : Declaration) (business : Business state) (x : Checked (Input state)) :
    FreshSound declaration business x (businessModel declaration business x) := by
  intro next observed
  cases step : businessStep business x with
  | none => simp [businessModel, step, rejected, fresh] at observed
  | some value =>
    cases free : lookupOptional (outbox x.parts.1) (outboxId x.parts.2) with
    | some record => simp [businessModel, step, free, eventConflict, fresh] at observed
    | none =>
      have same : value = next := by simpa [businessModel, step, free, fresh] using observed
      subst value
      simp [businessModel, step, free]

theorem fresh_fresh_sound (declaration : Declaration) (business : Business state) (x : Checked (Input state)) :
    FreshSound declaration business x (freshModel declaration business x) := by
  exact business_fresh_sound declaration business x

theorem namespace_fresh_sound (declaration : Declaration) (business : Business state)
    (continuation : Checked (Input state) → Checked (Output state))
    (sound : ∀ x, FreshSound declaration business x (continuation x)) (x : Checked (Input state)) :
    FreshSound declaration business x (namespaceModel continuation x) := by
  unfold namespaceModel
  split
  · exact sound x
  · intro next observed; simp [conflict, fresh] at observed

theorem dispatch_fresh_sound (declaration : Declaration) (business : Business state)
    (name : TableName) (register : Bool) (continuation : Checked (Input state) → Checked (Output state))
    (sound : ∀ x, FreshSound declaration business x (continuation x)) (x : Checked (Input state)) :
    FreshSound declaration business x (dispatchModel name register continuation x) := by
  unfold dispatchModel
  split
  · exact sound x
  · exact historical_fresh_sound declaration business register x _ (eventNamespace name)

theorem core_fresh_sound (declaration : Declaration) (policy : DomainTransaction.Policy)
    (business : Business state) (x : Checked (Input state)) :
    FreshSound declaration business x (coreModel declaration policy business x) := by
  cases policy
  · exact dispatch_fresh_sound declaration business _ _ _ (namespace_fresh_sound declaration business _
      (dispatch_fresh_sound declaration business _ _ _ (fresh_fresh_sound declaration business))) x
  · exact dispatch_fresh_sound declaration business _ _ _ (dispatch_fresh_sound declaration business _ _ _
      (namespace_fresh_sound declaration business _ (fresh_fresh_sound declaration business))) x

theorem client_fresh_sound (declaration : Declaration) (policy : DomainTransaction.Policy)
    (business : Business state) (x : Checked (Input state)) :
    FreshSound declaration business x ((client declaration policy business).meaning x) := by
  rw [client_spec]
  unfold model
  split
  · split
    · split
      · exact core_fresh_sound declaration policy business x
      · intro next observed; simp [stale, fresh] at observed
    · intro next observed; simp [denied, fresh] at observed
  · intro next observed; simp [rejected, fresh] at observed

theorem client_transfer_conserved_and_bounded (declaration : Declaration) (policy : DomainTransaction.Policy)
    (x : Checked (Input Balances)) (next : Checked Balances)
    (accepted : ((client declaration policy transfer).meaning x).parts.2 = fresh next) :
    ((client declaration policy transfer).meaning x).parts.1 = commit declaration x.parts.1 x.parts.2 next ∧
    BinaryNatural.value next.parts.1 + BinaryNatural.value next.parts.2 =
      BinaryNatural.value (businessState x.parts.1).parts.1 + BinaryNatural.value (businessState x.parts.1).parts.2 ∧
    BinaryNatural.value next.parts.1 ≤ DomainTransaction.moneyLimit ∧
    BinaryNatural.value next.parts.2 ≤ DomainTransaction.moneyLimit ∧
    BinaryNatural.value next.parts.1 ≤ DomainTransaction.signedLimit ∧
    BinaryNatural.value next.parts.2 ≤ DomainTransaction.signedLimit := by
  obtain ⟨callback, publication⟩ := client_fresh_sound declaration policy transfer x next accepted
  refine ⟨publication, transfer_conserved_and_bounded (.pair (businessState x.parts.1) (identity x.parts.2)) next ?_⟩
  have encoded := optional_optionValue
    (transfer.meaning (.pair (businessState x.parts.1) (identity x.parts.2)))
  change optionValue (transfer.meaning (.pair (businessState x.parts.1) (identity x.parts.2))) = some next at callback
  rw [callback] at encoded
  exact encoded.symm

theorem policies_agree_fresh (declaration : Declaration) (business : Business state) (x : Checked (Input state))
    (noKey : lookupOptional (keyed x.parts.1) (key x.parts.2) = none)
    (noInbox : lookupOptional (inbox x.parts.1) (event x.parts.2) = none)
    (noOrdinary : lookupOptional (ordinary x.parts.1) (key x.parts.2) = none) :
    (client declaration .keyedFirst business).meaning x = (client declaration .inboxFirst business).meaning x := by
  simp [client_spec, model, coreModel, dispatchModel, namespaceModel, table, tableKey, noKey, noInbox, noOrdinary]

theorem policies_agree_recorded (declaration : Declaration) (business : Business state)
    (x : Checked (Input state)) (receipt : Checked (Receipt state))
    (atKey : lookupOptional (keyed x.parts.1) (key x.parts.2) = some receipt)
    (atInbox : lookupOptional (inbox x.parts.1) (event x.parts.2) = some receipt)
    (sameRequest : requestIdentity receipt.parts.1 = requestIdentity (identity x.parts.2)) :
    (client declaration .keyedFirst business).meaning x = (client declaration .inboxFirst business).meaning x := by
  simp [client_spec, model, coreModel, dispatchModel, table, tableKey, atKey, atInbox, historical, sameRequest]

theorem optional_collector_independence (declaration : Declaration) (policy : DomainTransaction.Policy)
    (first second : World [State Balances, Request] eventTy)
    (sameInputs : AtomicPreparation.input first = AtomicPreparation.input second) :
    (client declaration policy transfer).meaning (AtomicPreparation.input first) =
      (client declaration policy transfer).meaning (AtomicPreparation.input second) := by rw [sameInputs]

theorem publication_preserves_collector (world : World [State Balances, Request] eventTy)
    (next : Checked (State Balances)) :
    (AtomicPreparation.commit world next).eventsRev = world.eventsRev :=
  AtomicPreparation.commit_events world next

end Ral.SourceTransaction
