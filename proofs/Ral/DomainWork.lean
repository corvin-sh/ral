import Ral.WorkData
import Ral.BinaryNaturalAdd

namespace Ral.DomainWork

open PureTerm

abbrev SnapshotTy : Ty := (.product Library.BinaryNatural.type (.product Library.BinaryNatural.type (.product Library.BinaryNatural.type (.product Library.BinaryNatural.type (.product Library.BinaryNatural.type (.product Library.BinaryNatural.type (.product Library.BinaryNatural.type (.product Library.BinaryNatural.type (.product Library.BinaryNatural.type (.product Library.BinaryNatural.type (.product Library.BinaryNatural.type (.product Library.BinaryNatural.type (.product Library.BinaryNatural.type (.product Library.BinaryNatural.type (.product Library.BinaryNatural.type (.product Library.BinaryNatural.type (.product Library.BinaryNatural.type (.product Library.BinaryNatural.type (.product Library.BinaryNatural.type (.product Library.BinaryNatural.type Library.BinaryNatural.type))))))))))))))))))))
abbrev RequestTy : Ty := (.product Library.BinaryNatural.type (.product Library.BinaryNatural.type (.product Library.BinaryNatural.type (.product Library.BinaryNatural.type (.product Library.BinaryNatural.type (.product Library.BinaryNatural.type (.product Library.BinaryNatural.type (.product Library.BinaryNatural.type (.product Library.BinaryNatural.type (.product Library.BinaryNatural.type (.product Library.BinaryNatural.type Library.BinaryNatural.type)))))))))))
abbrev CoreInput := Ty.product SnapshotTy (.product RequestTy (.list SnapshotTy))
abbrev Input := Ty.product DomainAuthority.Facts CoreInput
abbrev Result := Ty.sum .unit
  (.sum (.product .nat SnapshotTy) (.product SnapshotTy (.option SnapshotTy)))

def encode (s : Snapshot) : Checked SnapshotTy :=
  (.pair (Library.BinaryNatural.encode s.tenant) (.pair (Library.BinaryNatural.encode s.subject) (.pair (Library.BinaryNatural.encode s.name) (.pair (Library.BinaryNatural.encode s.key) (.pair (Library.BinaryNatural.encode s.target) (.pair (Library.BinaryNatural.encode s.ordinal) (.pair (Library.BinaryNatural.encode s.payload) (.pair (Library.BinaryNatural.encode s.version) (.pair (Library.BinaryNatural.encode s.generation) (.pair (Library.BinaryNatural.encode s.kind) (.pair (Library.BinaryNatural.encode s.status) (.pair (Library.BinaryNatural.encode s.token) (.pair (Library.BinaryNatural.encode s.expires) (.pair (Library.BinaryNatural.encode s.attempts) (.pair (Library.BinaryNatural.encode s.maxAttempts) (.pair (Library.BinaryNatural.encode s.due) (.pair (Library.BinaryNatural.encode s.checkpoint) (.pair (Library.BinaryNatural.encode s.origin) (.pair (Library.BinaryNatural.encode s.cycle) (.pair (Library.BinaryNatural.encode s.period) (Library.BinaryNatural.encode s.id)))))))))))))))))))))
def decode (s : Checked SnapshotTy) : Snapshot :=
  ⟨Library.BinaryNatural.value s.parts.1,
    Library.BinaryNatural.value s.parts.2.parts.1,
    Library.BinaryNatural.value s.parts.2.parts.2.parts.1,
    Library.BinaryNatural.value s.parts.2.parts.2.parts.2.parts.1,
    Library.BinaryNatural.value s.parts.2.parts.2.parts.2.parts.2.parts.1,
    Library.BinaryNatural.value s.parts.2.parts.2.parts.2.parts.2.parts.2.parts.1,
    Library.BinaryNatural.value s.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.1,
    Library.BinaryNatural.value s.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.1,
    Library.BinaryNatural.value s.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.1,
    Library.BinaryNatural.value s.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.1,
    Library.BinaryNatural.value s.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.1,
    Library.BinaryNatural.value s.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.1,
    Library.BinaryNatural.value s.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.1,
    Library.BinaryNatural.value s.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.1,
    Library.BinaryNatural.value s.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.1,
    Library.BinaryNatural.value s.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.1,
    Library.BinaryNatural.value s.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.1,
    Library.BinaryNatural.value s.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.1,
    Library.BinaryNatural.value s.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.1,
    Library.BinaryNatural.value s.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.1,
    Library.BinaryNatural.value s.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2⟩
def encodeRequest (r : Request) : Checked RequestTy :=
  (.pair (Library.BinaryNatural.encode r.tenant) (.pair (Library.BinaryNatural.encode r.subject) (.pair (Library.BinaryNatural.encode r.history) (.pair (Library.BinaryNatural.encode r.currentHistory) (.pair (Library.BinaryNatural.encode r.version) (.pair (Library.BinaryNatural.encode r.token) (.pair (Library.BinaryNatural.encode r.now) (.pair (Library.BinaryNatural.encode r.leaseBase) (.pair (Library.BinaryNatural.encode r.duration) (.pair (Library.BinaryNatural.encode r.delay) (.pair (Library.BinaryNatural.encode r.checkpoint) (Library.BinaryNatural.encode r.finalNow))))))))))))
def decodeRequest (r : Checked RequestTy) : Request :=
  ⟨Library.BinaryNatural.value r.parts.1,
    Library.BinaryNatural.value r.parts.2.parts.1,
    Library.BinaryNatural.value r.parts.2.parts.2.parts.1,
    Library.BinaryNatural.value r.parts.2.parts.2.parts.2.parts.1,
    Library.BinaryNatural.value r.parts.2.parts.2.parts.2.parts.2.parts.1,
    Library.BinaryNatural.value r.parts.2.parts.2.parts.2.parts.2.parts.2.parts.1,
    Library.BinaryNatural.value r.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.1,
    Library.BinaryNatural.value r.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.1,
    Library.BinaryNatural.value r.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.1,
    Library.BinaryNatural.value r.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.1,
    Library.BinaryNatural.value r.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.1,
    Library.BinaryNatural.value r.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2⟩

@[simp] theorem decode_encode (s : Snapshot) : decode (encode s) = s := by
  cases s
  simp only [decode, encode, Checked.parts_pair, Library.BinaryNatural.value_encode]
@[simp] theorem decodeRequest_encodeRequest (r : Request) : decodeRequest (encodeRequest r) = r := by
  cases r
  simp only [decodeRequest, encodeRequest, Checked.parts_pair, Library.BinaryNatural.value_encode]

def encodeOutcome : Outcome → Checked Result
  | .denied => .left .unit
  | .rejected reason s => .right (.left (.pair (.nat reason) (encode s)))
  | .prepared s intent => .right (.right (.pair (encode s)
      (Library.optional (intent.map (fun i => encode i.source)))))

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

private def number (n : Nat) : PureFunction a Library.BinaryNatural.type :=
  constant (Library.BinaryNatural.encode n)
private def eqNumber (f g : PureFunction a Library.BinaryNatural.type) : PureFunction a .boolean :=
  (fork f g).compose Library.BinaryNatural.equal
private def leNumber (f g : PureFunction a Library.BinaryNatural.type) : PureFunction a .boolean :=
  (fork f g).compose Library.BinaryNatural.lessEqual
private def addNumber (f g : PureFunction a Library.BinaryNatural.type) :
    PureFunction a Library.BinaryNatural.type :=
  (fork f g).compose Library.BinaryNaturalAdd.add

@[simp] private theorem choose_eq (f g : PureFunction a Library.BinaryNatural.type)
    (yes no : PureFunction a b) (x : Checked a) :
    (choose (eqNumber f g) yes no).meaning x =
      if Library.BinaryNatural.value (f.meaning x) = Library.BinaryNatural.value (g.meaning x)
      then yes.meaning x else no.meaning x := by
  apply choose_spec
  simp only [eqNumber, PureFunction.compose_meaning, fork_spec]
  rw [Library.BinaryNatural.equal_values]
  congr 1

@[simp] private theorem choose_le (f g : PureFunction a Library.BinaryNatural.type)
    (yes no : PureFunction a b) (x : Checked a) :
    (choose (leNumber f g) yes no).meaning x =
      if Library.BinaryNatural.value (f.meaning x) ≤ Library.BinaryNatural.value (g.meaning x)
      then yes.meaning x else no.meaning x := by
  apply choose_spec
  simp only [leNumber, PureFunction.compose_meaning, fork_spec]
  exact Library.BinaryNatural.lessEqual_checked _ _

@[simp] private theorem addNumber_spec (f g : PureFunction a Library.BinaryNatural.type)
    (x : Checked a) :
    (addNumber f g).meaning x = Library.BinaryNatural.encode
      (Library.BinaryNatural.value (f.meaning x) + Library.BinaryNatural.value (g.meaning x)) := by
  simp only [addNumber, PureFunction.compose_meaning, fork_spec]
  exact Library.BinaryNaturalAdd.add_checked _ _

private def fieldCode : Field → PureFunction SnapshotTy Library.BinaryNatural.type
  | .tenant => (first (ref .zero)).toFunction
  | .subject => (first (second (ref .zero))).toFunction
  | .name => (first (second (second (ref .zero)))).toFunction
  | .key => (first (second (second (second (ref .zero))))).toFunction
  | .target => (first (second (second (second (second (ref .zero)))))).toFunction
  | .ordinal => (first (second (second (second (second (second (ref .zero))))))).toFunction
  | .payload => (first (second (second (second (second (second (second (ref .zero)))))))).toFunction
  | .version => (first (second (second (second (second (second (second (second (ref .zero))))))))).toFunction
  | .generation => (first (second (second (second (second (second (second (second (second (ref .zero)))))))))).toFunction
  | .kind => (first (second (second (second (second (second (second (second (second (second (ref .zero))))))))))).toFunction
  | .status => (first (second (second (second (second (second (second (second (second (second (second (ref .zero)))))))))))).toFunction
  | .token => (first (second (second (second (second (second (second (second (second (second (second (second (ref .zero))))))))))))).toFunction
  | .expires => (first (second (second (second (second (second (second (second (second (second (second (second (second (ref .zero)))))))))))))).toFunction
  | .attempts => (first (second (second (second (second (second (second (second (second (second (second (second (second (second (ref .zero))))))))))))))).toFunction
  | .maxAttempts => (first (second (second (second (second (second (second (second (second (second (second (second (second (second (second (ref .zero)))))))))))))))).toFunction
  | .due => (first (second (second (second (second (second (second (second (second (second (second (second (second (second (second (second (ref .zero))))))))))))))))).toFunction
  | .checkpoint => (first (second (second (second (second (second (second (second (second (second (second (second (second (second (second (second (second (ref .zero)))))))))))))))))).toFunction
  | .origin => (first (second (second (second (second (second (second (second (second (second (second (second (second (second (second (second (second (second (ref .zero))))))))))))))))))).toFunction
  | .cycle => (first (second (second (second (second (second (second (second (second (second (second (second (second (second (second (second (second (second (second (ref .zero)))))))))))))))))))).toFunction
  | .period => (first (second (second (second (second (second (second (second (second (second (second (second (second (second (second (second (second (second (second (second (ref .zero))))))))))))))))))))).toFunction
  | .id => (second (second (second (second (second (second (second (second (second (second (second (second (second (second (second (second (second (second (second (second (ref .zero))))))))))))))))))))).toFunction
private def requestFieldCode : RequestField → PureFunction RequestTy Library.BinaryNatural.type
  | .tenant => (first (ref .zero)).toFunction
  | .subject => (first (second (ref .zero))).toFunction
  | .history => (first (second (second (ref .zero)))).toFunction
  | .currentHistory => (first (second (second (second (ref .zero))))).toFunction
  | .version => (first (second (second (second (second (ref .zero)))))).toFunction
  | .token => (first (second (second (second (second (second (ref .zero))))))).toFunction
  | .now => (first (second (second (second (second (second (second (ref .zero)))))))).toFunction
  | .leaseBase => (first (second (second (second (second (second (second (second (ref .zero))))))))).toFunction
  | .duration => (first (second (second (second (second (second (second (second (second (ref .zero)))))))))).toFunction
  | .delay => (first (second (second (second (second (second (second (second (second (second (ref .zero))))))))))).toFunction
  | .checkpoint => (first (second (second (second (second (second (second (second (second (second (second (ref .zero)))))))))))).toFunction
  | .finalNow => (second (second (second (second (second (second (second (second (second (second (second (ref .zero)))))))))))).toFunction

set_option maxHeartbeats 1000000 in
@[simp] private theorem fieldCode_spec (f : Field) (x : Checked SnapshotTy) :
    (fieldCode f).meaning x = Library.BinaryNatural.encode (get (decode x) f) := by
  cases f <;>
    simp only [fieldCode, toFunction_meaning, first_value, second_value, ref_value,
      Environment.cons, decode, get] <;>
    exact (Library.BinaryNatural.encode_value _).symm
set_option maxHeartbeats 1000000 in
@[simp] private theorem requestFieldCode_spec (f : RequestField) (x : Checked RequestTy) :
    (requestFieldCode f).meaning x = Library.BinaryNatural.encode (requestGet (decodeRequest x) f) := by
  cases f <;>
    simp only [requestFieldCode, toFunction_meaning, first_value, second_value, ref_value,
      Environment.cons, decodeRequest, requestGet] <;>
    exact (Library.BinaryNatural.encode_value _).symm

private def leftField (f : Field) : PureFunction (.product SnapshotTy SnapshotTy) Library.BinaryNatural.type :=
  ((first (ref .zero)).toFunction).compose (fieldCode f)
private def rightField (f : Field) : PureFunction (.product SnapshotTy SnapshotTy) Library.BinaryNatural.type :=
  ((second (ref .zero)).toFunction).compose (fieldCode f)

@[simp] private theorem leftField_spec (f : Field) (x : Checked (.product SnapshotTy SnapshotTy)) :
    (leftField f).meaning x = Library.BinaryNatural.encode (get (decode x.parts.1) f) := by
  exact fieldCode_spec f x.parts.1
@[simp] private theorem rightField_spec (f : Field) (x : Checked (.product SnapshotTy SnapshotTy)) :
    (rightField f).meaning x = Library.BinaryNatural.encode (get (decode x.parts.2) f) := by
  exact fieldCode_spec f x.parts.2

private def predecessorCode : PureFunction (.product SnapshotTy SnapshotTy) .boolean :=
  choose (eqNumber (rightField .tenant) (leftField .tenant))
    (choose (eqNumber (rightField .subject) (leftField .subject))
      (choose (eqNumber (rightField .name) (leftField .name))
        (choose (eqNumber (rightField .key) (leftField .key))
          (choose (leNumber (addNumber (rightField .ordinal) (number 1)) (leftField .ordinal))
            (choose (eqNumber (rightField .status) (number 0)) (constant (Library.boolean true))
              (choose (eqNumber (rightField .status) (number 1)) (constant (Library.boolean true))
                (constant (Library.boolean false))))
            (constant (Library.boolean false)))
          (constant (Library.boolean false)))
        (constant (Library.boolean false)))
      (constant (Library.boolean false)))
    (constant (Library.boolean false))

private theorem boolean_if (p : Prop) [Decidable p] (a b : Bool) :
    Library.boolean (if p then a else b) = if p then Library.boolean a else Library.boolean b := by
  by_cases h : p <;> simp [h]

private theorem predecessorCode_spec (x : Checked (.product SnapshotTy SnapshotTy)) :
    predecessorCode.meaning x = Library.boolean (predecessor (decode x.parts.1) (decode x.parts.2)) := by
  simp only [predecessorCode, choose_eq, choose_le, leftField_spec, rightField_spec,
    addNumber_spec, number, constant_spec, Library.BinaryNatural.value_encode, get, predecessor, boolean_if]

private def disjunction : PureFunction (.product .boolean .boolean) .boolean :=
  (cases (first (ref .zero)) (literal (Library.boolean true))
    (second (ref (.successor .zero)))).toFunction

private theorem disjunction_spec (a b : Bool) :
    disjunction.meaning (.pair (Library.boolean a) (Library.boolean b)) = Library.boolean (a || b) := by
  cases a <;> rfl

private def blockedBody : PureTerm
    (.sum .unit (.product SnapshotTy .boolean) :: [.product SnapshotTy (.list SnapshotTy)]) .boolean :=
  cases (ref .zero) (literal (Library.boolean false))
    (call disjunction (pair
      (call predecessorCode (pair (first (ref (.successor (.successor .zero)))) (first (ref .zero))))
      (second (ref .zero))))

private def blockedCode : PureFunction (.product SnapshotTy (.list SnapshotTy)) .boolean :=
  (sequenceFold (second (ref .zero)) blockedBody).toFunction

set_option maxHeartbeats 1000000 in
private theorem blocked_loop (env : Environment [.product SnapshotTy (.list SnapshotTy)])
    (rows : List (Checked SnapshotTy)) :
    (sequenceFoldRun blockedBody env rows).value =
      Library.boolean ((rows.map decode).any (predecessor (decode (env .zero).parts.1))) := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
      simp only [blockedBody] at ih
      simp only [sequenceFoldRun, blockedBody, cases_value, call_value, pair_value,
        first_value, second_value, ref_value, Environment.cons,
        Checked.branch_right, Checked.parts_pair]
      rw [predecessorCode_spec, ih, disjunction_spec]
      rfl

private theorem blockedCode_spec (x : Checked (.product SnapshotTy (.list SnapshotTy))) :
    blockedCode.meaning x = Library.boolean
      (blocked (decode x.parts.1) ((Library.sequenceValues x.parts.2).map decode)) := by
  exact blocked_loop (Environment.empty.cons x) (Library.sequenceValues x.parts.2)

private def old : PureFunction CoreInput SnapshotTy := (first (ref .zero)).toFunction
private def queueRows : PureFunction CoreInput (.list SnapshotTy) := (second (second (ref .zero))).toFunction
private def orderTest : PureFunction CoreInput .boolean := (fork old queueRows).compose blockedCode

private def expressionTerm (e : Expression) {context : List Ty} (address : Var context CoreInput) :
    PureTerm context Library.BinaryNatural.type :=
  match e with
  | .state f => call (fieldCode f) (first (ref address))
  | .request f => call (requestFieldCode f) (first (second (ref address)))
  | .literal n => literal (Library.BinaryNatural.encode n)
  | .add a b => call Library.BinaryNaturalAdd.add (pair (expressionTerm a address) (expressionTerm b address))

private theorem expressionTerm_spec (e : Expression) {context : List Ty}
    (address : Var context CoreInput) (env : Environment context) :
    ((expressionTerm e address).run env).value =
      Library.BinaryNatural.encode (expression (decode (env address).parts.1) (decodeRequest (env address).parts.2.parts.1) e) := by
  induction e with
  | state f => exact fieldCode_spec f (env address).parts.1
  | request f => exact requestFieldCode_spec f (env address).parts.2.parts.1
  | literal n => rfl
  | add a b iha ihb =>
      simp only [expressionTerm, call_value, pair_value, iha, ihb, Library.BinaryNaturalAdd.add_spec, expression]

private def expressionCode (e : Expression) : PureFunction CoreInput Library.BinaryNatural.type :=
  (expressionTerm e .zero).toFunction

private theorem expressionCode_spec (e : Expression) (x : Checked CoreInput) :
    (expressionCode e).meaning x = Library.BinaryNatural.encode
      (expression (decode x.parts.1) (decodeRequest x.parts.2.parts.1) e) :=
  expressionTerm_spec e .zero (Environment.empty.cons x)

private def successorCode (c : Changes) : PureFunction CoreInput SnapshotTy :=
  (pair (call (expressionCode (.state .tenant)) (ref .zero))
    (pair (call (expressionCode (.state .subject)) (ref .zero))
    (pair (call (expressionCode (.state .name)) (ref .zero))
    (pair (call (expressionCode (.state .key)) (ref .zero))
    (pair (call (expressionCode (.state .target)) (ref .zero))
    (pair (call (expressionCode (.state .ordinal)) (ref .zero))
    (pair (call (expressionCode (.state .payload)) (ref .zero))
    (pair (call (expressionCode (.state .version)) (ref .zero))
    (pair (call (expressionCode (.state .generation)) (ref .zero))
    (pair (call (expressionCode (.state .kind)) (ref .zero))
    (pair (call (expressionCode c.status) (ref .zero))
    (pair (call (expressionCode c.token) (ref .zero))
    (pair (call (expressionCode c.expires) (ref .zero))
    (pair (call (expressionCode c.attempts) (ref .zero))
    (pair (call (expressionCode (.state .maxAttempts)) (ref .zero))
    (pair (call (expressionCode c.due) (ref .zero))
    (pair (call (expressionCode c.checkpoint) (ref .zero))
    (pair (call (expressionCode (.state .origin)) (ref .zero))
    (pair (call (expressionCode c.cycle) (ref .zero))
    (pair (call (expressionCode (.state .period)) (ref .zero))
      (call (expressionCode (.state .id)) (ref .zero)))))))))))))))))))))).toFunction

private theorem successorCode_spec (c : Changes) (x : Checked CoreInput) :
    (successorCode c).meaning x = encode
      (successor (decode x.parts.1) (decodeRequest x.parts.2.parts.1) c) := by
  simp only [successorCode, toFunction_meaning, pair_value, call_value, ref_value, Environment.cons,
    expressionCode_spec, expression, get, successor, encode]

private def rejectCode (reason : Nat) : PureFunction CoreInput Result :=
  (right (left (pair (literal (.nat reason)) (call (successorCode {}) (ref .zero))))).toFunction
private def prepareCode (c : Changes) (effect : Bool) : PureFunction CoreInput Result :=
  (right (right (pair (call (successorCode c) (ref .zero))
    (if effect then right (call (successorCode {}) (ref .zero)) else left (literal .unit))))).toFunction

private theorem rejectCode_spec (reason : Nat) (x : Checked CoreInput) :
    (rejectCode reason).meaning x = encodeOutcome (.rejected reason (decode x.parts.1)) := by
  change Checked.right (Checked.left (Checked.pair (.nat reason)
    ((successorCode {}).meaning x))) = _
  simp only [successorCode_spec, successor, expression, get, encodeOutcome]

private theorem successor_unchanged (s : Snapshot) (r : Request) :
    successor s r {} = s := by
  cases s
  rfl

set_option maxHeartbeats 1000000 in
private theorem prepareCode_spec (c : Changes) (effect : Bool) (x : Checked CoreInput) :
    (prepareCode c effect).meaning x = encodeOutcome
      (.prepared (successor (decode x.parts.1) (decodeRequest x.parts.2.parts.1) c)
        (if effect then some ⟨decode x.parts.1⟩ else none)) := by
  cases effect <;>
    simp only [prepareCode, Bool.false_eq_true, ite_false, ite_true,
      toFunction_meaning, right_value, left_value, pair_value, literal_value,
      call_value, ref_value, Environment.cons, successorCode_spec,
      successor_unchanged, encodeOutcome, Option.map, Library.optional]
  all_goals rfl

/-- Recursive control remains PureTerm so a branch result and its costs share
    one run. Only the complete compiled program is converted to a function. -/
def compileTerm (p : Program) {context : List Ty} (address : Var context CoreInput) :
    PureTerm context Result :=
  match p with
  | .deny => literal (.left .unit)
  | .reject reason => call (rejectCode reason) (ref address)
  | .prepare c effect => call (prepareCode c effect) (ref address)
  | .equal a b yes no =>
      cases (call (eqNumber (expressionCode a) (expressionCode b)) (ref address))
        (compileTerm yes (.successor address)) (compileTerm no (.successor address))
  | .le a b yes no =>
      cases (call (leNumber (expressionCode a) (expressionCode b)) (ref address))
        (compileTerm yes (.successor address)) (compileTerm no (.successor address))
  | .ordered yes no => cases (call orderTest (ref address))
      (compileTerm no (.successor address)) (compileTerm yes (.successor address))

def compile (p : Program) : PureFunction CoreInput Result := (compileTerm p .zero).toFunction


private theorem orderTest_spec (x : Checked CoreInput) :
    orderTest.meaning x = Library.boolean
      (blocked (decode x.parts.1) ((Library.sequenceValues x.parts.2.parts.2).map decode)) := by
  exact blockedCode_spec (.pair x.parts.1 x.parts.2.parts.2)

set_option backward.isDefEq.respectTransparency.types false in
theorem compileTerm_spec (p : Program) {context : List Ty} (address : Var context CoreInput)
    (env : Environment context) :
    ((compileTerm p address).run env).value = encodeOutcome
      (interpret (decode (env address).parts.1) (decodeRequest (env address).parts.2.parts.1)
        ((Library.sequenceValues (env address).parts.2.parts.2).map decode) p) := by
  induction p generalizing context with
  | deny => rfl
  | reject reason => exact rejectCode_spec reason (env address)
  | prepare c effect => exact prepareCode_spec c effect (env address)
  | equal a b yes no ihy ihn =>
      simp only [compileTerm, cases_value, call_value, ref_value, eqNumber,
        PureFunction.compose_meaning, fork_spec, expressionCode_spec,
        Library.BinaryNatural.equal_values, Library.BinaryNatural.value_encode]
      by_cases h : expression (decode (env address).parts.1)
          (decodeRequest (env address).parts.2.parts.1) a =
        expression (decode (env address).parts.1) (decodeRequest (env address).parts.2.parts.1) b
      all_goals simp [h, Library.boolean, Checked.branch_left, Checked.branch_right,
        ihy, ihn, Environment.cons, interpret]
  | le a b yes no ihy ihn =>
      simp only [compileTerm, cases_value, call_value, ref_value, leNumber,
        PureFunction.compose_meaning, fork_spec, expressionCode_spec,
        Library.BinaryNatural.lessEqual_checked, Library.BinaryNatural.value_encode]
      by_cases h : expression (decode (env address).parts.1)
          (decodeRequest (env address).parts.2.parts.1) a ≤
        expression (decode (env address).parts.1) (decodeRequest (env address).parts.2.parts.1) b
      all_goals simp [h, Library.boolean, Checked.branch_left, Checked.branch_right,
        ihy, ihn, Environment.cons, interpret]
  | ordered yes no ihy ihn =>
      simp only [compileTerm, cases_value, call_value, ref_value, orderTest_spec]
      cases h : blocked (decode (env address).parts.1)
        ((Library.sequenceValues (env address).parts.2.parts.2).map decode) <;>
          simp [h, Library.boolean, Checked.branch_left, Checked.branch_right,
            ihy, ihn, Environment.cons, interpret]

/-- Universal correspondence for arbitrary checked inputs, not finite testing. -/
theorem compile_spec (p : Program) (x : Checked CoreInput) :
    (compile p).meaning x = encodeOutcome
      (interpret (decode x.parts.1) (decodeRequest x.parts.2.parts.1)
        ((Library.sequenceValues x.parts.2.parts.2).map decode) p) :=
  compileTerm_spec p .zero (Environment.empty.cons x)

abbrev Kernel := Operation → PureFunction CoreInput Result
abbrev Implementation := Operation → PureFunction Input Result

def coreImplementation : Kernel := fun op => compile (program op)

theorem coreImplementation_spec (op : Operation) (x : Checked CoreInput) :
    (coreImplementation op).meaning x = encodeOutcome
      (coreTransition op (decode x.parts.1) (decodeRequest x.parts.2.parts.1)
        ((Library.sequenceValues x.parts.2.parts.2).map decode)) := compile_spec (program op) x

def combine (authority : PureFunction DomainAuthority.Facts .boolean) (kernel : Kernel) : Implementation :=
  fun op => (cases (call authority (first (ref .zero)))
    (call (kernel op) (second (ref (.successor .zero))))
    (left (literal .unit))).toFunction

def implementation : Implementation := combine DomainAuthority.authority coreImplementation

set_option backward.isDefEq.respectTransparency.types false in
private theorem combine_spec (authority : PureFunction DomainAuthority.Facts .boolean) (kernel : Kernel)
    (ha : ∀ facts, authority.meaning facts = Library.boolean (DomainAuthority.permitted facts))
    (hk : ∀ op x, (kernel op).meaning x = encodeOutcome
      (coreTransition op (decode x.parts.1) (decodeRequest x.parts.2.parts.1)
        ((Library.sequenceValues x.parts.2.parts.2).map decode)))
    (op : Operation) (x : Checked Input) :
    (combine authority kernel op).meaning x = encodeOutcome
      (transition op x.parts.1 (decode x.parts.2.parts.1) (decodeRequest x.parts.2.parts.2.parts.1)
        ((Library.sequenceValues x.parts.2.parts.2.parts.2).map decode)) := by
  simp only [combine, toFunction_meaning, cases_value, left_value, literal_value]
  simp only [call_value, first_value, second_value, ref_value, Environment.cons]
  erw [ha, hk]
  cases h : DomainAuthority.permitted x.parts.1 <;>
    simp [transition, h, Library.boolean, Checked.branch_left, Checked.branch_right, encodeOutcome]

theorem implementation_spec (op : Operation) (x : Checked Input) :
    (implementation op).meaning x = encodeOutcome
      (transition op x.parts.1 (decode x.parts.2.parts.1) (decodeRequest x.parts.2.parts.2.parts.1)
        ((Library.sequenceValues x.parts.2.parts.2.parts.2).map decode)) :=
  combine_spec _ _ DomainAuthority.authority_spec coreImplementation_spec op x

def kernelDefinition : Module.Definition Kernel := ⟨⟨"domain.work.kernel", 1⟩, coreImplementation⟩
def kernelSpecification : Module.Specification Kernel :=
  ⟨kernelDefinition.identity, fun kernel => ∀ op x, (kernel op).meaning x = encodeOutcome
    (coreTransition op (decode x.parts.1) (decodeRequest x.parts.2.parts.1)
      ((Library.sequenceValues x.parts.2.parts.2).map decode))⟩
theorem kernelCertificate : Module.Certificate True kernelSpecification kernelDefinition :=
  ⟨fun _ => coreImplementation_spec⟩

def specification : Module.Specification Implementation :=
  ⟨⟨"domain.work", 1⟩, fun functions => ∀ op x, (functions op).meaning x = encodeOutcome
    (transition op x.parts.1 (decode x.parts.2.parts.1) (decodeRequest x.parts.2.parts.2.parts.1)
      ((Library.sequenceValues x.parts.2.parts.2.parts.2).map decode))⟩
def definition := Module.link specification.identity combine
  DomainAuthority.authorityDefinition kernelDefinition

theorem certificate : Module.Certificate (True ∧ True ∧ True)
    (Module.linkedSpecification specification) definition :=
  Module.Certificate.compose DomainAuthority.authorityCertificate kernelCertificate
    specification.identity combine specification (fun _ _ => True)
    (fun authority kernel ha hk _ => combine_spec authority kernel ha hk)

def client : Implementation :=
  (Module.importDefinition definition (Module.linkedSpecification specification)
    certificate ⟨True.intro, True.intro, True.intro⟩).val.implementation

theorem client_spec (op : Operation) (x : Checked Input) :
    (client op).meaning x = encodeOutcome
      (transition op x.parts.1 (decode x.parts.2.parts.1) (decodeRequest x.parts.2.parts.2.parts.1)
        ((Library.sequenceValues x.parts.2.parts.2.parts.2).map decode)) :=
  Module.import_sound definition (Module.linkedSpecification specification)
    certificate ⟨True.intro, True.intro, True.intro⟩ op x

/-- Exact logical credits, not a physical time/memory bound. -/
theorem client_executes (op : Operation) (x : Checked Input) (world : World [] .unit) :
    evaluate ((client op).steps x + extraSteps) ((client op).cells x + extraCells)
      (client op).code (Environment.empty.cons x) world =
      .success (encodeOutcome (transition op x.parts.1 (decode x.parts.2.parts.1)
        (decodeRequest x.parts.2.parts.2.parts.1)
        ((Library.sequenceValues x.parts.2.parts.2.parts.2).map decode))) world extraSteps extraCells := by
  rw [← client_spec]
  exact (client op).executes x world

theorem client_current_denial (op : Operation) (facts : Checked DomainAuthority.Facts)
    (input : Checked CoreInput) (denied : DomainAuthority.permitted facts = false) :
    (client op).meaning (.pair facts input) = .left .unit := by
  rw [client_spec]
  simp only [Checked.parts_pair, current_authority_denial op facts _ _ _ denied, encodeOutcome]

theorem client_denial_nonDisclosure (op : Operation) (facts : Checked DomainAuthority.Facts)
    (a b : Checked CoreInput) (denied : DomainAuthority.permitted facts = false) :
    (client op).meaning (.pair facts a) = (client op).meaning (.pair facts b) := by
  rw [client_current_denial op facts a denied, client_current_denial op facts b denied]

end Ral.DomainWork
