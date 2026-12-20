import Ral.StorageData
import Ral.BinaryNatural
import Ral.BinaryNaturalAdd
import Ral.BinaryNaturalSubtract

namespace Ral.DomainStorage

open PureTerm
open Library hiding add length append drop

/- Small proof-carrying composition helpers. Each constructor builds actual P0
   code and proves its meaning against a separate functional interpretation.
   There is no new trusted primitive or evaluator escape hatch. -/
structure Verified (a b : Ty) where
  code : PureFunction a b
  model : Checked a → Checked b
  correct : ∀ x, code.meaning x = model x

namespace Verified

def identity (a : Ty) : Verified a a := ⟨PureFunction.identity a, id, fun _ => rfl⟩
def constant (v : Checked b) : Verified a b := ⟨(literal v).toFunction, fun _ => v, fun _ => rfl⟩
def fst : Verified (.product a b) a := ⟨(first (ref .zero)).toFunction, fun x => x.parts.1, fun _ => rfl⟩
def snd : Verified (.product a b) b := ⟨(second (ref .zero)).toFunction, fun x => x.parts.2, fun _ => rfl⟩
def andThen (f : Verified a b) (g : Verified b c) : Verified a c where
  code := f.code.compose g.code
  model x := g.model (f.model x)
  correct x := by rw [PureFunction.compose_meaning, f.correct, g.correct]
def pair (f : Verified a b) (g : Verified a c) : Verified a (.product b c) where
  code := (PureTerm.pair (call f.code (ref .zero)) (call g.code (ref .zero))).toFunction
  model x := .pair (f.model x) (g.model x)
  correct x := by change Checked.pair (f.code.meaning x) (g.code.meaning x) = _; rw [f.correct, g.correct]
set_option backward.isDefEq.respectTransparency.types false in
def choose (test : Verified a .boolean) (yes no : Verified a b) : Verified a b where
  code := (cases (call test.code (ref .zero))
    (call yes.code (ref (.successor .zero))) (call no.code (ref (.successor .zero)))).toFunction
  model x := if DomainAuthority.truth (test.model x) then yes.model x else no.model x
  correct x := by
    simp only [toFunction_meaning, cases_value]
    simp only [call_value, ref_value, Environment.cons]
    erw [test.correct]
    rw [← DomainAuthority.boolean_truth (test.model x)]
    cases h : DomainAuthority.truth (test.model x) <;>
      simp [Library.boolean, DomainAuthority.truth, Checked.branch_left, Checked.branch_right,
        yes.correct, no.correct]

private theorem pair_eta (x : Checked (.product a b)) :
    Checked.pair x.parts.1 x.parts.2 = x := by
  obtain ⟨v, h⟩ := x; cases h; rfl

def nat (n : Nat) : Verified a BinaryNatural.type := constant (BinaryNatural.encode n)
def eq (f g : Verified a BinaryNatural.type) : Verified a .boolean :=
  (pair f g).andThen ⟨BinaryNatural.equal,
    fun x => Library.boolean (BinaryNatural.value x.parts.1 == BinaryNatural.value x.parts.2),
    by intro x; simpa only [pair_eta] using BinaryNatural.equal_values x.parts.1 x.parts.2⟩
def le (f g : Verified a BinaryNatural.type) : Verified a .boolean :=
  (pair f g).andThen ⟨BinaryNatural.lessEqual,
    fun x => Library.boolean (decide (BinaryNatural.value x.parts.1 ≤ BinaryNatural.value x.parts.2)),
    by intro x; simpa only [pair_eta] using BinaryNatural.lessEqual_checked x.parts.1 x.parts.2⟩
private theorem nat_eta (x : Checked .nat) : Checked.nat x.asNat = x := by
  obtain ⟨v, h⟩ := x; cases h; rfl
/-- Compatibility only for unchanged authority Facts. This bridge still costs
    proportional to the legacy Nat magnitude; Slots never use this bridge. -/
private def authorityNaturalLoop (context : List Ty) :
    PureTerm (.nat :: BinaryNatural.type :: context) BinaryNatural.type :=
  call BinaryNatural.successor (ref (.successor .zero))

private theorem authorityNatural_loop (env : Environment context) (n index value : Nat) :
    (natLoopRun (authorityNaturalLoop context) env n index (BinaryNatural.encode value)).value =
      BinaryNatural.encode (value + n) := by
  induction n generalizing index value with
  | zero => simp only [natLoopRun, Nat.add_zero]
  | succ n ih =>
    change (natLoopRun (authorityNaturalLoop context) env n (index + 1)
      (BinaryNatural.successor.meaning (BinaryNatural.encode value))).value = _
    rw [BinaryNatural.successor_spec, ih]
    congr 1
    omega

def authorityNatural : Verified .nat BinaryNatural.type where
  code := (natFold (ref .zero) (literal (BinaryNatural.encode 0))
    (authorityNaturalLoop [.nat])).toFunction
  model x := BinaryNatural.encode x.asNat
  correct x := by
    change (natLoopRun (authorityNaturalLoop [.nat]) (Environment.empty.cons x)
      x.asNat 0 (BinaryNatural.encode 0)).value = _
    rw [authorityNatural_loop, Nat.zero_add]

def tinyEq (f g : Verified a .nat) : Verified a .boolean :=
  (pair f g).andThen ⟨Library.equal, fun x => Library.boolean (x.parts.1.asNat == x.parts.2.asNat),
    by intro x; simpa only [pair_eta] using DomainAuthority.nat_equal_spec x.parts.1 x.parts.2⟩

def add (f g : Verified a BinaryNatural.type) : Verified a BinaryNatural.type :=
  (pair f g).andThen ⟨Library.BinaryNaturalAdd.add,
    fun x => BinaryNatural.encode (BinaryNatural.value x.parts.1 + BinaryNatural.value x.parts.2),
    by intro x; simpa only [pair_eta] using Library.BinaryNaturalAdd.add_checked x.parts.1 x.parts.2⟩
def sub (f g : Verified a BinaryNatural.type) : Verified a BinaryNatural.type :=
  (pair f g).andThen ⟨Library.BinaryNaturalSubtract.subtract,
    fun x => BinaryNatural.encode (BinaryNatural.value x.parts.1 - BinaryNatural.value x.parts.2),
    Library.BinaryNaturalSubtract.subtract_checked_input⟩
def both (f g : Verified a .boolean) : Verified a .boolean :=
  (pair f g).andThen ⟨DomainAuthority.conjunction,
    fun x => Library.boolean (DomainAuthority.truth x.parts.1 && DomainAuthority.truth x.parts.2),
    by intro x; simpa only [pair_eta] using DomainAuthority.conjunction_spec x.parts.1 x.parts.2⟩
def either (f g : Verified a .boolean) : Verified a .boolean :=
  choose f (constant (Library.boolean true)) g

def select : (n i : Nat) → Verified (Slots n) BinaryNatural.type
  | 0, _ => nat 0
  | _ + 1, 0 => fst
  | n + 1, i + 1 => snd.andThen (select n i)

theorem select_model (n i : Nat) (x : Checked (Slots n)) :
    (select n i).model x = BinaryNatural.encode (slot x i) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    cases i with
    | zero => exact (BinaryNatural.encode_value _).symm
    | succ i => exact ih i x.parts.2

theorem select_slots (n i : Nat) (values : Nat → Nat) :
    (select n i).model (slots n values) =
      BinaryNatural.encode (if i < n then values i else 0) := by
  rw [select_model, slot_slots]

def record (n : Nat) (fields : Nat → Verified a BinaryNatural.type) : Verified a (Slots n) :=
  match n with
  | 0 => constant .unit
  | n + 1 => pair (fields 0) (record n (fun i => fields (i + 1)))

def length (bytes : Verified a Bytes) : Verified a BinaryNatural.type :=
  bytes.andThen ⟨BinaryNatural.length .nat,
    fun x => BinaryNatural.encode (Library.sequenceValues x).length, BinaryNatural.length_checked⟩
def append (left right : Verified a Bytes) : Verified a Bytes :=
  (pair left right).andThen ⟨Library.append .nat,
    fun x => Library.sequence (Library.sequenceValues x.parts.1 ++ Library.sequenceValues x.parts.2), by
    intro x
    have h := Library.append_spec (Library.sequenceValues x.parts.1) (Library.sequenceValues x.parts.2)
    simpa only [Library.sequence_sequenceValues, pair_eta] using h⟩
/-- Drop advances over actual bytes, not over the requested offset magnitude.
    The binary counter is decremented at most once per existing byte. -/
private abbrev DropState := Ty.product BinaryNatural.type Bytes

private def dropStep : Verified DropState DropState :=
  choose (eq fst (nat 0)) (identity DropState)
    (pair (sub fst (nat 1))
      (snd.andThen ⟨Library.tail .nat,
        fun x => Library.sequence ((Library.sequenceValues x).drop 1), by
        intro x
        have law : (Library.tail .nat).meaning (Library.sequence (Library.sequenceValues x)) =
            Library.sequence ((Library.sequenceValues x).drop 1) := by
          cases Library.sequenceValues x <;> rfl
        simpa only [Library.sequence_sequenceValues] using law⟩))

private theorem dropStep_model (count : Nat) (values : List (Checked .nat)) :
    dropStep.model (.pair (BinaryNatural.encode count) (Library.sequence values)) =
      .pair (BinaryNatural.encode (count - 1))
        (Library.sequence (values.drop (min 1 count))) := by
  cases count with
  | zero => rfl
  | succ count =>
    simp only [dropStep, choose, eq, sub, nat, constant, identity,
      Verified.andThen, Verified.pair, fst, snd, Checked.parts_pair,
      BinaryNatural.value_encode, DomainAuthority.truth_boolean,
      Library.sequenceValues_sequence, Nat.succ_ne_zero, beq_iff_eq,
      Bool.false_eq_true, ↓reduceIte, Nat.min_eq_left (Nat.succ_pos count)]

private def dropBody :
    PureTerm [.sum .unit (.product .nat DropState), DropState] DropState :=
  cases (ref .zero) (ref (.successor (.successor .zero)))
    (call dropStep.code (second (ref .zero)))

private theorem drop_loop (count : Nat) (values items : List (Checked .nat)) :
    (sequenceFoldRun dropBody
      (Environment.empty.cons (.pair (BinaryNatural.encode count) (Library.sequence values))) items).value =
      .pair (BinaryNatural.encode (count - items.length))
        (Library.sequence (values.drop (min items.length count))) := by
  induction items with
  | nil => simp only [List.length_nil, Nat.sub_zero, Nat.zero_min, List.drop_zero]; rfl
  | cons head tail ih =>
    simp only [dropBody] at ih
    simp only [sequenceFoldRun, dropBody, cases_value, call_value, second_value,
      ref_value, Environment.cons, Checked.branch_right, Checked.parts_pair,
      dropStep.correct]
    erw [ih, dropStep_model]
    by_cases exhausted : count ≤ tail.length
    · have next : count ≤ (head :: tail).length := by simp only [List.length_cons]; omega
      simp only [Nat.sub_eq_zero_of_le exhausted, Nat.sub_eq_zero_of_le next,
        Nat.min_eq_right exhausted, Nat.min_eq_right next, Nat.min_zero,
        Nat.zero_sub, List.drop_zero]
    · have before : tail.length ≤ count := by omega
      have next : (head :: tail).length ≤ count := by simp only [List.length_cons]; omega
      have remaining : 1 ≤ count - tail.length := by omega
      simp only [Nat.min_eq_left before, Nat.min_eq_left next,
        Nat.min_eq_left remaining, List.drop_drop, List.length_cons]
      simp only [Nat.sub_sub, Nat.add_comm]
      rw [Nat.min_eq_left (by omega : 1 + tail.length ≤ count)]

private def binaryDrop : PureFunction DropState Bytes :=
  (second (sequenceFold (second (ref .zero)) dropBody)).toFunction

private theorem binaryDrop_spec (count : Nat) (values : List (Checked .nat)) :
    binaryDrop.meaning (.pair (BinaryNatural.encode count) (Library.sequence values)) =
      Library.sequence (values.drop count) := by
  change (sequenceFoldRun dropBody
    (Environment.empty.cons (.pair (BinaryNatural.encode count) (Library.sequence values)))
    (Library.sequenceValues (Library.sequence values))).value.parts.2 = _
  rw [Library.sequenceValues_sequence, drop_loop, Checked.parts_pair]
  by_cases fits : count ≤ values.length
  · rw [Nat.min_eq_right fits]
  · have exhausted : values.length ≤ count := by omega
    rw [Nat.min_eq_left exhausted, List.drop_length, List.drop_eq_nil_of_le exhausted]

def drop (count : Verified a BinaryNatural.type) (bytes : Verified a Bytes) : Verified a Bytes :=
  (pair count bytes).andThen ⟨binaryDrop,
    fun x => Library.sequence ((Library.sequenceValues x.parts.2).drop (BinaryNatural.value x.parts.1)), by
    intro x
    have h := binaryDrop_spec (BinaryNatural.value x.parts.1) (Library.sequenceValues x.parts.2)
    simpa only [BinaryNatural.encode_value, Library.sequence_sequenceValues, pair_eta] using h⟩
def bytesEq (left right : Verified a Bytes) : Verified a .boolean :=
  (pair left right).andThen ⟨(Library.sequenceEquality Library.natEquality).compare,
    fun x => Library.boolean (decide (x.parts.1 = x.parts.2)),
    by intro x; simpa only [pair_eta] using
      (Library.sequenceEquality Library.natEquality).correct x.parts.1 x.parts.2⟩
/-- Nat has only full natFold elimination in P0. The sentinel spine is bounded
    by 256, but invalid arbitrary Nat bytes still incur their legacy Nat loop.
    This preserves exact rejection, without remapping or capping byte inputs. -/
private def byteValidCode : PureFunction .nat .boolean :=
  (cases (call (Library.head .unit)
    (call (Library.drop .unit)
      (PureTerm.pair (ref .zero) (literal (Library.sequence (List.replicate 256 Checked.unit))))))
    (literal (Library.boolean false)) (literal (Library.boolean true))).toFunction

set_option backward.isDefEq.respectTransparency.types false in
set_option backward.isDefEq.respectTransparency false in
private theorem byteValid_spec (n : Nat) :
    byteValidCode.meaning (.nat n) = Library.boolean (decide (n ≤ 255)) := by
  simp only [byteValidCode, toFunction_meaning, cases_value, call_value, pair_value,
    ref_value, literal_value, Environment.cons, Library.drop_spec, Library.head_spec,
    List.drop_replicate]
  cases remaining : 256 - n with
  | zero =>
    have invalid : ¬ n ≤ 255 := by omega
    simp [Library.optional, remaining, invalid, Checked.branch_left]
  | succ k =>
    have valid : n ≤ 255 := by omega
    simp [Library.optional, remaining, valid, List.replicate_succ, Checked.branch_right]

def byteValid : Verified .nat .boolean :=
  ⟨byteValidCode, fun x => Library.boolean (decide (x.asNat ≤ 255)), by
    intro x
    simpa only [nat_eta] using byteValid_spec x.asNat⟩
def bytesValid (bytes : Verified a Bytes) : Verified a .boolean :=
  bytes.andThen ⟨DomainAuthority.every byteValid.code,
    fun x => Library.boolean ((Library.sequenceValues x).all
      (fun b => DomainAuthority.truth (byteValid.model b))), by
    intro x
    rw [DomainAuthority.every_spec]
    simp only [byteValid.correct]⟩

end Verified

open Verified

abbrev CoreResult := Ty.product .nat (.product .nat (.product State State))
private def old : Verified CoreInput State := fst
private def req : Verified CoreInput Request := snd.andThen fst
private def obs : Verified CoreInput Evidence := snd.andThen snd
private def s (i : Nat) : Verified CoreInput BinaryNatural.type := old.andThen (fst.andThen (select 12 i))
private def r (i : Nat) : Verified CoreInput BinaryNatural.type := req.andThen (fst.andThen (select 8 i))
private def e (i : Nat) : Verified CoreInput BinaryNatural.type := obs.andThen (select 13 i)
private def bytes : Verified CoreInput Bytes := old.andThen snd
private def payload : Verified CoreInput Bytes := req.andThen snd
private def size := length bytes
private def payloadSize := length payload
private def total := add (s 5) (s 6)
private def endOffset := add (r 5) payloadSize
private def emptyBytes : Verified CoreInput Bytes := constant (Library.sequence [])

/-- Updating the mutable suffix never changes store/owner/tenant/object or the
    source-fixed quota and object limits. -/
private def update (used reserved version phase settlement digest : Verified CoreInput BinaryNatural.type)
    (data : Verified CoreInput Bytes) : Verified CoreInput State :=
  pair (record 12 (fun i => match i with
    | 5 => used | 6 => reserved | 8 => version | 9 => phase
    | 10 => settlement | 11 => digest | _ => s i)) data

private def emit (disposition reason : Nat) (next : Verified CoreInput State) : Verified CoreInput CoreResult :=
  pair (constant (.nat disposition)) (pair (constant (.nat reason)) (pair old next))
private def reject (reason : Nat) := emit Disposition.rejected reason old
private def pending := emit Disposition.unknown Reason.pending old
private def prepare (next : Verified CoreInput State) := emit Disposition.prepared Reason.none next
private def unchanged := prepare old
private def require (test : Verified CoreInput .boolean) (reason : Nat)
    (next : Verified CoreInput CoreResult) := choose test next (reject reason)
private def phaseIs (phase : Nat) := eq (s 9) (nat phase)
private def settled (phase : Nat) := eq (s 10) (nat phase)
private def requestIdentity := both (eq (r 0) (s 0))
  (both (eq (r 1) (s 1)) (both (eq (r 2) (s 2)) (eq (r 3) (s 3))))
private def evidenceIdentity (version : Verified CoreInput BinaryNatural.type) :=
  both (eq (e 0) (s 0)) (both (eq (e 1) (s 1))
    (both (eq (e 2) (s 2)) (both (eq (e 3) (s 3)) (eq (e 4) version))))
private def quotaValid := le total (s 4)
private def reservedValid := both (settled Settlement.reserved) (le (s 7) (s 6))
private def consumedValid := both (settled Settlement.consumed) (le size (s 5))
private def expectedDigest (digest : Verified CoreInput BinaryNatural.type) :=
  either (eq (r 7) (nat 0)) (both (eq (r 7) (nat 1)) (eq (r 6) digest))
private def observed (next : Verified CoreInput CoreResult) : Verified CoreInput CoreResult :=
  choose (eq (e 7) (nat 0)) pending
    (choose (eq (e 7) (nat 2)) next (reject Reason.filesystemFailure))
private def finalDurable := both (eq (e 11) (nat 1))
  (either (eq (e 9) (nat 1)) (eq (e 10) (nat 1)))
private def finishIntent := update (add (s 5) size) (sub (s 6) (s 7))
  (s 8) (nat Phase.publishing) (nat Settlement.consumed) (e 6) bytes
private def recoverReady := update (s 5) (s 6) (s 8) (nat Phase.ready) (s 10) (s 11) bytes
private def recovered : Verified CoreInput CoreResult :=
  require consumedValid Reason.incompatibleSettlement <|
  observed <| require (evidenceIdentity (s 8)) Reason.evidenceMismatch <|
  require (both (eq (e 5) size) (eq (e 6) (s 11))) Reason.evidenceMismatch <|
  choose finalDurable (prepare recoverReady) pending
private def returnHeld := update (s 5) (sub (s 6) (s 7)) (s 8)
  (nat Phase.deleted) (nat Settlement.returned) (s 11) bytes
private def deleteUsed := update (sub (s 5) size) (s 6) (s 8)
  (nat Phase.deleted) (s 10) (s 11) bytes
private def replacement := update (add (sub (s 5) size) payloadSize) (s 6)
  (add (s 8) (nat 1)) (nat Phase.ready) (s 10) (e 6) payload

/-- Replacement observes the NEW version, checks real size/digest and ordering
    facts, then constructs a database CAS proposal. Failed commit leaves an
    orphan and the old state. Unknown commit preserves BOTH last-known and
    proposed states: neither is declared authoritative until DB reconciliation. -/
private def replaceChecks (continuation : Verified CoreInput CoreResult) : Verified CoreInput CoreResult :=
  require (phaseIs Phase.ready) Reason.invalidState <|
  require consumedValid Reason.incompatibleSettlement <|
  require (eq (r 4) (s 8)) Reason.staleVersion <|
  require (both (le (nat 1) payloadSize) (both (le payloadSize (s 7)) (bytesValid payload))) Reason.partConflict <|
  require (le (add (add (sub (s 5) size) payloadSize) (s 6)) (s 4)) Reason.quota <|
  observed <| require (evidenceIdentity (add (s 8) (nat 1))) Reason.evidenceMismatch <|
  require (both (eq (e 5) payloadSize) (expectedDigest (e 6))) Reason.evidenceMismatch <|
  choose (both (eq (e 8) (nat 1)) (both (eq (e 10) (nat 1)) (eq (e 11) (nat 1))))
    continuation pending

/-- Every branch is actual P0 construction. Begin/part/finish prepare atomic DB
    state changes; finish is an invisible publication intent (HTTP 202 at the
    adapter), NEVER a proof that filesystem publication has occurred. -/
def protocol (op : Operation) : Verified CoreInput CoreResult :=
  require requestIdentity Reason.identity <|
  require quotaValid Reason.quota <|
  require (le size (s 7)) Reason.invalidState <|
  match op with
  | .begin =>
    choose (phaseIs Phase.staged)
      (require reservedValid Reason.incompatibleSettlement unchanged)
      (require (phaseIs Phase.absent) Reason.invalidState <|
       require (both (settled Settlement.absent) (eq size (nat 0))) Reason.incompatibleSettlement <|
       require (both (le (nat 1) (s 7)) (le (add total (s 7)) (s 4))) Reason.quota <|
       prepare (update (s 5) (add (s 6) (s 7)) (nat 1) (nat Phase.staged)
         (nat Settlement.reserved) (nat 0) emptyBytes))
  | .part =>
    require (phaseIs Phase.staged) Reason.invalidState <|
    require reservedValid Reason.incompatibleSettlement <|
    require (both (le (nat 1) payloadSize) (both (le payloadSize (nat 65536)) (bytesValid payload))) Reason.partConflict <|
    require (le endOffset (s 7)) Reason.partConflict <|
    observed <| require (evidenceIdentity (s 8)) Reason.evidenceMismatch <|
    require (le size (e 5)) Reason.evidenceMismatch <|
    choose (le endOffset size)
      (require (bytesEq (append payload (drop endOffset bytes)) (drop (r 5) bytes)) Reason.partConflict unchanged)
      (require (eq (r 5) size) Reason.partConflict <|
       choose (eq (e 8) (nat 1))
         (prepare (update (s 5) (s 6) (s 8) (s 9) (s 10) (s 11) (append bytes payload))) pending)
  | .finish =>
    choose (phaseIs Phase.ready)
      (require (expectedDigest (s 11)) Reason.evidenceMismatch unchanged)
      (choose (phaseIs Phase.publishing)
        (require (expectedDigest (s 11)) Reason.evidenceMismatch recovered)
        (require (phaseIs Phase.staged) Reason.invalidState <|
         require reservedValid Reason.incompatibleSettlement <|
         observed <| require (evidenceIdentity (s 8)) Reason.evidenceMismatch <|
         require (both (eq (e 5) size) (expectedDigest (e 6))) Reason.evidenceMismatch <|
         prepare finishIntent))
  | .recover => require (phaseIs Phase.publishing) Reason.invalidState recovered
  | .abort =>
    choose (phaseIs Phase.deleted) unchanged
      (require (phaseIs Phase.staged) Reason.invalidState <|
       require reservedValid Reason.incompatibleSettlement (prepare returnHeld))
  | .delete =>
    choose (phaseIs Phase.deleted) unchanged
      (choose (phaseIs Phase.staged)
        (require reservedValid Reason.incompatibleSettlement (prepare returnHeld))
        (require (phaseIs Phase.ready) Reason.invalidState <|
         require consumedValid Reason.incompatibleSettlement (prepare deleteUsed)))
  | .read =>
    require (phaseIs Phase.ready) Reason.invalidState <|
    observed <| require (evidenceIdentity (s 8)) Reason.evidenceMismatch <|
    require (both (eq (e 5) size) (eq (e 6) (s 11))) Reason.evidenceMismatch unchanged
  | .replacePrepare => replaceChecks (prepare replacement)
  | .replaceResolve => replaceChecks <|
      choose (eq (e 12) (nat 2)) (prepare replacement)
        (choose (eq (e 12) (nat 1)) (emit Disposition.orphan Reason.databaseFailure old)
          (emit Disposition.unknown Reason.pending replacement))

/-- Independent semantic projection of the proof-carrying P0 construction. -/
def coreTransition (op : Operation) (input : Checked CoreInput) : Checked CoreResult :=
  (protocol op).model input

def coreImplementation (op : Operation) : PureFunction CoreInput CoreResult := (protocol op).code

theorem coreImplementation_spec (op : Operation) (input : Checked CoreInput) :
    (coreImplementation op).meaning input = coreTransition op input := (protocol op).correct input

private def rightValue (f : Verified a b) : Verified a (.sum c b) where
  code := (PureTerm.right (call f.code (ref .zero))).toFunction
  model x := .right (f.model x)
  correct x := by change Checked.right (f.code.meaning x) = _; rw [f.correct]

private def current : Verified Input .boolean :=
  both
    (Verified.fst.andThen ⟨DomainAuthority.authority,
      fun x => Library.boolean (DomainAuthority.permitted x), DomainAuthority.authority_spec⟩)
    (both
      (eq
        ((Verified.fst.andThen (Verified.snd.andThen (Verified.fst.andThen
          (Verified.fst.andThen (Verified.snd.andThen Verified.fst))))).andThen authorityNatural)
        (Verified.snd.andThen (s 1)))
      (eq
        ((Verified.fst.andThen (Verified.snd.andThen (Verified.fst.andThen
          (Verified.fst.andThen (Verified.snd.andThen Verified.snd))))).andThen authorityNatural)
        (Verified.snd.andThen (s 2))))

/-- Current authority is bound to THIS object's immutable owner and tenant. -/
def currentlyAllowed (x : Checked Input) : Bool :=
  DomainAuthority.permitted x.parts.1 &&
    ((x.parts.1.parts.2.parts.1.parts.1.parts.2.parts.1.asNat == number x.parts.2.parts.1 1) &&
     (x.parts.1.parts.2.parts.1.parts.1.parts.2.parts.2.asNat == number x.parts.2.parts.1 2))

theorem current_model (x : Checked Input) :
    current.model x = Library.boolean (currentlyAllowed x) := by
  simp only [current, both, eq, Verified.andThen, Verified.pair, Verified.fst,
    Verified.snd, authorityNatural, s, old, select_model, Checked.parts_pair, BinaryNatural.value_encode,
    DomainAuthority.truth_boolean, currentlyAllowed, number]

def transition (op : Operation) (x : Checked Input) : Checked Result :=
  if currentlyAllowed x then .right (coreTransition op x.parts.2) else .left .unit

def guarded (op : Operation) : Verified Input Result :=
  choose current
    (rightValue (Verified.snd.andThen (protocol op)))
    (constant (.left .unit))

def implementation (op : Operation) : PureFunction Input Result := (guarded op).code

set_option backward.isDefEq.respectTransparency.types false in
theorem implementation_spec (op : Operation) (x : Checked Input) :
    (implementation op).meaning x = transition op x := by
  unfold implementation
  erw [(guarded op).correct]
  simp only [guarded, choose, rightValue, Verified.andThen, Verified.snd,
    constant, current_model, DomainAuthority.truth_boolean, transition, coreTransition]

/-- Exact P0 credits, not native time, host memory or adapter scheduling. -/
theorem executes (op : Operation) (x : Checked Input) (world : World [] .unit) :
    evaluate ((implementation op).steps x + extraSteps) ((implementation op).cells x + extraCells)
      (implementation op).code (Environment.empty.cons x) world =
      .success (transition op x) world extraSteps extraCells := by
  rw [← implementation_spec]
  exact (implementation op).executes x world

abbrev Implementation := Operation → PureFunction Input Result
def definition : Module.Definition Implementation := ⟨⟨"domain.storage", 1⟩, implementation⟩
def specification : Module.Specification Implementation :=
  ⟨definition.identity, fun functions => ∀ op x, (functions op).meaning x = transition op x⟩
theorem certificate : Module.Certificate True specification definition :=
  ⟨fun _ => implementation_spec⟩
def client : Implementation :=
  (Module.importDefinition definition specification certificate True.intro).val
theorem client_spec (op : Operation) (x : Checked Input) :
    (client op).meaning x = transition op x :=
  Module.import_sound definition specification certificate True.intro op x
theorem client_executes (op : Operation) (x : Checked Input) (world : World [] .unit) :
    evaluate ((client op).steps x + extraSteps) ((client op).cells x + extraCells)
      (client op).code (Environment.empty.cons x) world =
      .success (transition op x) world extraSteps extraCells := by
  rw [← client_spec]
  exact (client op).executes x world

theorem current_denial (op : Operation) (x : Checked Input)
    (denied : DomainAuthority.permitted x.parts.1 = false) :
    (client op).meaning x = .left .unit := by
  rw [client_spec]
  simp [transition, currentlyAllowed, denied]

theorem owner_mismatch_denied (op : Operation) (x : Checked Input)
    (mismatch : x.parts.1.parts.2.parts.1.parts.1.parts.2.parts.1.asNat ≠
      number x.parts.2.parts.1 1) :
    (client op).meaning x = .left .unit := by
  rw [client_spec]
  simp [transition, currentlyAllowed, mismatch]

/-- Transaction snapshots are not wire disclosures. This bytes-disclosure API
    requires fresh authority and a successful integrity-checked ready read. -/
private def resultBytes : Verified CoreResult (.option Bytes) :=
  choose (tinyEq Verified.fst (constant (.nat Disposition.prepared)))
    (rightValue (Verified.snd.andThen (Verified.snd.andThen
      (Verified.snd.andThen Verified.snd))))
    (constant (.left .unit))
def discloseProgram : Verified Input (.option Bytes) :=
  choose current (Verified.snd.andThen ((protocol .read).andThen resultBytes))
    (constant (.left .unit))
def disclose : PureFunction Input (.option Bytes) := discloseProgram.code
set_option backward.isDefEq.respectTransparency.types false in
theorem disclose_spec (x : Checked Input) :
    disclose.meaning x =
      if currentlyAllowed x then resultBytes.model (coreTransition .read x.parts.2)
      else .left .unit := by
  unfold disclose
  erw [discloseProgram.correct]
  simp only [discloseProgram, choose, Verified.andThen, Verified.snd,
    constant, current_model, DomainAuthority.truth_boolean, coreTransition]

private theorem s_model (i : Nat) (x : Checked CoreInput) :
    (s i).model x = BinaryNatural.encode (number x.parts.1 i) :=
  select_model 12 i x.parts.1.parts.1
private theorem r_model (i : Nat) (x : Checked CoreInput) :
    (r i).model x = BinaryNatural.encode (slot x.parts.2.parts.1.parts.1 i) :=
  select_model 8 i x.parts.2.parts.1.parts.1
private theorem e_model (i : Nat) (x : Checked CoreInput) :
    (e i).model x = BinaryNatural.encode (slot x.parts.2.parts.2 i) :=
  select_model 13 i x.parts.2.parts.2

theorem update_immutable
    (used reserved version phase settlement digest : Verified CoreInput BinaryNatural.type)
    (data : Verified CoreInput Bytes) (x : Checked CoreInput) :
    sameOwner x.parts.1 ((update used reserved version phase settlement digest data).model x) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Combined finish settlement releases the entire held maximum and consumes
    only committed bytes. No subtraction silently wraps or creates quota. -/
theorem finish_accounting (x : Checked CoreInput)
    (quota : bounded x.parts.1)
    (held : number x.parts.1 7 ≤ number x.parts.1 6)
    (fits : (content x.parts.1).length ≤ number x.parts.1 7) :
    bounded (finishIntent.model x) := by
  simp only [bounded, number, finishIntent, update, record, Verified.pair, slot, Slots,
    Checked.parts_pair, add, sub, Verified.andThen, size, length, bytes, old,
    Verified.fst, Verified.snd, s_model, BinaryNatural.value_encode]
  change number x.parts.1 5 + (content x.parts.1).length +
    (number x.parts.1 6 - number x.parts.1 7) ≤ number x.parts.1 4
  unfold bounded at quota
  omega

theorem finish_is_invisible (x : Checked CoreInput) :
    ¬ visible (finishIntent.model x) := by
  simp only [visible, number, finishIntent, update, record, Verified.pair, slot, Slots,
    Checked.parts_pair, nat, constant, BinaryNatural.value_encode]
  decide

theorem return_accounting (x : Checked CoreInput) (quota : bounded x.parts.1) :
    bounded (returnHeld.model x) := by
  simp only [bounded, number, returnHeld, update, record, Verified.pair, slot, Slots,
    Checked.parts_pair, sub, Verified.andThen, s_model, BinaryNatural.value_encode]
  change number x.parts.1 5 + (number x.parts.1 6 - number x.parts.1 7) ≤ number x.parts.1 4
  unfold bounded at quota
  omega

theorem consumed_cannot_return (x : Checked CoreInput)
    (consumed : number x.parts.1 10 = Settlement.consumed) :
    DomainAuthority.truth (reservedValid.model x) = false := by
  simp [reservedValid, settled, both, eq, Verified.andThen, Verified.pair,
    s_model, nat, constant, consumed, Settlement.consumed, Settlement.reserved,
    Checked.parts_pair, BinaryNatural.value_encode, DomainAuthority.truth_boolean] <;> rfl

theorem returned_cannot_consume (x : Checked CoreInput)
    (returned : number x.parts.1 10 = Settlement.returned) :
    DomainAuthority.truth (reservedValid.model x) = false := by
  simp [reservedValid, settled, both, eq, Verified.andThen, Verified.pair,
    s_model, nat, constant, returned, Settlement.returned, Settlement.reserved,
    Checked.parts_pair, BinaryNatural.value_encode, DomainAuthority.truth_boolean] <;> rfl

private def PreservesOwner (p : Verified CoreInput CoreResult) : Prop :=
  ∀ x, sameOwner x.parts.1 (p.model x).parts.2.parts.2.parts.2

private theorem choose_next (test : Verified CoreInput .boolean)
    (yes no : Verified CoreInput CoreResult) (x : Checked CoreInput) :
    ((choose test yes no).model x).parts.2.parts.2.parts.2 =
      if DomainAuthority.truth (test.model x) then
        (yes.model x).parts.2.parts.2.parts.2 else
        (no.model x).parts.2.parts.2.parts.2 := by
  cases h : DomainAuthority.truth (test.model x) <;>
    simp only [choose, h, Bool.false_eq_true, ↓reduceIte]

private theorem emit_next (tag reason : Nat) (next : Verified CoreInput State)
    (x : Checked CoreInput) :
    ((emit tag reason next).model x).parts.2.parts.2.parts.2 = next.model x := rfl

private theorem old_model (x : Checked CoreInput) : old.model x = x.parts.1 := rfl

private theorem sameOwner_self (state : Checked State) : sameOwner state state :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem sameOwner_if (before yes no : Checked State) (test : Bool) :
    sameOwner before (if test then yes else no) =
      (if test then sameOwner before yes else sameOwner before no) := by
  cases test <;> rfl

private theorem phase_test (phase : Nat) (x : Checked CoreInput) :
    DomainAuthority.truth ((phaseIs phase).model x) =
      (number x.parts.1 9 == phase) := by
  simp only [phaseIs, eq, Verified.andThen, Verified.pair, s_model, nat,
    constant, Checked.parts_pair, BinaryNatural.value_encode, DomainAuthority.truth_boolean]

private theorem observation_test (index value : Nat) (x : Checked CoreInput) :
    DomainAuthority.truth ((eq (e index) (nat value)).model x) =
      (slot x.parts.2.parts.2 index == value) := by
  simp only [eq, Verified.andThen, Verified.pair, e_model, nat,
    constant, Checked.parts_pair, BinaryNatural.value_encode, DomainAuthority.truth_boolean]

/-- Every operation, including every unknown or rejected branch, retains all
    immutable namespace fields. This quantifies over arbitrary checked inputs. -/
theorem protocol_immutable (op : Operation) : PreservesOwner (protocol op) := by
  intro x
  cases op <;>
    simp only [protocol, require, observed, replaceChecks, recovered, prepare, unchanged,
      reject, pending, finishIntent, recoverReady, returnHeld, deleteUsed, replacement,
      choose_next, emit_next, sameOwner_if, update_immutable, old_model,
      sameOwner_self, ite_self]

theorem core_immutable (op : Operation) (x : Checked CoreInput) :
    sameOwner x.parts.1 ((coreImplementation op).meaning x).parts.2.parts.2.parts.2 := by
  rw [coreImplementation_spec]
  exact protocol_immutable op x

/-- The offset retry comparison checks actual bytes, including retries which
    cover a prefix/subrange of an earlier part. No checksum collision can turn
    a conflicting retry into an exact retry in this pure state. -/
theorem exact_retry_comparison (x : Checked CoreInput) :
    (bytesEq (append payload (drop endOffset bytes)) (drop (r 5) bytes)).model x =
      Library.boolean (decide
        (Library.sequence (Library.sequenceValues x.parts.2.parts.1.parts.2 ++
          (content x.parts.1).drop
            (slot x.parts.2.parts.1.parts.1 5 +
              (Library.sequenceValues x.parts.2.parts.1.parts.2).length)) =
         Library.sequence ((content x.parts.1).drop (slot x.parts.2.parts.1.parts.1 5)))) := by
  simp only [bytesEq, append, drop, endOffset, add, payloadSize, length, payload,
    bytes, req, old, Verified.andThen, Verified.pair, Verified.fst, Verified.snd,
    r_model, Checked.parts_pair, BinaryNatural.value_encode,
    Library.sequenceValues_sequence, content] <;> rfl

/-- Explicit arithmetic model law for the replacement CAS proposal. -/
theorem replacement_accounting (x : Checked CoreInput)
    (fits : number x.parts.1 5 - (content x.parts.1).length +
      (Library.sequenceValues x.parts.2.parts.1.parts.2).length +
      number x.parts.1 6 ≤ number x.parts.1 4) :
    bounded (replacement.model x) := by
  simp only [bounded, number, replacement, update, record, Verified.pair, slot, Slots,
    Checked.parts_pair, add, sub, Verified.andThen, size, payloadSize, length,
    bytes, payload, req, old, Verified.fst, Verified.snd, s_model, BinaryNatural.value_encode]
  change number x.parts.1 5 - (content x.parts.1).length +
    (Library.sequenceValues x.parts.2.parts.1.parts.2).length +
    number x.parts.1 6 ≤ number x.parts.1 4
  exact fits

private theorem choose_prepared (test : Verified CoreInput .boolean)
    (yes no : Verified CoreInput CoreResult) (x : Checked CoreInput)
    (notPrepared : (no.model x).parts.1.asNat ≠ Disposition.prepared)
    (success : ((choose test yes no).model x).parts.1.asNat = Disposition.prepared) :
    DomainAuthority.truth (test.model x) = true ∧
      (yes.model x).parts.1.asNat = Disposition.prepared := by
  cases ht : DomainAuthority.truth (test.model x) with
  | false =>
    have bad : (no.model x).parts.1.asNat = Disposition.prepared := by
      simpa only [choose, ht, Bool.false_eq_true, ↓reduceIte] using success
    exact False.elim (notPrepared bad)
  | true =>
    exact ⟨rfl, by simpa only [choose, ht, ↓reduceIte] using success⟩

private theorem require_prepared (test : Verified CoreInput .boolean) (reason : Nat)
    (next : Verified CoreInput CoreResult) (x : Checked CoreInput)
    (success : ((require test reason next).model x).parts.1.asNat = Disposition.prepared) :
    DomainAuthority.truth (test.model x) = true ∧
      (next.model x).parts.1.asNat = Disposition.prepared :=
  choose_prepared test next (reject reason) x (by change (0 : Nat) ≠ 1; decide) success

private theorem observed_prepared (next : Verified CoreInput CoreResult) (x : Checked CoreInput)
    (success : ((observed next).model x).parts.1.asNat = Disposition.prepared) :
    DomainAuthority.truth ((eq (e 7) (nat 2)).model x) = true ∧
      (next.model x).parts.1.asNat = Disposition.prepared := by
  cases hu : DomainAuthority.truth ((eq (e 7) (nat 0)).model x) with
  | true =>
    have bad : (pending.model x).parts.1.asNat = Disposition.prepared := by
      simpa only [observed, choose, hu, ↓reduceIte] using success
    have impossible : (pending.model x).parts.1.asNat ≠ Disposition.prepared := by
      change (2 : Nat) ≠ 1
      decide
    exact False.elim (impossible bad)
  | false =>
    have nextSuccess :
        ((choose (eq (e 7) (nat 2)) next (reject Reason.filesystemFailure)).model x).parts.1.asNat =
          Disposition.prepared := by
      simpa only [observed, choose, hu, Bool.false_eq_true, ↓reduceIte] using success
    exact choose_prepared _ _ _ x (by change (0 : Nat) ≠ 1; decide) nextSuccess

/-- Universal recovery acceptance law: an accepted ready proposal requires a
    consumed reservation, an actual observation, exact file identity/version,
    exact committed size/digest, and final-file/rename plus directory-sync facts.
    Missing, corrupt and unknown publication can never bypass these checks. -/
theorem recovery_prepared_requires (x : Checked CoreInput)
    (success : (recovered.model x).parts.1.asNat = Disposition.prepared) :
    DomainAuthority.truth (consumedValid.model x) = true ∧
    DomainAuthority.truth ((eq (e 7) (nat 2)).model x) = true ∧
    DomainAuthority.truth ((evidenceIdentity (s 8)).model x) = true ∧
    DomainAuthority.truth ((both (eq (e 5) size) (eq (e 6) (s 11))).model x) = true ∧
    DomainAuthority.truth (finalDurable.model x) = true := by
  unfold recovered at success
  obtain ⟨hc, h⟩ := require_prepared _ _ _ x success
  obtain ⟨ho, h⟩ := observed_prepared _ x h
  obtain ⟨hi, h⟩ := require_prepared _ _ _ x h
  obtain ⟨hd, h⟩ := require_prepared _ _ _ x h
  obtain ⟨hf, _⟩ := choose_prepared _ _ pending x (by change (2 : Nat) ≠ 1; decide) h
  exact ⟨hc, ho, hi, hd, hf⟩

theorem recovery_checked_observation (x : Checked CoreInput)
    (success : (recovered.model x).parts.1.asNat = Disposition.prepared) :
    slot x.parts.2.parts.2 7 = 2 ∧
    slot x.parts.2.parts.2 4 = number x.parts.1 8 ∧
    slot x.parts.2.parts.2 5 = (content x.parts.1).length ∧
    slot x.parts.2.parts.2 6 = number x.parts.1 11 := by
  have gates := recovery_prepared_requires x success
  have observed : slot x.parts.2.parts.2 7 = 2 := by
    simpa only [eq, Verified.andThen, Verified.pair, e_model, nat, constant,
      Checked.parts_pair, BinaryNatural.value_encode, DomainAuthority.truth_boolean, beq_iff_eq] using gates.2.1
  have identity :
      slot x.parts.2.parts.2 0 = number x.parts.1 0 ∧
      slot x.parts.2.parts.2 1 = number x.parts.1 1 ∧
      slot x.parts.2.parts.2 2 = number x.parts.1 2 ∧
      slot x.parts.2.parts.2 3 = number x.parts.1 3 ∧
      slot x.parts.2.parts.2 4 = number x.parts.1 8 := by
    simpa only [evidenceIdentity, both, eq, Verified.andThen, Verified.pair,
      e_model, s_model, Checked.parts_pair, BinaryNatural.value_encode,
      DomainAuthority.truth_boolean, Bool.and_eq_true, beq_iff_eq] using gates.2.2.1
  have integrity : slot x.parts.2.parts.2 5 = (content x.parts.1).length ∧
      slot x.parts.2.parts.2 6 = number x.parts.1 11 := by
    simpa only [both, eq, Verified.andThen, Verified.pair, e_model, s_model,
      size, length, bytes, old, Verified.fst, Verified.snd, Checked.parts_pair,
      BinaryNatural.value_encode, DomainAuthority.truth_boolean, Bool.and_eq_true,
      beq_iff_eq, content] using gates.2.2.2.1
  exact ⟨observed, identity.2.2.2.2, integrity⟩

/-- External correctness remains a premise; under it the COMPUTED comparisons
    concern the actual file, rather than an unrelated caller success predicate. -/
theorem recovery_actual_integrity (x : Checked CoreInput)
    (success : (recovered.model x).parts.1.asNat = Disposition.prepared)
    (filesystem : FilesystemInterpretation x.parts.2.parts.2) :
    filesystem.actualVersion = number x.parts.1 8 ∧
    filesystem.actualSize = (content x.parts.1).length ∧
    filesystem.actualDigest = number x.parts.1 11 := by
  obtain ⟨observed, version, size, digest⟩ := recovery_checked_observation x success
  obtain ⟨actualSize, actualDigest⟩ := filesystem.correctObservation observed
  exact ⟨filesystem.correctIdentity.2.2.2.2.symm.trans version,
    actualSize.symm.trans size, actualDigest.symm.trans digest⟩

theorem core_recovery_actual_integrity (x : Checked CoreInput)
    (success : ((coreImplementation .recover).meaning x).parts.1.asNat = Disposition.prepared)
    (filesystem : FilesystemInterpretation x.parts.2.parts.2) :
    filesystem.actualVersion = number x.parts.1 8 ∧
    filesystem.actualSize = (content x.parts.1).length ∧
    filesystem.actualDigest = number x.parts.1 11 := by
  rw [coreImplementation_spec] at success
  simp only [coreTransition, protocol] at success
  obtain ⟨_, h⟩ := require_prepared _ _ _ x success
  obtain ⟨_, h⟩ := require_prepared _ _ _ x h
  obtain ⟨_, h⟩ := require_prepared _ _ _ x h
  obtain ⟨_, h⟩ := require_prepared _ _ _ x h
  exact recovery_actual_integrity x h filesystem

theorem read_prepared_is_ready (x : Checked CoreInput)
    (success : (coreTransition .read x).parts.1.asNat = Disposition.prepared) :
    visible x.parts.1 := by
  simp only [coreTransition, protocol] at success
  obtain ⟨_, h⟩ := require_prepared _ _ _ x success
  obtain ⟨_, h⟩ := require_prepared _ _ _ x h
  obtain ⟨_, h⟩ := require_prepared _ _ _ x h
  obtain ⟨ready, _⟩ := require_prepared _ _ _ x h
  simpa only [phaseIs, eq, Verified.andThen, Verified.pair, s_model,
    nat, constant, Checked.parts_pair, BinaryNatural.value_encode,
    DomainAuthority.truth_boolean, beq_iff_eq, visible] using ready

set_option backward.isDefEq.respectTransparency.types false in
theorem nonready_not_disclosed (x : Checked Input) (hidden : ¬ visible x.parts.2.parts.1) :
    disclose.meaning x = .left .unit := by
  rw [disclose_spec]
  cases allowed : currentlyAllowed x with
  | false => simp only [allowed, Bool.false_eq_true, ↓reduceIte]
  | true =>
    simp only [allowed, ↓reduceIte]
    have rejected : (coreTransition .read x.parts.2).parts.1.asNat ≠ Disposition.prepared := by
      intro success
      exact hidden (read_prepared_is_ready x.parts.2 success)
    simp [resultBytes, choose, tinyEq, Verified.andThen, Verified.pair, Verified.fst,
      constant, rejected, Checked.parts_pair, Checked.asNat_nat,
      DomainAuthority.truth_boolean]

/-- A repeated finish of a ready object cannot consume quota again, whether the
    expected digest matches or the request is rejected by an earlier guard. -/
theorem ready_finish_no_resettlement (x : Checked CoreInput)
    (ready : number x.parts.1 9 = Phase.ready) :
    (coreTransition .finish x).parts.2.parts.2.parts.2 = x.parts.1 := by
  have hit : DomainAuthority.truth ((phaseIs Phase.ready).model x) = true := by
    rw [phase_test, ready]
    rfl
  simp only [coreTransition, protocol, require, reject, unchanged, prepare,
    choose_next, emit_next, hit, ↓reduceIte, old_model, ite_self]

/-- Returning a reservation twice never subtracts it a second time. -/
theorem deleted_abort_no_resettlement (x : Checked CoreInput)
    (deleted : number x.parts.1 9 = Phase.deleted) :
    (coreTransition .abort x).parts.2.parts.2.parts.2 = x.parts.1 := by
  have hit : DomainAuthority.truth ((phaseIs Phase.deleted).model x) = true := by
    rw [phase_test, deleted]
    rfl
  simp only [coreTransition, protocol, require, reject, unchanged, prepare,
    choose_next, emit_next, hit, ↓reduceIte, old_model, ite_self]

/-- An unknown recovery observation retains the committed intent. This is not
    a rollback claim about a rename which may already have happened. -/
theorem unknown_recovery_no_rollback (x : Checked CoreInput)
    (unknown : slot x.parts.2.parts.2 7 = 0) :
    (coreTransition .recover x).parts.2.parts.2.parts.2 = x.parts.1 := by
  have hit : DomainAuthority.truth ((eq (e 7) (nat 0)).model x) = true := by
    rw [observation_test, unknown]
    rfl
  simp only [coreTransition, protocol, recovered, require, observed, reject, pending,
    choose_next, emit_next, hit, ↓reduceIte, old_model, ite_self]

namespace Examples

def state (phase settlement used held : Nat) (data : List Nat) : Checked State :=
  .pair (slots 12 (fun i => ([7, 11, 13, 17, 100, used, held, 10, 1,
    phase, settlement, 42][i]?).getD 0)) (Library.sequence (data.map Checked.nat))
def request (offset : Nat) (data : List Nat) : Checked Request :=
  .pair (slots 8 (fun i => ([7, 11, 13, 17, 1, offset, 42, 1][i]?).getD 0))
    (Library.sequence (data.map Checked.nat))
def evidence (version size digest observation renamed db : Nat) : Checked Evidence :=
  slots 13 (fun i => ([7, 11, 13, 17, version, size, digest, observation,
    1, 1, renamed, 1, db][i]?).getD 0)
def input (s : Checked State) (r : Checked Request) (e : Checked Evidence) : Checked CoreInput :=
  .pair s (.pair r e)

theorem exact_duplicate_is_idempotent :
    (coreTransition .part (input (state 1 1 0 10 [1, 2]) (request 0 [1, 2])
      (evidence 1 2 42 2 0 0))).parts.2.parts.2.parts.2 = state 1 1 0 10 [1, 2] := by decide +kernel

theorem conflicting_bytes_rejected :
    (coreTransition .part (input (state 1 1 0 10 [1, 2]) (request 0 [1, 3])
      (evidence 1 2 42 2 0 0))).parts.2.parts.1.asNat = Reason.partConflict := by decide +kernel

theorem offset_gap_rejected :
    (coreTransition .part (input (state 1 1 0 10 [1, 2]) (request 3 [3])
      (evidence 1 2 42 2 0 0))).parts.2.parts.1.asNat = Reason.partConflict := by decide +kernel

theorem missing_recovery_rejected :
    (coreTransition .recover (input (state 2 2 2 0 [1, 2]) (request 0 [])
      (evidence 1 0 0 1 0 0))).parts.2.parts.2.parts.2 = state 2 2 2 0 [1, 2] := by decide +kernel

theorem corrupt_recovery_rejected :
    (coreTransition .recover (input (state 2 2 2 0 [1, 2]) (request 0 [])
      (evidence 1 2 99 2 0 0))).parts.2.parts.1.asNat = Reason.evidenceMismatch := by decide +kernel

theorem unknown_publication_retains_intent :
    (coreTransition .recover (input (state 2 2 2 0 [1, 2]) (request 0 [])
      (evidence 1 2 42 0 0 0))).parts.1.asNat = Disposition.unknown := by decide +kernel

theorem aborted_reservation_cannot_finish :
    (coreTransition .finish (input (state 1 3 0 0 [1, 2]) (request 0 [])
      (evidence 1 2 42 2 0 0))).parts.2.parts.1.asNat = Reason.incompatibleSettlement := by decide +kernel

theorem replacement_failed_commit_is_orphan :
    (coreTransition .replaceResolve (input (state 3 2 2 0 [1, 2]) (request 0 [3, 4])
      (evidence 2 2 42 2 1 1))).parts.1.asNat = Disposition.orphan := by decide +kernel

theorem replacement_unknown_commit_retains_last_known :
    (coreTransition .replaceResolve (input (state 3 2 2 0 [1, 2]) (request 0 [3, 4])
      (evidence 2 2 42 2 1 0))).parts.2.parts.2.parts.1 = state 3 2 2 0 [1, 2] := by decide +kernel

theorem replacement_unknown_commit_retains_candidate :
    number (coreTransition .replaceResolve (input (state 3 2 2 0 [1, 2]) (request 0 [3, 4])
      (evidence 2 2 42 2 1 0))).parts.2.parts.2.parts.2 8 = 2 := by decide +kernel

theorem replacement_unknown_not_reported_committed :
    (coreTransition .replaceResolve (input (state 3 2 2 0 [1, 2]) (request 0 [3, 4])
      (evidence 2 2 42 2 1 0))).parts.1.asNat = Disposition.unknown := by decide +kernel

theorem deleted_abort_replay_unchanged :
    (coreTransition .abort (input (state 4 3 0 0 [1, 2]) (request 0 [])
      (evidence 1 2 42 2 0 0))).parts.2.parts.2.parts.2 = state 4 3 0 0 [1, 2] := by decide +kernel

end Examples

/- Remaining separate obligations: signed links (MAC and complete live issuer
   binding), cache generation/TTL/CAS, flight ownership/expiry, rate bounds,
   directory security, signed-i64 overflow/native lowering, transaction
   isolation, faithful filesystem observations and locked orphan cleanup.
   A valid signature is never treated as current authority. -/

end Ral.DomainStorage
