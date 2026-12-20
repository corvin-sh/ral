import Ral.DomainWork
import Ral.DomainSaga
import Ral.LibraryEquality

namespace Ral.DomainWorkLifecycle

/- Local transaction snapshots, not a model of SQLite locking or durability.
   Byte strings are complete UTF-8 byte sequences, never hashes. Scalar payloads
   use the existing Work adapter's injective scalar encoding. Fresh authority
   facts must be bound to the indicated producer, target and read/write action.
   Stored rows are unique by (kind,name,id); the supplied table is complete.
   These are snapshot/descriptor premises, not caller-supplied decision bits. -/
abbrev N := Library.BinaryNatural.type
abbrev Bytes := Ty.list .nat
/-- Source-scoped Orders output (stock,reserved,completed), all fields retained.
    JSON serialization/parsing is an adapter boundary, not a hash of the output. -/
abbrev Orders := Ty.product N (.product N N)
/-- Work snapshot, name, ordering key, history, immutable original due time,
    decoded Orders output, fresh target facts, optional declared compensation name.
    Numeric name/key/generation slots of Snapshot are normalized at composition;
    all lifecycle identity checks use the complete byte strings instead. -/
abbrev Row := Ty.product DomainWork.SnapshotTy
  (.product Bytes (.product Bytes (.product Bytes (.product N
    (.product (.option Orders) (.product DomainAuthority.Facts (.option Bytes)))))))
/-- Event id, exact decoded enqueue envelope, fresh source authority, delivered.
    Parsing the envelope and UTF-8/JSON validity remain typed-adapter premises. -/
abbrev Event := Ty.product Bytes (.product Row (.product DomainAuthority.Facts .boolean))
abbrev State := Ty.product (.list Row) (.list Event)
abbrev Input := Ty.product Row (.product DomainWork.RequestTy
  (.product Bytes (.product Bytes State)))
/-- Complete command identity is tagged, not reduced to a checksum. -/
abbrev Command := Ty.sum Row Row
/-- Code, entire successor, optional disclosed row, optional publication command.
    Codes: 0 idle/cleanup, 1 inserted, 2 duplicate, 3 status, 4 claimed,
    5 compensation requested; 10 denied, 11 absent,
    12 immutable conflict, 13 message version, 14 invalid input, 15 exhausted,
    16 stale history, 17 invalid state, 18 stale claim, 19 effect precondition.
    Outbox handoff retains enqueue's inserted/duplicate reply code. -/
abbrev Result := Ty.product .nat (.product State (.product (.option Row) (.option Command)))

/-- Proof-carrying combinators keep the ordinary recursive list model separate
    from the P0 program. The only externally admitted functions below have an
    existing universal theorem. In particular no arbitrary model is executable. -/
structure Computation (a b : Ty) where
  code : PureFunction a b
  model : Checked a → Checked b
  correct : ∀ x, code.meaning x = model x

namespace Computation
open PureTerm

def identity : Computation a a := ⟨(ref .zero).toFunction, id, fun _ => rfl⟩
def constant (v : Checked b) : Computation a b :=
  ⟨(literal v).toFunction, fun _ => v, fun _ => rfl⟩
def first : Computation (.product a b) a :=
  ⟨(PureTerm.first (ref .zero)).toFunction, fun x => x.parts.1, fun _ => rfl⟩
def second : Computation (.product a b) b :=
  ⟨(PureTerm.second (ref .zero)).toFunction, fun x => x.parts.2, fun _ => rfl⟩
def compose (f : Computation a b) (g : Computation b c) : Computation a c where
  code := f.code.compose g.code
  model x := g.model (f.model x)
  correct x := by rw [PureFunction.compose_meaning, f.correct, g.correct]
def pair (f : Computation a b) (g : Computation a c) : Computation a (.product b c) where
  code := (PureTerm.pair (call f.code (ref .zero)) (call g.code (ref .zero))).toFunction
  model x := .pair (f.model x) (g.model x)
  correct x := by change Checked.pair (f.code.meaning x) (g.code.meaning x) = _; rw [f.correct, g.correct]
def left (f : Computation a b) : Computation a (.sum b c) where
  code := (PureTerm.left (call f.code (ref .zero))).toFunction
  model x := .left (f.model x)
  correct x := by change Checked.left (f.code.meaning x) = _; rw [f.correct]
def right (f : Computation a c) : Computation a (.sum b c) where
  code := (PureTerm.right (call f.code (ref .zero))).toFunction
  model x := .right (f.model x)
  correct x := by change Checked.right (f.code.meaning x) = _; rw [f.correct]

def branchModel (test : Checked (.sum l r)) (x : Checked a)
    (yes : Checked (.product l a) → Checked b)
    (no : Checked (.product r a) → Checked b) : Checked b :=
  match test.branch with
  | .inl v => yes (.pair v x)
  | .inr v => no (.pair v x)

set_option backward.isDefEq.respectTransparency.types false in
def branch (test : Computation a (.sum l r))
    (yes : Computation (.product l a) b) (no : Computation (.product r a) b) : Computation a b where
  code := (cases (call test.code (ref .zero))
    (call yes.code (PureTerm.pair (ref .zero) (ref (.successor .zero))))
    (call no.code (PureTerm.pair (ref .zero) (ref (.successor .zero))))).toFunction
  model x := branchModel (test.model x) x yes.model no.model
  correct x := by
    simp only [toFunction_meaning, cases_value, call_value, ref_value, pair_value, Environment.cons]
    rw [test.correct]
    cases h : (test.model x).branch <;>
      simp only [branchModel, h, yes.correct, no.correct]

def choose (test : Computation a .boolean) (yes no : Computation a b) : Computation a b :=
  branch test (second.compose yes) (second.compose no)
def bool (value : Bool) : Computation a .boolean := constant (Library.boolean value)
def both (a b : Computation x .boolean) : Computation x .boolean := choose a b (bool false)
def either (a b : Computation x .boolean) : Computation x .boolean := choose a (bool true) b
def negate (a : Computation x .boolean) : Computation x .boolean := choose a (bool false) (bool true)
def number (n : Nat) : Computation a N := constant (Library.BinaryNatural.encode n)
def small (n : Nat) : Computation a .nat := constant (.nat n)
def binary (f : PureFunction (.product a b) c) (m : Checked a → Checked b → Checked c)
    (h : ∀ a b, f.meaning (.pair a b) = m a b) : Computation (.product a b) c where
  code := (call f (PureTerm.pair (PureTerm.first (ref .zero)) (PureTerm.second (ref .zero)))).toFunction
  model x := m x.parts.1 x.parts.2
  correct x := h x.parts.1 x.parts.2
/-- Instantiate the equality provider only after the abstract proof has checked;
    elaboration must not normalize a production binary comparator to compare
    two definitionally equal proof types. -/
def equality (provider : Library.Equality item) : Computation (.product item item) .boolean :=
  binary provider.compare (fun a b => Library.boolean (decide (a = b))) provider.correct
def equal (a b : Computation x N) : Computation x .boolean :=
  (pair a b).compose (equality Library.BinaryNatural.equality)
def le (a b : Computation x N) : Computation x .boolean :=
  (pair a b).compose (binary Library.BinaryNatural.lessEqual
    (fun a b => Library.boolean (decide (Library.BinaryNatural.value a ≤ Library.BinaryNatural.value b)))
    Library.BinaryNatural.lessEqual_checked)
def add (a b : Computation x N) : Computation x N :=
  (pair a b).compose (binary Library.BinaryNaturalAdd.add
    (fun a b => Library.BinaryNatural.encode (Library.BinaryNatural.value a + Library.BinaryNatural.value b))
    Library.BinaryNaturalAdd.add_checked)

namespace ByteEquality

/-- A transient unary spine replaces quadratic repeated predecessor walks.
    This is P0 code, not host equality or a byte-range assumption. Building n
    cells and consuming m positions takes O(n+m) logical work/credits; the
    additional spine has O(n) nodes. Exact credits still come from PureTerm. -/
private def spineBody (context : List Ty) :
    PureTerm (.nat :: (.list .unit) :: context) (.list .unit) :=
  Library.sequenceCons (PureTerm.literal Checked.unit) (PureTerm.ref (.successor .zero))

private theorem spine_loop (env : Environment context) (count index size : Nat) :
    (PureTerm.natLoopRun (spineBody context) env count index
      (Library.sequence (List.replicate size Checked.unit))).value =
      Library.sequence (List.replicate (size + count) Checked.unit) := by
  induction count generalizing index size with
  | zero => simp only [PureTerm.natLoopRun, Nat.add_zero]
  | succ count ih =>
    change (PureTerm.natLoopRun (spineBody context) env count (index + 1)
      (Library.sequence (List.replicate (size + 1) Checked.unit))).value = _
    rw [ih]
    congr 2 <;> omega

private def spine : PureFunction .nat (.list .unit) :=
  (PureTerm.natFold (PureTerm.ref .zero) (PureTerm.literal (Library.sequence []))
    (spineBody [.nat])).toFunction

private theorem spine_spec (n : Nat) :
    spine.meaning (.nat n) = Library.sequence (List.replicate n Checked.unit) := by
  change (PureTerm.natLoopRun (spineBody [.nat])
    (Environment.empty.cons (.nat n)) n 0 (Library.sequence (List.replicate 0 Checked.unit))).value = _
  simpa only [Nat.zero_add] using spine_loop (Environment.empty.cons (.nat n)) n 0 0

private abbrev State := Ty.product (.list .unit) .boolean

/-- Empty consumption permanently invalidates the comparison. Otherwise retain
    the flag and consume one unit; no natural predecessor is evaluated. -/
private def consume : PureFunction State State :=
  (PureTerm.cases (PureTerm.unroll (PureTerm.first (PureTerm.ref .zero)))
    (PureTerm.pair (PureTerm.literal (Library.sequence []))
      (PureTerm.literal (Library.boolean false)))
    (PureTerm.pair (PureTerm.second (PureTerm.ref .zero))
      (PureTerm.second (PureTerm.ref (.successor .zero))))).toFunction

private theorem consume_empty (good : Bool) :
    consume.meaning (.pair (Library.sequence []) (Library.boolean good)) =
      .pair (Library.sequence []) (Library.boolean false) := rfl

private theorem consume_cons (values : List (Checked .unit)) (good : Bool) :
    consume.meaning (.pair (Library.sequence (Checked.unit :: values)) (Library.boolean good)) =
      .pair (Library.sequence values) (Library.boolean good) := rfl

/-- Strengthening the invariant by the initial flag makes overshoot sticky for
    every n,m, including zero and values outside the byte range. -/
private theorem consume_loop (env : Environment context) (count index size : Nat) (good : Bool) :
    (PureTerm.natLoopRun (PureTerm.call consume (PureTerm.ref (.successor .zero)))
      env count index
      (.pair (Library.sequence (List.replicate size Checked.unit)) (Library.boolean good))).value =
      .pair (Library.sequence (List.replicate (size - count) Checked.unit))
        (Library.boolean (good && decide (count ≤ size))) := by
  induction count generalizing index size good with
  | zero => simp [PureTerm.natLoopRun]
  | succ count ih =>
    change (PureTerm.natLoopRun (PureTerm.call consume (PureTerm.ref (.successor .zero)))
      env count (index + 1)
      (consume.meaning (.pair (Library.sequence (List.replicate size Checked.unit))
        (Library.boolean good)))).value = _
    cases size with
    | zero =>
      rw [show List.replicate 0 Checked.unit = [] from rfl, consume_empty]
      simpa using ih (index + 1) 0 false
    | succ size =>
      rw [show List.replicate (size + 1) Checked.unit =
        Checked.unit :: List.replicate size Checked.unit from rfl, consume_cons]
      rw [ih (index + 1) size good]
      simp

private def finish : PureFunction State .boolean :=
  (PureTerm.cases (PureTerm.second (PureTerm.ref .zero))
    (PureTerm.cases (PureTerm.unroll (PureTerm.first (PureTerm.ref (.successor .zero))))
      (PureTerm.literal (Library.boolean true)) (PureTerm.literal (Library.boolean false)))
    (PureTerm.literal (Library.boolean false))).toFunction

private theorem finish_spec (size : Nat) (good : Bool) :
    finish.meaning (.pair (Library.sequence (List.replicate size Checked.unit))
      (Library.boolean good)) = Library.boolean (good && decide (size = 0)) := by
  cases good <;> cases size <;> rfl

private def compare : PureFunction (.product .nat .nat) .boolean :=
  (PureTerm.bind
    (PureTerm.natFold (PureTerm.second (PureTerm.ref .zero))
      (PureTerm.pair (PureTerm.call spine (PureTerm.first (PureTerm.ref .zero)))
        (PureTerm.literal (Library.boolean true)))
      (PureTerm.call consume (PureTerm.ref (.successor .zero))))
    (PureTerm.call finish (PureTerm.ref .zero))).toFunction

private theorem compare_spec (n m : Nat) :
    compare.meaning (.pair (.nat n) (.nat m)) = Library.boolean (decide (n = m)) := by
  simp only [compare, PureTerm.toFunction_meaning, PureTerm.bind_value,
    PureTerm.call_value, PureTerm.ref_value, PureTerm.natFold_value,
    PureTerm.pair_value, PureTerm.first_value, PureTerm.second_value,
    PureTerm.literal_value, Environment.cons, Checked.parts_pair,
    spine_spec, Checked.asNat_nat, consume_loop, Bool.true_and, finish_spec]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.sub_eq_zero_iff_le]
  omega

/-- A universally proved provider for arbitrary natural atoms, not just bytes.
    Only Work's complete-byte-string comparator selects this implementation. -/
private def provider : Library.Equality .nat where
  compare := compare
  correct := by
    intro x y
    obtain ⟨x, hx⟩ := x
    obtain ⟨y, hy⟩ := y
    cases hx
    rename_i n
    cases hy
    rename_i m
    change compare.meaning (.pair (.nat n) (.nat m)) =
      Library.boolean (decide ((Checked.nat n) = .nat m))
    rw [compare_spec]
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, Checked.nat, Subtype.mk.injEq, Value.nat.injEq]

end ByteEquality

def equalBytes (a b : Computation x Bytes) : Computation x .boolean :=
  (pair a b).compose (equality (Library.sequenceEquality ByteEquality.provider))
def smallEqual (a b : Computation x .nat) : Computation x .boolean :=
  (pair a b).compose (equality Library.natEquality)
def smallLe (a b : Computation x .nat) : Computation x .boolean :=
  (pair a b).compose (binary Library.lessEqual
    (fun a b => Library.boolean (decide (a.asNat ≤ b.asNat))) Library.lessEqual_checked_spec)
def cons (head : Computation a item) (tail : Computation a (.list item)) : Computation a (.list item) where
  code := (Library.sequenceCons (call head.code (ref .zero)) (call tail.code (ref .zero))).toFunction
  model x := Library.sequence (head.model x :: Library.sequenceValues (tail.model x))
  correct x := by
    change Checked.roll (d := .sum (.constant .unit) (.product (.constant item) .recursive))
      (.right (.pair (head.code.meaning x) (tail.code.meaning x))) = _
    rw [head.correct, tail.correct]
    simp only [Library.sequence, Library.sequence_sequenceValues]

def foldBody (initial : Computation a b) (step : Computation (.product item (.product b a)) b) :
    PureTerm (.sum .unit (.product item b) :: [a]) b :=
  cases (ref .zero)
    (call initial.code (ref (.successor (.successor .zero))))
    (call step.code (PureTerm.pair (PureTerm.first (ref .zero))
      (PureTerm.pair (PureTerm.second (ref .zero)) (ref (.successor (.successor .zero))))))

def fold (items : Computation a (.list item)) (initial : Computation a b)
    (step : Computation (.product item (.product b a)) b) : Computation a b where
  code := (sequenceFold (call items.code (ref .zero)) (foldBody initial step)).toFunction
  model x := (Library.sequenceValues (items.model x)).foldr
    (fun head acc => step.model (.pair head (.pair acc x))) (initial.model x)
  correct x := by
    change (sequenceFoldRun (foldBody initial step) (Environment.empty.cons x)
      (Library.sequenceValues (items.code.meaning x))).value = _
    rw [items.correct]
    apply sequenceFold_value
    · exact initial.correct x
    · intro head acc
      exact step.correct (.pair head (.pair acc x))

/-- Local sequencing evaluates the first result once, unlike textual substitution. -/
def bind (value : Computation a b) (body : Computation (.product b a) c) : Computation a c where
  code := (PureTerm.bind (call value.code (ref .zero))
    (call body.code (PureTerm.pair (ref .zero) (ref (.successor .zero))))).toFunction
  model x := body.model (.pair (value.model x) x)
  correct x := by
    change body.code.meaning (.pair (value.code.meaning x) x) = _
    rw [value.correct, body.correct]

def authority : Computation DomainAuthority.Facts .boolean :=
  ⟨DomainAuthority.authority, fun f => Library.boolean (DomainAuthority.permitted f), DomainAuthority.authority_spec⟩

def work (op : DomainWork.Operation) : Computation DomainWork.Input DomainWork.Result :=
  ⟨DomainWork.client op, fun x => DomainWork.encodeOutcome
    (DomainWork.transition op x.parts.1 (DomainWork.decode x.parts.2.parts.1)
      (DomainWork.decodeRequest x.parts.2.parts.2.parts.1)
      ((Library.sequenceValues x.parts.2.parts.2.parts.2).map DomainWork.decode)),
    DomainWork.client_spec op⟩
def saga (op : DomainSaga.Operation) : Computation DomainSaga.Input DomainSaga.Result :=
  ⟨DomainSaga.client op, fun x => DomainSaga.encodeOutcome
    (DomainSaga.transition op x.parts.1 (DomainSaga.decode x.parts.2.parts.1)
      (DomainSaga.decodeClaim x.parts.2.parts.2)), DomainSaga.client_spec op⟩

end Computation

end Ral.DomainWorkLifecycle
