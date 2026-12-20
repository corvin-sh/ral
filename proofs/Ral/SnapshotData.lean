import Ral.DomainAuthority
import Ral.LibraryEquality
import Ral.FixedWord
import Ral.SequenceTraversal

namespace Ral.SnapshotData

open PureTerm Library

/-- Logical admission bounds. Byte counts are serialized-size adapter inputs;
    row counts are always computed from the actual checked sequence. -/
structure Policy where
  rows : Nat
  bytes : Fin (2 ^ 64)
  active : Nat
  lifetime : Fin (2 ^ 64)
  page : Nat
  deriving DecidableEq, Repr

def production : Policy := ⟨1000, 8 * 1024 * 1024, 100, 86400, 100⟩

/-- Machine-sized scalar inputs use structural bits, never magnitude-sized folds. -/
abbrev Scalar := Library.FixedWord.type 64
def scalarValue (value : Checked Scalar) : Nat := Library.FixedWord.value 64 value

/-- Injective canonical representations of the entire query, entire authority,
    and optional history generation, respectively. These are not hashes. -/
abbrev Binding := Ty.product (.list .nat) (.product (.list .nat) (.list .nat))
/-- Frozen ordered payloads, complete protected-source keys, and opaque aggregate.
    A source key's injective encoding includes both table and row identity. -/
abbrev Content (item aggregate : Ty) := Ty.product Binding
  (.product (.list item) (.product (.list .nat) aggregate))
abbrev Snapshot (item aggregate : Ty) := Ty.product Scalar (Content item aggregate)
/-- Clock, live full binding, corresponding source keys, freshly acquired facts. -/
abbrev Current := Ty.product Scalar (.product Binding (.product (.list .nat) DomainAuthority.Facts))
abbrev Page (item aggregate : Ty) := Ty.product (.list item)
  (.product .nat (.product aggregate (.option .nat)))
abbrev Result (item aggregate : Ty) := Ty.sum .unit
  (.product (Snapshot item aggregate) (Page item aggregate))
abbrev CreateInput (item aggregate : Ty) := Ty.product Current
  (.product Scalar (.product .nat (.product .nat (Content item aggregate))))
/-- Offset, limit, and an alignment witness. The adapter can supply offset/limit;
    P0 checks offset = witness * limit rather than trusting that division. -/
abbrev ContinueInput (item aggregate : Ty) := Ty.product Current
  (.product (Snapshot item aggregate) (.product .nat (.product .nat .nat)))

/-- Small syntax constructors; all generate existing P0, not new primitives. -/
def constant (value : Checked b) : PureFunction a b := (literal value).toFunction
def fst (a b : Ty) : PureFunction (.product a b) a := (first (ref .zero)).toFunction
def snd (a b : Ty) : PureFunction (.product a b) b := (second (ref .zero)).toFunction
def fork (f : PureFunction a b) (g : PureFunction a c) : PureFunction a (.product b c) :=
  (pair (call f (ref .zero)) (call g (ref .zero))).toFunction
def choose (test : PureFunction a .boolean) (yes no : PureFunction a b) : PureFunction a b :=
  (cases (call test (ref .zero)) (call yes (ref (.successor .zero)))
    (call no (ref (.successor .zero)))).toFunction
def conjunction (a b : PureFunction input .boolean) : PureFunction input .boolean :=
  (fork a b).compose DomainAuthority.conjunction

def le (a b : PureFunction input .nat) : PureFunction input .boolean :=
  (fork a b).compose lessEqual
def eqNat (a b : PureFunction input .nat) : PureFunction input .boolean :=
  (fork a b).compose equal
def plus (a b : PureFunction input .nat) : PureFunction input .nat :=
  (fork b a).compose add
def number (n : Nat) : PureFunction input .nat := constant (.nat n)

@[simp] theorem constant_spec (value : Checked b) (x : Checked a) :
    (constant value).meaning x = value := rfl
@[simp] theorem fst_spec (x : Checked (.product a b)) : (fst a b).meaning x = x.parts.1 := rfl
@[simp] theorem snd_spec (x : Checked (.product a b)) : (snd a b).meaning x = x.parts.2 := rfl
@[simp] theorem fork_spec (f : PureFunction a b) (g : PureFunction a c) (x : Checked a) :
    (fork f g).meaning x = .pair (f.meaning x) (g.meaning x) := rfl

theorem nat_eta (x : Checked .nat) : Checked.nat x.asNat = x := by
  obtain ⟨raw, typed⟩ := x; cases typed; rfl

theorem pair_eta (x : Checked (.product a b)) : Checked.pair x.parts.1 x.parts.2 = x := by
  obtain ⟨raw, typed⟩ := x; cases typed; rfl

set_option backward.isDefEq.respectTransparency.types false in
@[simp] theorem choose_spec (test : PureFunction a .boolean) (yes no : PureFunction a b)
    (x : Checked a) :
    (choose test yes no).meaning x =
      if DomainAuthority.truth (test.meaning x) then yes.meaning x else no.meaning x := by
  simp only [choose, toFunction_meaning, cases_value, call_value, ref_value, Environment.cons]
  rw [← DomainAuthority.boolean_truth (test.meaning x)]
  cases DomainAuthority.truth (test.meaning x) <;> rfl

@[simp] theorem conjunction_spec (a b : PureFunction input .boolean) (x : Checked input) :
    (conjunction a b).meaning x = boolean
      (DomainAuthority.truth (a.meaning x) && DomainAuthority.truth (b.meaning x)) := by
  simp only [conjunction, PureFunction.compose_meaning, fork_spec, DomainAuthority.conjunction_spec]
@[simp] theorem le_spec (a b : PureFunction input .nat) (x : Checked input) :
    (le a b).meaning x = boolean (decide ((a.meaning x).asNat ≤ (b.meaning x).asNat)) := by
  simp only [le, PureFunction.compose_meaning, fork_spec, lessEqual_checked_spec]
@[simp] theorem eqNat_spec (a b : PureFunction input .nat) (x : Checked input) :
    (eqNat a b).meaning x = boolean ((a.meaning x).asNat == (b.meaning x).asNat) := by
  simp only [eqNat, PureFunction.compose_meaning, fork_spec, DomainAuthority.nat_equal_spec]
@[simp] theorem plus_spec (a b : PureFunction input .nat) (x : Checked input) :
    (plus a b).meaning x = .nat ((a.meaning x).asNat + (b.meaning x).asNat) := by
  simp only [plus, PureFunction.compose_meaning, fork_spec]
  simpa only [nat_eta, Nat.add_comm] using add_spec (b.meaning x).asNat (a.meaning x).asNat

def scalarNumber (n : Fin (2 ^ 64)) : PureFunction input Scalar :=
  constant (FixedWord.ofNat 64 n.val)
def scalarLe (a b : PureFunction input Scalar) : PureFunction input .boolean :=
  (fork a b).compose (FixedWord.client 64).val.lessEqual
def scalarLt (a b : PureFunction input Scalar) : PureFunction input .boolean :=
  (fork a b).compose (FixedWord.lessThan 64)

@[simp] theorem scalarNumber_spec (n : Fin (2 ^ 64)) (x : Checked input) :
    scalarValue ((scalarNumber n).meaning x) = n.val :=
  FixedWord.ofNat_exact 64 n.val n.isLt

set_option backward.isDefEq.respectTransparency.types false in
@[simp] theorem scalarLe_spec (a b : PureFunction input Scalar) (x : Checked input) :
    (scalarLe a b).meaning x =
      boolean (decide (scalarValue (a.meaning x) ≤ scalarValue (b.meaning x))) := by
  simp only [scalarLe, PureFunction.compose_meaning, fork_spec, scalarValue]
  erw [FixedWord.client_lessEqual_spec]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
@[simp] theorem scalarLt_spec (a b : PureFunction input Scalar) (x : Checked input) :
    (scalarLt a b).meaning x =
      boolean (decide (scalarValue (a.meaning x) < scalarValue (b.meaning x))) := by
  simp only [scalarLt, PureFunction.compose_meaning, fork_spec, scalarValue]
  erw [FixedWord.lessThan_spec]
  rfl

/-- Alignment is computed by addition, with no division oracle. Nat-fold costs
    depend on magnitudes and are not claims about native operational efficiency. -/
def multiply : PureFunction (.product .nat .nat) .nat :=
  (natFold (first (ref .zero)) (literal (.nat 0))
    (call add (pair (second (ref (.successor (.successor .zero))))
      (ref (.successor .zero))))).toFunction

theorem multiply_loop (env : Environment [.product .nat .nat]) (n index value : Nat) :
    (natLoopRun (call add (pair (second (ref (.successor (.successor .zero))))
      (ref (.successor .zero)))) env n index (.nat value)).value =
      .nat (value + n * (env .zero).parts.2.asNat) := by
  induction n generalizing index value with
  | zero => simp only [Nat.zero_mul, Nat.add_zero]; rfl
  | succ n ih =>
    change (natLoopRun _ env n (index + 1)
      (add.meaning (.pair (env .zero).parts.2 (.nat value)))).value = _
    have h := add_spec (env .zero).parts.2.asNat value
    rw [nat_eta] at h
    rw [h, ih]
    congr 1
    simp [Nat.succ_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem multiply_spec (x : Checked (.product .nat .nat)) :
    multiply.meaning x = .nat (x.parts.1.asNat * x.parts.2.asNat) := by
  change (natLoopRun _ (Environment.empty.cons x) x.parts.1.asNat 0 (.nat 0)).value = _
  rw [multiply_loop]
  simp only [Nat.zero_add, Environment.cons]

abbrev SliceInput (item : Ty) := Ty.product .nat (.product .nat (.list item))
def slice (item : Ty) : PureFunction (SliceInput item) (.list item) :=
  (call (Traversal.takeRowsClient item).val (pair (first (second (ref .zero)))
    (call (Library.drop item) (pair (first (ref .zero)) (second (second (ref .zero))))))).toFunction

theorem slice_spec (offset count : Nat) (values : List (Checked item)) :
    (slice item).meaning (.pair (.nat offset) (.pair (.nat count) (sequence values))) =
      sequence ((values.drop offset).take count) := by
  simp only [slice, toFunction_meaning, call_value, pair_value, first_value, second_value,
    ref_value, Environment.cons, Checked.parts_pair, drop_spec,
    Traversal.takeRowsClient_spec, sequenceValues_sequence, Checked.asNat_nat]

theorem slice_checked (x : Checked (SliceInput item)) :
    (slice item).meaning x = sequence
      (((sequenceValues x.parts.2.parts.2).drop x.parts.1.asNat).take x.parts.2.parts.1.asNat) := by
  have h := slice_spec x.parts.1.asNat x.parts.2.parts.1.asNat (sequenceValues x.parts.2.parts.2)
  simpa only [nat_eta, sequence_sequenceValues, pair_eta] using h

theorem slice_count (offset count : Nat) (values : List (Checked item)) :
    (sequenceValues ((slice item).meaning
      (.pair (.nat offset) (.pair (.nat count) (sequence values))))).length =
      min count (values.length - offset) := by
  rw [slice_spec, sequenceValues_sequence, List.length_take, List.length_drop]

theorem page_partition (offset count : Nat) (values : List (Checked item)) :
    (values.drop offset).take count ++ (values.drop offset).drop count = values.drop offset :=
  List.take_append_drop count (values.drop offset)

/-- Order is inherited from the frozen sequence, not proved of an SQL query. -/
theorem page_order (relation : Checked item → Checked item → Prop)
    (values : List (Checked item)) (ordered : values.Pairwise relation) (offset count : Nat) :
    ((values.drop offset).take count).Pairwise relation :=
  List.Pairwise.take (List.Pairwise.drop ordered)

end Ral.SnapshotData
