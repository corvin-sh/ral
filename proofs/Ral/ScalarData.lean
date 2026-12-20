import Ral.BinaryNaturalAdd
import Ral.BinaryNaturalSubtract
import Ral.BinaryMultiply
import Ral.SequenceTraversal
import Ral.FixedWord

set_option backward.isDefEq.respectTransparency.types false

namespace Ral.Library.Scalar
open PureTerm
abbrev magnitude := BinaryNatural.type
abbrev signedType := Ty.product .boolean magnitude
abbrev resultType (a : Ty) := Ty.sum .nat a

/-- Negative zero is normalized by constructors, but not admitted at ingress. -/
def signed (negative : Bool) (n : Nat) : Checked signedType :=
  .pair (boolean (negative && n != 0)) (BinaryNatural.encode n)
def integer (n : Int) : Checked signedType := signed (n < 0) n.natAbs
def negative (x : Checked signedType) : Bool := Binary.decodeBit x.parts.1
def magnitudeValue (x : Checked signedType) : Nat := BinaryNatural.value x.parts.2
def integerValue (x : Checked signedType) : Int :=
  if negative x then -(magnitudeValue x : Int) else magnitudeValue x

theorem pairEta (x : Checked (.product a b)) : Checked.pair x.parts.1 x.parts.2 = x := by
  obtain ⟨raw, typed⟩ := x
  cases typed
  rfl

def constant (x : Checked b) : PureFunction a b := (literal x).toFunction
def identity (a : Ty) : PureFunction a a := (ref .zero).toFunction
def fst (a b : Ty) : PureFunction (.product a b) a := (first (ref .zero)).toFunction
def snd (a b : Ty) : PureFunction (.product a b) b := (second (ref .zero)).toFunction
def both (f : PureFunction a b) (g : PureFunction a c) : PureFunction a (.product b c) :=
  (pair (call f (ref .zero)) (call g (ref .zero))).toFunction
def choose (test : PureFunction a .boolean) (yes no : PureFunction a b) : PureFunction a b :=
  (cases (call test (ref .zero))
    (call yes (ref (.successor .zero))) (call no (ref (.successor .zero)))).toFunction

theorem both_spec (f : PureFunction a b) (g : PureFunction a c) (x : Checked a) :
    (both f g).meaning x = .pair (f.meaning x) (g.meaning x) := rfl

theorem choose_spec (test : PureFunction a .boolean) (yes no : PureFunction a b) (x : Checked a) :
    (choose test yes no).meaning x =
      if Binary.decodeBit (test.meaning x) then yes.meaning x else no.meaning x := by
  have h := Binary.boolean_decodeBit (test.meaning x)
  simp only [choose, toFunction_meaning, cases_value, call_value, ref_value, Environment.cons]
  rw [← h]
  cases Binary.decodeBit (test.meaning x) <;> rfl

def not : PureFunction .boolean .boolean :=
  (cases (ref .zero) (literal (boolean false)) (literal (boolean true))).toFunction
def xor : PureFunction (.product .boolean .boolean) .boolean :=
  Binary.boolBinary (fun a b => boolean (a != b))
def isZero : PureFunction magnitude .boolean :=
  (cases (ref .zero) (literal (boolean true)) (literal (boolean false))).toFunction

theorem isZero_spec (n : Checked magnitude) :
    isZero.meaning n = boolean (decide (BinaryNatural.value n = 0)) := by
  rcases BinaryNatural.natural_cases n with h | ⟨p, h⟩
  · subst n; rfl
  · subst n
    have positive := BinaryNatural.positiveValue_pos (BinaryNatural.decodePositive p)
    simp only [BinaryNatural.value_positive]
    have nonzero : BinaryNatural.positiveValue (BinaryNatural.decodePositive p) ≠ 0 := by omega
    simp only [nonzero, decide_false]
    rfl

/-- Reusable result bind executes the next computation only after success. -/
def andThen {error : Ty} (f : PureFunction a (.sum error b)) (g : PureFunction b (.sum error c)) :
    PureFunction a (.sum error c) :=
  (cases (call f (ref .zero)) (left (ref .zero)) (call g (ref .zero))).toFunction

def ok (f : PureFunction a b) : PureFunction a (resultType b) :=
  (right (call f (ref .zero))).toFunction
def fail (code : Nat) : PureFunction a (resultType b) := constant (.left (.nat code))

theorem andThen_failure {error : Ty} (f : PureFunction a (.sum error b))
    (g : PureFunction b (.sum error c))
    (x : Checked a) (e : Checked error) (h : f.meaning x = .left e) :
    (andThen f g).meaning x = .left e := by
  simp only [andThen, toFunction_meaning, cases_value, call_value, ref_value, Environment.cons, h]
  rfl

theorem andThen_success {error : Ty} (f : PureFunction a (.sum error b))
    (g : PureFunction b (.sum error c))
    (x : Checked a) (y : Checked b) (h : f.meaning x = .right y) :
    (andThen f g).meaning x = g.meaning y := by
  simp only [andThen, toFunction_meaning, cases_value, call_value, ref_value, Environment.cons, h]
  rfl

/-- Evaluate left then right, retaining the left value; failure order is not a
    Boolean allow flag. The right computation consumes the original environment. -/
def eagerPair (leftFn : PureFunction a (resultType b)) (rightFn : PureFunction a (resultType c)) :
    PureFunction a (resultType (.product b c)) :=
  (cases (call leftFn (ref .zero)) (left (ref .zero))
    (cases (call rightFn (ref (.successor .zero))) (left (ref .zero))
      (right (pair (ref (.successor .zero)) (ref .zero))))).toFunction

theorem eagerPair_left_failure (f : PureFunction a (resultType b))
    (g : PureFunction a (resultType c)) (x : Checked a) (e : Checked .nat)
    (h : f.meaning x = .left e) : (eagerPair f g).meaning x = .left e := by
  simp only [eagerPair, toFunction_meaning, cases_value, call_value, ref_value, Environment.cons, h]
  rfl

theorem eagerPair_success (f : PureFunction a (resultType b))
    (g : PureFunction a (resultType c)) (x : Checked a) (y : Checked b) (z : Checked c)
    (hf : f.meaning x = .right y) (hg : g.meaning x = .right z) :
    (eagerPair f g).meaning x = .right (.pair y z) := by
  simp only [eagerPair, toFunction_meaning, cases_value, call_value, ref_value, Environment.cons, hf, hg]
  rfl

/-- Canonical natural to a zero-padded MSB-first word. Only width, not magnitude,
    is a P0 Nat. The caller checks the declared bound before using this adapter. -/
def lowDigits : Nat → Checked magnitude → List Bool
  | 0, _ => []
  | width + 1, n => BinaryNatural.lowBit n :: lowDigits width (BinaryNatural.half n)

def lowWord : Nat → PureFunction magnitude Binary.word
  | 0 => constant (Binary.encode [])
  | width + 1 =>
    (bind (call BinaryNatural.splitBit (ref .zero))
      (sequenceCons (first (ref .zero)) (call (lowWord width) (second (ref .zero))))).toFunction

theorem lowWord_spec (width : Nat) (n : Checked magnitude) :
    (lowWord width).meaning n = Binary.encode (lowDigits width n) := by
  induction width generalizing n with
  | zero => rfl
  | succ width ih =>
    simp only [lowWord, toFunction_meaning, bind_value, call_value, ref_value,
      Environment.cons, BinaryNatural.splitBit_spec, sequenceCons_value,
      first_value, second_value, Checked.parts_pair, ih]
    rfl

def toWord (width : Nat) : PureFunction magnitude Binary.word :=
  (lowWord width).compose (Traversal.reverseRows .boolean)

theorem toWord_spec (width : Nat) (n : Checked magnitude) :
    (toWord width).meaning n = Binary.encode (lowDigits width n).reverse := by
  rw [toWord, PureFunction.compose_meaning, lowWord_spec]
  simpa only [Binary.word, Binary.encode, List.map_reverse] using
    Traversal.reverseRows_spec ((lowDigits width n).map boolean)

def fromLowDigits : List Bool → Checked magnitude
  | [] => BinaryNatural.zero
  | digit :: rest => BinaryNatural.bit digit (fromLowDigits rest)
private def fromWordBody (context : List Ty) :
    PureTerm (.sum .unit (.product .boolean magnitude) :: context) magnitude :=
  cases (ref .zero) (literal BinaryNatural.zero) (call BinaryNatural.bitFunction (ref .zero))
private theorem fromWord_loop (env : Environment context) (digits : List Bool) :
    (sequenceFoldRun (fromWordBody context) env (digits.map boolean)).value = fromLowDigits digits := by
  induction digits with
  | nil => rfl
  | cons digit rest ih =>
    change BinaryNatural.bitFunction.meaning (.pair (boolean digit)
      (sequenceFoldRun (fromWordBody context) env (rest.map boolean)).value) = _
    rw [ih, BinaryNatural.bitFunction_spec]
    rfl

def fromWord : PureFunction Binary.word magnitude :=
  (sequenceFold (call (Traversal.reverseRows .boolean) (ref .zero))
    (fromWordBody [Binary.word])).toFunction

theorem fromWord_spec (digits : List Bool) :
    fromWord.meaning (Binary.encode digits) = fromLowDigits digits.reverse := by
  change (sequenceFoldRun _ _ (sequenceValues
    ((Traversal.reverseRows .boolean).meaning (sequence (digits.map boolean))))).value = _
  rw [Traversal.reverseRows_spec, ← List.map_reverse, sequenceValues_sequence]
  simpa only [Binary.word] using
    fromWord_loop (Environment.empty.cons (Binary.encode digits)) digits.reverse

/-- Existing full-width multiplier is the sole multiplication algorithm. This
    adapter changes only representation and preserves its explicit failure. -/
def magnitudeMultiply (width : Nat) : PureFunction (.product magnitude magnitude) (.option magnitude) :=
  (cases (call (BinaryMultiply.client width).val
    (pair (call (toWord width) (first (ref .zero)))
      (call (toWord width) (second (ref .zero)))))
    (left (literal .unit)) (right (call fromWord (ref .zero)))).toFunction

theorem lowDigits_length (width : Nat) (n : Checked magnitude) :
    (lowDigits width n).length = width := by
  induction width generalizing n with
  | zero => rfl
  | succ width ih => simp only [lowDigits, List.length_cons, ih]

theorem fromLowDigits_value (digits : List Bool) :
    BinaryNatural.value (fromLowDigits digits) = Binary.value digits.reverse := by
  induction digits with
  | nil => rfl
  | cons digit rest ih =>
    simp only [fromLowDigits, BinaryNatural.value_bit, ih, List.reverse_cons,
      BinaryMultiply.value_append, List.length_singleton, Binary.value, List.length_nil,
      Nat.pow_zero, Nat.pow_one, Nat.mul_one, Nat.add_zero, BinaryNatural.bitValue]
    omega

theorem lowDigits_value (width : Nat) (n : Checked magnitude)
    (bound : BinaryNatural.value n < 2 ^ width) :
    Binary.value (lowDigits width n).reverse = BinaryNatural.value n := by
  induction width generalizing n with
  | zero =>
    simp only [Nat.pow_zero] at bound
    change 0 = BinaryNatural.value n
    omega
  | succ width ih =>
    have split := BinaryNatural.value_half n
    simp only [BinaryNatural.bitValue] at split
    have hb : BinaryNatural.value (BinaryNatural.half n) < 2 ^ width := by
      rw [Nat.pow_succ] at bound
      omega
    simp only [lowDigits, List.reverse_cons, BinaryMultiply.value_append,
      List.length_singleton, Nat.pow_one, Binary.value, List.length_nil,
      Nat.pow_zero, Nat.mul_one, Nat.add_zero, ih _ hb]
    omega

theorem fromWord_value (digits : List Bool) :
    BinaryNatural.value (fromWord.meaning (Binary.encode digits)) = Binary.value digits := by
  rw [fromWord_spec, fromLowDigits_value, List.reverse_reverse]

theorem magnitudeMultiply_exact (width : Nat) (a b : Checked magnitude)
    (ha : BinaryNatural.value a < 2 ^ width) (hb : BinaryNatural.value b < 2 ^ width) :
    (magnitudeMultiply width).meaning (.pair a b) =
      .right (BinaryNatural.encode (BinaryNatural.value a * BinaryNatural.value b)) := by
  have product := BinaryMultiply.multiply_valid width (lowDigits width a).reverse
    (lowDigits width b).reverse
    (by rw [List.length_reverse, lowDigits_length])
    (by rw [List.length_reverse, lowDigits_length])
  have exactValue : fromWord.meaning (Binary.encode
      (BinaryMultiply.multiplyModel (lowDigits width a).reverse (lowDigits width b).reverse)) =
      BinaryNatural.encode (BinaryNatural.value a * BinaryNatural.value b) := by
    apply BinaryNatural.value_injective
    rw [fromWord_value, product.2.2, lowDigits_value width a ha,
      lowDigits_value width b hb, BinaryNatural.value_encode]
  simp only [magnitudeMultiply, toFunction_meaning, cases_value, call_value,
    pair_value, first_value, second_value, ref_value, Environment.cons,
    Checked.parts_pair, toWord_spec, left_value, right_value, literal_value]
  simp only [BinaryMultiply.client, Module.importDefinition, BinaryMultiply.definition]
  rw [product.1]
  exact congrArg Checked.right exactValue

end Ral.Library.Scalar
