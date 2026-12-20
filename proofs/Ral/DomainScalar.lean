import Ral.ScalarData
import Ral.DomainStorage
import Ral.StorageAccessData
import Ral.ProtocolData

set_option backward.isDefEq.respectTransparency.types false

namespace Ral.DomainScalar
open Library DomainStorage
open DomainStorage.Verified
abbrev V := DomainStorage.Verified

/- Source applicability: verify/tests.rs:965-1196, codegen.rs:456-510,
   runtime/src/bigint.rs. These functions compute on full binary magnitudes;
   they do not establish the Rust adapter or discharge ScalarLowering. -/
abbrev Signed := Library.Scalar.signedType
abbrev Magnitude := Library.Scalar.magnitude
abbrev Result (a : Ty) := Library.Scalar.resultType a
abbrev Bytes := Ty.list Magnitude

def invert : V .boolean .boolean :=
  ⟨Library.Scalar.not, fun x => boolean (!DomainAuthority.truth x), by
    intro x
    rw [← DomainAuthority.boolean_truth x]
    cases DomainAuthority.truth x <;> rfl⟩
def neg (f : V a .boolean) : V a .boolean := f.andThen invert

def succeed {error : Ty} (f : V a b) : V a (.sum error b) where
  code := (PureTerm.right (PureTerm.call f.code (PureTerm.ref .zero))).toFunction
  model x := .right (f.model x)
  correct x := by change Checked.right (f.code.meaning x) = _; rw [f.correct]
def failure (n : Nat) : V a (Result b) := constant (.left (.nat n))

def bindResult {error : Ty} (f : V a (.sum error b)) (g : V b (.sum error c)) :
    V a (.sum error c) where
  code := Scalar.andThen f.code g.code
  model x := match (f.model x).branch with
    | .inl error => .left error
    | .inr value => g.model value
  correct x := by
    simp only [Scalar.andThen, PureTerm.toFunction_meaning, PureTerm.cases_value,
      PureTerm.call_value, PureTerm.ref_value, Environment.cons]
    rw [f.correct]
    cases (f.model x).branch <;>
      simp only [PureTerm.left_value, PureTerm.ref_value, Environment.cons, g.correct]

def guard (test : V a .boolean) (code : Nat) : V a (Result a) :=
  choose test (succeed (identity a)) (failure code)

def normalize : V Signed Signed :=
  choose (eq snd (nat 0)) (pair (constant (boolean false)) snd) (identity Signed)
def reverseSign : V Signed Signed := (pair (neg fst) snd).andThen normalize

def sameSign : V (.product Signed Signed) .boolean :=
  choose (fst.andThen fst) (snd.andThen fst) (neg (snd.andThen fst))

def rawAdd : V (.product Signed Signed) Signed :=
  (choose sameSign
    (pair (fst.andThen fst) (add (fst.andThen snd) (snd.andThen snd)))
    (choose (le (fst.andThen snd) (snd.andThen snd))
      (pair (snd.andThen fst) (sub (snd.andThen snd) (fst.andThen snd)))
      (pair (fst.andThen fst) (sub (fst.andThen snd) (snd.andThen snd))))).andThen normalize

def rawSubtract : V (.product Signed Signed) Signed :=
  (pair fst (snd.andThen reverseSign)).andThen rawAdd

def canonical : V Signed .boolean :=
  neg (both fst (eq snd (nat 0)))

def within (negativeLimit positiveLimit : Nat) : V Signed .boolean :=
  both canonical (choose fst (le snd (nat negativeLimit)) (le snd (nat positiveLimit)))

def checkBounds (negativeLimit positiveLimit : Nat) : V Signed (Result Signed) :=
  guard (within negativeLimit positiveLimit) 2

def checkedNegate (negativeLimit positiveLimit : Nat) : V Signed (Result Signed) :=
  bindResult (guard (within negativeLimit positiveLimit) 1)
    (reverseSign.andThen (checkBounds negativeLimit positiveLimit))

def checkedBinary (negativeLimit positiveLimit : Nat)
    (operation : V (.product Signed Signed) Signed) : V (.product Signed Signed) (Result Signed) :=
  bindResult (guard (both (fst.andThen (within negativeLimit positiveLimit))
    (snd.andThen (within negativeLimit positiveLimit))) 1)
    (operation.andThen (checkBounds negativeLimit positiveLimit))

def checkedAdd (negativeLimit positiveLimit : Nat) := checkedBinary negativeLimit positiveLimit rawAdd
def checkedSubtract (negativeLimit positiveLimit : Nat) := checkedBinary negativeLimit positiveLimit rawSubtract

def naturalProduct (width : Nat) : V (.product Magnitude Magnitude) (Result Magnitude) where
  code := (PureTerm.cases
    (PureTerm.call ((both (le fst (nat (2 ^ width - 1)))
      (le snd (nat (2 ^ width - 1)))).code) (PureTerm.ref .zero))
    (PureTerm.cases (PureTerm.call (Scalar.magnitudeMultiply width)
      (PureTerm.ref (.successor .zero)))
      (PureTerm.left (PureTerm.literal (.nat 2))) (PureTerm.right (PureTerm.ref .zero)))
    (PureTerm.left (PureTerm.literal (.nat 1)))).toFunction
  model x := if BinaryNatural.value x.parts.1 < 2 ^ width ∧
      BinaryNatural.value x.parts.2 < 2 ^ width then
    .right (BinaryNatural.encode (BinaryNatural.value x.parts.1 * BinaryNatural.value x.parts.2))
    else .left (.nat 1)
  correct x := by
    have power := Nat.two_pow_pos width
    have htest := (both (le (fst : V (.product Magnitude Magnitude) Magnitude) (nat (2 ^ width - 1)))
      (le snd (nat (2 ^ width - 1)))).correct x
    simp only [PureTerm.toFunction_meaning, PureTerm.cases_value, PureTerm.call_value,
      PureTerm.ref_value, Environment.cons, PureTerm.left_value, PureTerm.right_value,
      PureTerm.literal_value]
    simp only [Ty.boolean] at htest ⊢
    rw [htest]
    simp only [both, le, pair, andThen, fst, snd, nat, constant, Checked.parts_pair,
      BinaryNatural.value_encode, DomainAuthority.truth_boolean]
    by_cases ha : BinaryNatural.value x.parts.1 < 2 ^ width
    · by_cases hb : BinaryNatural.value x.parts.2 < 2 ^ width
      · have la : BinaryNatural.value x.parts.1 ≤ 2 ^ width - 1 := by omega
        have lb : BinaryNatural.value x.parts.2 ≤ 2 ^ width - 1 := by omega
        simp only [la, lb, decide_true, Bool.and_self, ha, hb, and_self, ↓reduceIte]
        have law := Scalar.magnitudeMultiply_exact width x.parts.1 x.parts.2 ha hb
        rw [Scalar.pairEta] at law
        simp only [boolean, Checked.branch_left]
        rw [law]
        rfl
      · have lb : ¬ BinaryNatural.value x.parts.2 ≤ 2 ^ width - 1 := by omega
        simp [lb, hb, boolean, Checked.branch_right]
    · have la : ¬ BinaryNatural.value x.parts.1 ≤ 2 ^ width - 1 := by omega
      simp [la, ha, boolean, Checked.branch_right]

/-- Sign is retained while the existing word multiplier computes the magnitude. -/
def rawMultiply (width : Nat) : V (.product Signed Signed) (Result Signed) where
  code := (PureTerm.cases
    (PureTerm.call (naturalProduct width).code
      (PureTerm.pair (PureTerm.second (PureTerm.first (PureTerm.ref .zero)))
        (PureTerm.second (PureTerm.second (PureTerm.ref .zero)))))
    (PureTerm.left (PureTerm.ref .zero))
    (PureTerm.right (PureTerm.call normalize.code
      (PureTerm.pair (PureTerm.call (neg sameSign).code (PureTerm.ref (.successor .zero)))
        (PureTerm.ref .zero))))).toFunction
  model x := match ((naturalProduct width).model (.pair x.parts.1.parts.2 x.parts.2.parts.2)).branch with
    | .inl e => .left e
    | .inr n => .right (normalize.model (.pair ((neg sameSign).model x) n))
  correct x := by
    simp only [PureTerm.toFunction_meaning, PureTerm.cases_value, PureTerm.call_value,
      PureTerm.pair_value, PureTerm.first_value, PureTerm.second_value, PureTerm.ref_value,
      Environment.cons, (naturalProduct width).correct]
    cases ((naturalProduct width).model (.pair x.parts.1.parts.2 x.parts.2.parts.2)).branch <;>
      simp [PureTerm.left_value, PureTerm.right_value, PureTerm.call_value, PureTerm.pair_value,
        PureTerm.ref_value, Environment.cons, normalize.correct, (neg sameSign).correct]

def checkedMultiply (width negativeLimit positiveLimit : Nat) : V (.product Signed Signed) (Result Signed) :=
  bindResult (guard (both (fst.andThen (within negativeLimit positiveLimit))
    (snd.andThen (within negativeLimit positiveLimit))) 1)
    (bindResult (rawMultiply width) (checkBounds negativeLimit positiveLimit))

def i64Negate := checkedNegate (2 ^ 63) (2 ^ 63 - 1)
def i64Subtract := checkedSubtract (2 ^ 63) (2 ^ 63 - 1)
def i64Multiply := checkedMultiply 64 (2 ^ 63) (2 ^ 63 - 1)

/-- BigInt[B] is signed magnitude ±(2^B-1), not a two's-complement B-bit range.
    Source only admits multiplication by a signed i64 literal. -/
def bigintNegate (bits : Nat) : V Signed (Result Signed) :=
  if 1 ≤ bits ∧ bits ≤ 8192 then checkedNegate (2 ^ bits - 1) (2 ^ bits - 1) else failure 5
def bigintSubtract (bits : Nat) : V (.product Signed Signed) (Result Signed) :=
  if 1 ≤ bits ∧ bits ≤ 8192 then checkedSubtract (2 ^ bits - 1) (2 ^ bits - 1) else failure 5
def bigintMultiply (bits : Nat) (factor : Int) : V Signed (Result Signed) :=
  if 1 ≤ bits ∧ bits ≤ 8192 ∧ -(2 ^ 63 : Int) ≤ factor ∧ factor ≤ 2 ^ 63 - 1 then
    bindResult (guard (within (2 ^ bits - 1) (2 ^ bits - 1)) 1)
      (bindResult ((pair (identity Signed) (constant (Scalar.integer factor))).andThen
        (rawMultiply (max bits 64))) (checkBounds (2 ^ bits - 1) (2 ^ bits - 1)))
  else failure 5

/-- Full nominal identities are byte vectors. No truncation or hash is used. -/
def byteIdentity (name : String) : Checked Bytes := sequence
  (name.toUTF8.toList.map (fun b => BinaryNatural.encode b.toNat))
def nominalType := Ty.product Bytes Signed

def bytesEqual : V (.product Bytes Bytes) .boolean :=
  ⟨(sequenceEquality BinaryNatural.equality).compare,
    fun x => boolean (decide (x.parts.1 = x.parts.2)), by
      intro x
      simpa only [Scalar.pairEta] using
        (sequenceEquality BinaryNatural.equality).correct x.parts.1 x.parts.2⟩

/-- Signed order includes the asymmetric i64 minimum and never compares a
    magnitude through unary Nat. -/
def signedLE : V (.product Signed Signed) .boolean :=
  choose (fst.andThen fst)
    (choose (snd.andThen fst) (le (snd.andThen snd) (fst.andThen snd))
      (constant (boolean true)))
    (choose (snd.andThen fst) (constant (boolean false))
      (le (fst.andThen snd) (snd.andThen snd)))

def range (minimum maximum : Int) : V Signed .boolean :=
  both canonical (both
    ((pair (constant (Scalar.integer minimum)) (identity Signed)).andThen signedLE)
    ((pair (identity Signed) (constant (Scalar.integer maximum))).andThen signedLE))

def checkRange (minimum maximum : Int) : V Signed (Result Signed) :=
  if minimum ≤ maximum then guard (range minimum maximum) 2 else failure 5

/-- Full nominal source identity, source range and evaluated target range.
    Widening's universal inclusion proof remains a source elaboration premise. -/
def convert (source target : String) (sourceMin sourceMax targetMin targetMax : Int) :
    V nominalType (Result nominalType) :=
  bindResult (guard ((pair fst (constant (byteIdentity source))).andThen bytesEqual) 5)
    (bindResult (guard (snd.andThen (range sourceMin sourceMax)) 1)
      (bindResult (snd.andThen (checkRange targetMin targetMax))
        (succeed (pair (constant (byteIdentity target)) (identity Signed)))))

/-- Rescale/division keep the actual remainder; no caller-supplied exactness
    bit can replace this computation. -/
def rawDivRem : V (.product Signed Signed) (.product Signed Magnitude) :=
  (pair
    ((pair (fst.andThen snd) (snd.andThen snd)).andThen DomainStorageAccess.divide)
    (neg sameSign)).andThen
      (pair ((pair snd (fst.andThen fst)).andThen normalize) (fst.andThen snd))

def exactQuotient : V (.product Signed Signed) (Result Signed) :=
  bindResult (guard (neg (eq (snd.andThen snd) (nat 0))) 3)
    (rawDivRem.andThen (bindResult (guard (eq snd (nat 0)) 4) (succeed fst)))

def scaleRaw (factor : Nat) : V Signed (Result Signed) :=
  if factor = 1 then succeed (identity Signed)
  else (pair (identity Signed) (constant (Scalar.signed false factor))).andThen (rawMultiply 128)

def decimalRescale (sourceScale targetScale : Nat) (minimum maximum : Int) :
    V Signed (Result Signed) :=
  if sourceScale ≤ 18 ∧ targetScale ≤ 18 then
    bindResult (guard (within (2 ^ 63) (2 ^ 63 - 1)) 1)
      (bindResult
        (if sourceScale ≤ targetScale then scaleRaw (10 ^ (targetScale - sourceScale))
          else (pair (identity Signed)
            (constant (Scalar.signed false (10 ^ (sourceScale - targetScale))))).andThen exactQuotient)
        (checkRange minimum maximum))
  else failure 5

def roundMagnitude (divisor : Nat) : V Magnitude Magnitude :=
  (pair (add (identity Magnitude) (nat (divisor / 2))) (nat divisor)).andThen
    (DomainStorageAccess.divide.andThen fst)

def decimalRound (sourceScale targetScale : Nat) (minimum maximum : Int) :
    V Signed (Result Signed) :=
  if targetScale < sourceScale ∧ sourceScale ≤ 18 then
    bindResult (guard (within (2 ^ 63) (2 ^ 63 - 1)) 1)
      (((pair fst (snd.andThen (roundMagnitude (10 ^ (sourceScale - targetScale))))).andThen
        normalize).andThen (checkRange minimum maximum))
  else failure 5

/-- Native i128 intermediate checking precedes exactness and result bounds.
    Division rejects zero before scaling, as the source verifier requires. -/
def decimalProduct (sourceA sourceB targetScale : Nat) (minimum maximum : Int) :
    V (.product Signed Signed) (Result Signed) :=
  if sourceA ≤ 18 ∧ sourceB ≤ 18 ∧ targetScale ≤ 18 then
    bindResult (guard (both (fst.andThen (within (2 ^ 63) (2 ^ 63 - 1)))
      (snd.andThen (within (2 ^ 63) (2 ^ 63 - 1)))) 1)
      (bindResult (rawMultiply 64)
        (bindResult
          (if sourceA + sourceB ≤ targetScale then scaleRaw (10 ^ (targetScale - sourceA - sourceB))
            else succeed (identity Signed))
          (bindResult (checkBounds (2 ^ 127) (2 ^ 127 - 1))
            (bindResult
              (if sourceA + sourceB ≤ targetScale then succeed (identity Signed)
                else (pair (identity Signed) (constant
                  (Scalar.signed false (10 ^ (sourceA + sourceB - targetScale))))).andThen exactQuotient)
              (checkRange minimum maximum)))))
  else failure 5

def eager (f : V a (Result b)) (g : V a (Result c)) : V a (Result (.product b c)) where
  code := Scalar.eagerPair f.code g.code
  model x := match (f.model x).branch with
    | .inl e => .left e
    | .inr y => match (g.model x).branch with
      | .inl e => .left e
      | .inr z => .right (.pair y z)
  correct x := by
    simp only [Scalar.eagerPair, PureTerm.toFunction_meaning, PureTerm.cases_value,
      PureTerm.call_value, PureTerm.ref_value, Environment.cons, f.correct]
    cases (f.model x).branch <;>
      simp only [PureTerm.left_value, PureTerm.right_value, PureTerm.cases_value,
        PureTerm.call_value, PureTerm.ref_value, Environment.cons, g.correct]
    cases (g.model x).branch <;> rfl

def decimalDivision (sourceA sourceB targetScale : Nat) (minimum maximum : Int) :
    V (.product Signed Signed) (Result Signed) :=
  if sourceA ≤ 18 ∧ sourceB ≤ 18 ∧ targetScale ≤ 18 then
    bindResult (guard (both (fst.andThen (within (2 ^ 63) (2 ^ 63 - 1)))
      (snd.andThen (within (2 ^ 63) (2 ^ 63 - 1)))) 1)
      (bindResult (guard (neg (eq (snd.andThen snd) (nat 0))) 3)
        (bindResult
          (if sourceA ≤ sourceB + targetScale then
            eager (bindResult (fst.andThen (scaleRaw (10 ^ (sourceB + targetScale - sourceA))))
              (checkBounds (2 ^ 127) (2 ^ 127 - 1))) (succeed snd)
          else eager (succeed fst)
            (snd.andThen (scaleRaw (10 ^ (sourceA - sourceB - targetScale)))))
          (bindResult exactQuotient (checkRange minimum maximum))))
  else failure 5

/-- Intermediate overflow cannot be cancelled by a later subtraction. -/
def multiplyThenSubtract : V (.product (.product Signed Signed) Signed) (Result Signed) :=
  bindResult (eager (fst.andThen i64Multiply) (succeed snd)) i64Subtract

/-- Nonvacuity is an inhabited precondition, not an implication with an
    impossible antecedent. Mandatory Result values are either preserved or
    consumed by exhaustive handling; source path-use checking is not inferred. -/
structure Contract (a b : Ty) where
  input : V a .boolean
  precondition : V a .boolean
  body : V a (Result b)
  postcondition : V (.product a b) .boolean
  witness : Checked a
  admissible : input.model witness = boolean true
  inhabited : precondition.model witness = boolean true
  post : ∀ x y, input.model x = boolean true → precondition.model x = boolean true →
    body.model x = .right y → postcondition.model (.pair x y) = boolean true

def reduce : V Signed (Result Signed) :=
  bindResult (guard (range 0 10) 1)
    (bindResult (guard (range 0 5) 6) (succeed (identity Signed)))

theorem guard_model_success (test : V a .boolean) (error : Nat) (x : Checked a)
    (h : test.model x = boolean true) : (guard test error).model x = .right x := by
  simp only [guard, choose, h, DomainAuthority.truth_boolean, ↓reduceIte, succeed, identity, id_eq]

theorem reduce_preserves (x : Checked Signed)
    (domain : (range 0 10).model x = boolean true)
    (pre : (range 0 5).model x = boolean true) :
    reduce.model x = .right x := by
  simp only [reduce, bindResult, guard_model_success _ _ _ domain,
    guard_model_success _ _ _ pre, Checked.branch_right, succeed, identity, id_eq]

def signedEqual : V (.product Signed Signed) .boolean :=
  both sameSign (eq (fst.andThen snd) (snd.andThen snd))

theorem signedEqual_self (x : Checked Signed) :
    signedEqual.model (.pair x x) = boolean true := by
  simp only [signedEqual, both, sameSign, choose, eq, andThen, pair, fst, snd,
    neg, invert, Checked.parts_pair, DomainAuthority.truth_boolean]
  cases h : DomainAuthority.truth x.parts.1 <;>
    simp [h, DomainAuthority.truth_boolean] <;> rfl

def reduceContract : Contract Signed Signed where
  input := range 0 10
  precondition := range 0 5
  body := reduce
  postcondition := signedEqual
  witness := Scalar.integer 0
  admissible := rfl
  inhabited := rfl
  post x y domain pre returned := by
    have same : x = y := by
      rw [reduce_preserves x domain pre] at returned
      have raw := congrArg Subtype.val returned
      have values : x.val = y.val := by injection raw
      exact Subtype.ext values
    subst y
    exact signedEqual_self x

def preserveResult (a b : Ty) : V (.sum a b) (.sum a b) := identity _
def handleResult (yes : V a c) (no : V b c) : V (.sum a b) c where
  code := (PureTerm.cases (PureTerm.ref .zero)
    (PureTerm.call yes.code (PureTerm.ref .zero))
    (PureTerm.call no.code (PureTerm.ref .zero))).toFunction
  model x := match x.branch with | .inl y => yes.model y | .inr n => no.model n
  correct x := by
    simp only [PureTerm.toFunction_meaning, PureTerm.cases_value, PureTerm.ref_value,
      PureTerm.call_value, Environment.cons]
    cases x.branch <;> simp only [yes.correct, no.correct]

def outcome := Ty.sum Signed .boolean
def inspectOutcome : V outcome Signed := handleResult (identity Signed) (constant (Scalar.integer 0))
def inspectOptionalOutcome : V (.option outcome) Signed :=
  handleResult (constant (Scalar.integer 0)) inspectOutcome

/-- Invariants are evaluated after field validation and before any projection.
    The record constructor checks the actual addition, including overflow. -/
def balanced : V (.product Signed Signed) (Result (.product Signed Signed)) :=
  bindResult (guard (both (fst.andThen (range 0 10)) (snd.andThen (range 0 10))) 1)
    (guard (eq (rawAdd.andThen snd) (nat 10)) 8)
def reverseBalanced : V (.product Signed Signed) (Result (.product Signed Signed)) :=
  bindResult balanced ((pair snd fst).andThen balanced)

/-- UTF8 and opaque bytes share the full-byte representation, not validity.
    ProtocolData owns the single reusable UTF8 DFA implementation. -/
def textValid (maximum : Nat) :=
  ProtocolData.calculationClient "scalar.utf8" (ProtocolData.text maximum)
def bytesValid (maximum : Nat) :=
  ProtocolData.calculationClient "scalar.bytes" (ProtocolData.boundedBytes maximum)

def definition (name : String) (implementation : V a b) : Module.Definition (PureFunction a b) :=
  ⟨⟨name, 1⟩, implementation.code⟩
def specification (name : String) (implementation : V a b) : Module.Specification (PureFunction a b) :=
  ⟨⟨name ++ ".computed", 1⟩, fun code => ∀ x, code.meaning x = implementation.model x⟩
theorem certificate (name : String) (implementation : V a b) :
    Module.Certificate True (specification name implementation) (definition name implementation) :=
  ⟨fun _ => implementation.correct⟩
def imported (name : String) (implementation : V a b) :=
  Module.importDefinition (definition name implementation) (specification name implementation)
    (certificate name implementation) True.intro

theorem operation_executes (name : String) (implementation : V a b) (input : Checked a)
    (world : World [] .unit) :
    evaluate ((imported name implementation).val.steps input + extraSteps)
      ((imported name implementation).val.cells input + extraCells)
      (imported name implementation).val.code (Environment.empty.cons input) world =
      .success (implementation.model input) world extraSteps extraCells := by
  rw [← (imported name implementation).property.2 input]
  exact ((imported name implementation).val.correct input world).execute

theorem normalize_spec (sign : Bool) (n : Nat) :
    normalize.code.meaning (.pair (boolean sign) (BinaryNatural.encode n)) = Scalar.signed sign n := by
  rw [normalize.correct]
  simp only [normalize, choose, eq, pair, andThen, snd, nat, constant, identity,
    Checked.parts_pair, BinaryNatural.value_encode, DomainAuthority.truth_boolean, id_eq]
  cases sign <;> by_cases hz : n = 0 <;> simp [Scalar.signed, hz]
  have nonzero : (n != 0) = true := by
    change (!(n == 0)) = true
    rw [beq_eq_false_iff_ne.mpr hz]
    rfl
  rw [nonzero]
  rfl

theorem rawAdd_spec (a b : Bool) (m n : Nat) :
    rawAdd.code.meaning (.pair (.pair (boolean a) (BinaryNatural.encode m))
      (.pair (boolean b) (BinaryNatural.encode n))) =
      if a = b then Scalar.signed a (m + n)
      else if m ≤ n then Scalar.signed b (n - m) else Scalar.signed a (m - n) := by
  have norm (sign : Bool) (value : Nat) :
      normalize.model (.pair (boolean sign) (BinaryNatural.encode value)) = Scalar.signed sign value := by
    rw [← normalize.correct]
    exact normalize_spec sign value
  have normTrue (value : Nat) :
      normalize.model (.pair (.left .unit) (BinaryNatural.encode value)) = Scalar.signed true value :=
    norm true value
  have normFalse (value : Nat) :
      normalize.model (.pair (.right .unit) (BinaryNatural.encode value)) = Scalar.signed false value :=
    norm false value
  rw [rawAdd.correct]
  simp only [rawAdd, sameSign, choose, le, Verified.add, sub, pair, andThen,
    fst, snd, neg, invert, Checked.parts_pair, BinaryNatural.value_encode,
    DomainAuthority.truth_boolean]
  cases a <;> cases b <;> by_cases ordered : m ≤ n <;>
    simp [ordered, DomainAuthority.truth, Checked.branch_left, Checked.branch_right,
      normTrue, normFalse]

theorem signed_value (sign : Bool) (n : Nat) :
    Scalar.integerValue (Scalar.signed sign n) = if sign then -(n : Int) else (n : Int) := by
  simp only [Scalar.integerValue, Scalar.negative, Scalar.magnitudeValue, Scalar.signed,
    Checked.parts_pair, Binary.decodeBit_boolean, BinaryNatural.value_encode]
  cases sign <;> by_cases hz : n = 0 <;> simp [hz]

/-- Mathematical addition, not merely equality with a second CEK interpreter. -/
theorem rawAdd_integer (a b : Bool) (m n : Nat) :
    Scalar.integerValue (rawAdd.code.meaning
      (.pair (.pair (boolean a) (BinaryNatural.encode m))
        (.pair (boolean b) (BinaryNatural.encode n)))) =
      (if a then -(m : Int) else (m : Int)) + (if b then -(n : Int) else (n : Int)) := by
  rw [rawAdd_spec]
  cases a <;> cases b <;> by_cases ordered : m ≤ n <;>
    simp [ordered, signed_value] <;> omega

theorem roundMagnitude_spec (d n : Nat) :
    (roundMagnitude d).code.meaning (BinaryNatural.encode n) =
      BinaryNatural.encode ((n + d / 2) / d) := by
  rw [(roundMagnitude d).correct]
  simp only [roundMagnitude, andThen, pair, Verified.add, identity, nat, constant, fst,
    Checked.parts_pair, id_eq, BinaryNatural.value_encode]
  rw [← DomainStorageAccess.divide.correct, DomainStorageAccess.divide_spec,
    Checked.parts_pair, BinaryNatural.value_encode, BinaryNatural.value_encode]

theorem eager_left_precedence (f : V a (Result b)) (g : V a (Result c))
    (x : Checked a) (error : Checked .nat) (fails : f.model x = .left error) :
    (eager f g).code.meaning x = .left error := by
  rw [(eager f g).correct]
  simp only [eager, fails, Checked.branch_left]

theorem preserved_result_exact (x : Checked (.sum a b)) :
    (preserveResult a b).code.meaning x = x := rfl

/- The universal laws above cover local P0 arithmetic, branch ordering, complete
   values and exact logical budgets. Faithful source reification, nominal type
   elaboration, all-path Result use, Z3 obligations, Rust i64/i128/limb adapters,
   and the original ScalarLowering correspondence remain separate obligations.
   No SQLite, etcd, transport, or cryptographic premise is hidden here. -/

end Ral.DomainScalar
