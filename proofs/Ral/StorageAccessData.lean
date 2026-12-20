import Ral.DomainStorage
import Storage

namespace Ral.DomainStorageAccess

open DomainStorage

/-- Fixed, full byte sequences; no truncated hashes stand in for identities. -/
def Texts : Nat → Ty
  | 0 => .unit
  | n + 1 => .product Bytes (Texts n)
def texts (n : Nat) (values : Nat → List Nat) : Checked (Texts n) :=
  match n with
  | 0 => .unit
  | n + 1 => .pair (Library.sequence ((values 0).map Checked.nat))
      (texts n (fun i => values (i + 1)))
def text : {n : Nat} → Checked (Texts n) → Nat → Checked Bytes
  | 0, _, _ => Library.sequence []
  | _ + 1, x, 0 => x.parts.1
  | _ + 1, x, i + 1 => text x.parts.2 i

/-- subject, tenant, epoch, namespace (injective signed-id encoding), generation,
version, ready, cache-present, cache-generation, fresh-until, stale-until,
flight-present, flight-generation, token, lease-until, rate-present, window, count.
Texts: store, key/object, history generation, bearer digest, capability digest,
cache value. Empty bearer/capability bytes denote absence, as in link_message. -/
abbrev State := Ty.product (Slots 18) (Texts 6)
/-- now, generation, version, expiry, subject, tenant, epoch, namespace,
ttl, stale, token, has-token, seconds, limit.
Texts: store, key/object, history, bearer, capability, value, expected, MAC bytes.
A request is already parsed/canonicalized by the source boundary adapter. -/
abbrev Request := Ty.product (Slots 14) (Texts 8)
/-- MAC-verifier observation is tied to the complete request by the explicit
VerifierPremise below. It is not current authority or an admission allow flag. -/
abbrev CoreInput := Ty.product State (.product Request .boolean)
abbrev Input := Ty.product DomainAuthority.Facts CoreInput
/-- result code, scalar receipt, complete proposed state; proposals are not commits. -/
abbrev CoreResult := Ty.product .nat (.product Library.BinaryNatural.type State)
abbrev Result := Ty.sum .unit CoreResult

inductive Operation where
  | linkIssue | linkOpen | cacheGet | cacheFetch | cachePut | cacheCas
  | cacheDelete | cacheInvalidate | flightClaim | flightRelease | rate
  deriving DecidableEq, Repr

namespace Code
def ok := 0
def fresh := 1
def stale := 2
def miss := 3
def leader := 4
def follower := 5
def released := 6
def notReleased := 7
def invalid := 100
def generation := 101
def flight := 102
def cas := 103
def exhausted := 104
def limited := 105
def link := 106
def signature := 107
def identity := 108
end Code

def number (s : Checked State) (i : Nat) := slot s.parts.1 i
/-- Only this interpretation connects a verifier observation to cryptography.
The message includes the full structured store/key/history/bearer/capability,
subject, tenant, epoch, version, generation, expiry and literal read action.
Faithful parsing/serialization and verification of the actual MAC are external. -/
structure VerifierPremise (x : Checked CoreInput) where
  authentic : Checked Request → Prop
  verifiesExactRequest : DomainAuthority.truth x.parts.2.parts.2 = true →
    authentic x.parts.2.parts.1

/-- Adapter obligations, not assertions proved by the pure library: current
complete authority/ancestry/source rows; fresh issuer and epoch observations;
injective namespace encoding; canonical UTF-8/bytes and i64 scalar ranges;
consistent clock snapshot; atomic locked CAS/commit of this exact proposal.
No filesystem, DB, cryptographic or Rust refinement theorem is claimed. -/
def maximum : Nat := 9223372036854775807

/- Binary long division is shared with decimal arithmetic. One fold step per
binary digit, never a unary loop over the timestamp or quotient. -/
open DomainStorage.Verified
open Library hiding add length append drop
private abbrev QR := Ty.product BinaryNatural.type BinaryNatural.type
private abbrev DivStep := Ty.product .boolean (.product QR BinaryNatural.type)
private def digit : Verified DivStep BinaryNatural.type :=
  choose fst (nat 1) (nat 0)
private def twiceQ : Verified DivStep BinaryNatural.type :=
  add (snd.andThen (fst.andThen fst)) (snd.andThen (fst.andThen fst))
private def twiceR : Verified DivStep BinaryNatural.type :=
  add (add (snd.andThen (fst.andThen snd)) (snd.andThen (fst.andThen snd))) digit
private def divisor : Verified DivStep BinaryNatural.type := snd.andThen snd
private def divStep : Verified DivStep QR :=
  choose (le divisor twiceR)
    (pair (add twiceQ (nat 1)) (sub twiceR divisor))
    (pair twiceQ twiceR)

private def qr (q r : Nat) : Checked QR :=
  .pair (BinaryNatural.encode q) (BinaryNatural.encode r)
private def bit (b : Bool) : Nat := if b then 1 else 0

private theorem digit_model (b : Bool) (rest : Checked (.product QR BinaryNatural.type)) :
    digit.model (.pair (Library.boolean b) rest) = BinaryNatural.encode (bit b) := by
  cases b <;> rfl

private theorem division_step (n d : Nat) (b : Bool) (positive : 0 < d) :
    divStep.model (.pair (Library.boolean b)
      (.pair (qr (n / d) (n % d)) (BinaryNatural.encode d))) =
      qr ((2 * n + bit b) / d) ((2 * n + bit b) % d) := by
  have rem := Nat.mod_lt n positive
  have decomp := Nat.mod_add_div n d
  have digitBound : bit b ≤ 1 := by cases b <;> decide
  simp only [divStep, choose, le, add, sub, twiceQ, twiceR, divisor, digit_model,
    Verified.pair, Verified.andThen, fst, snd, nat, constant, qr,
    Checked.parts_pair, BinaryNatural.value_encode, DomainAuthority.truth_boolean,
    decide_eq_true_eq]
  change (if d ≤ n % d + n % d + bit b then
    qr (n / d + n / d + 1) (n % d + n % d + bit b - d)
    else qr (n / d + n / d) (n % d + n % d + bit b)) = _
  by_cases h : d ≤ n % d + n % d + bit b
  · rw [ite_eq_left h]
    have quotient : (2 * n + bit b) / d = n / d + n / d + 1 := by
      apply Nat.div_eq_of_lt_le <;>
        simp only [Nat.add_mul, Nat.one_mul, Nat.mul_comm d (n / d)] at * <;> omega
    rw [quotient]
    apply congrArg (qr (n / d + n / d + 1))
    rw [Nat.mod_eq_sub_div_mul (x := 2 * n + bit b) (k := d), quotient]
    simp only [Nat.add_mul, Nat.one_mul, Nat.mul_comm d (n / d)] at *
    omega
  · rw [ite_eq_right h]
    have quotient : (2 * n + bit b) / d = n / d + n / d := by
      apply Nat.div_eq_of_lt_le <;>
        simp only [Nat.add_mul, Nat.one_mul, Nat.mul_comm d (n / d)] at * <;> omega
    rw [quotient]
    apply congrArg (qr (n / d + n / d))
    rw [Nat.mod_eq_sub_div_mul (x := 2 * n + bit b) (k := d), quotient]
    simp only [Nat.add_mul, Nat.one_mul, Nat.mul_comm d (n / d)] at *
    omega

private def divDigits : BinaryNatural.Positive → List (Checked .boolean)
  | .one => []
  | .bit b tail => Library.boolean b :: divDigits tail
private theorem divDigits_encode (p : BinaryNatural.Positive) :
    Library.sequence (divDigits p) = BinaryNatural.encodePositive p := by
  induction p with
  | one => rfl
  | bit b tail ih =>
    change BinaryNatural.positiveBit b (Library.sequence (divDigits tail)) = _
    rw [ih]; rfl

private def divBody :
    PureTerm [.sum .unit (.product .boolean QR), .product BinaryNatural.positiveType BinaryNatural.type] QR :=
  PureTerm.cases (PureTerm.ref .zero)
    (PureTerm.call divStep.code (PureTerm.pair (PureTerm.literal (Library.boolean true))
      (PureTerm.pair (PureTerm.literal (qr 0 0))
        (PureTerm.second (PureTerm.ref (.successor (.successor .zero)))))))
    (PureTerm.call divStep.code (PureTerm.pair (PureTerm.first (PureTerm.ref .zero))
      (PureTerm.pair (PureTerm.second (PureTerm.ref .zero))
        (PureTerm.second (PureTerm.ref (.successor (.successor .zero)))))))

private theorem div_loop (p original : BinaryNatural.Positive) (d : Nat) (positive : 0 < d) :
    (PureTerm.sequenceFoldRun divBody
      (Environment.empty.cons (.pair (BinaryNatural.encodePositive original) (BinaryNatural.encode d)))
      (divDigits p)).value =
    qr (BinaryNatural.positiveValue p / d) (BinaryNatural.positiveValue p % d) := by
  induction p with
  | one =>
    simp only [divDigits, PureTerm.sequenceFoldRun, divBody, PureTerm.cases_value,
      PureTerm.call_value, PureTerm.pair_value, PureTerm.literal_value,
      PureTerm.second_value, PureTerm.ref_value, Environment.cons,
      Checked.branch_left, Checked.parts_pair, divStep.correct]
    simpa only [Nat.zero_div, Nat.zero_mod, bit, ↓reduceIte,
      Nat.mul_zero, Nat.zero_add, BinaryNatural.positiveValue] using division_step 0 d true positive
  | bit b tail ih =>
    simp only [divBody] at ih
    simp only [divDigits, PureTerm.sequenceFoldRun, divBody, PureTerm.cases_value,
      PureTerm.call_value, PureTerm.pair_value, PureTerm.first_value,
      PureTerm.second_value, PureTerm.ref_value, Environment.cons,
      Checked.branch_right, Checked.parts_pair, divStep.correct]
    rw [ih, division_step _ d b positive]
    rfl

private def positiveDivide : PureFunction
    (.product BinaryNatural.positiveType BinaryNatural.type) QR :=
  (PureTerm.sequenceFold (PureTerm.first (PureTerm.ref .zero)) divBody).toFunction

private theorem positiveDivide_spec (p : BinaryNatural.Positive) (d : Nat) (h : 0 < d) :
    positiveDivide.meaning (.pair (BinaryNatural.encodePositive p) (BinaryNatural.encode d)) =
      qr (BinaryNatural.positiveValue p / d) (BinaryNatural.positiveValue p % d) := by
  change (PureTerm.sequenceFoldRun divBody _ (Library.sequenceValues (BinaryNatural.encodePositive p))).value = _
  rw [← divDigits_encode p, Library.sequenceValues_sequence, divDigits_encode p]
  exact div_loop p p d h

private def divideCode : PureFunction (.product BinaryNatural.type BinaryNatural.type) QR :=
  (PureTerm.cases (PureTerm.second (PureTerm.ref .zero))
    (PureTerm.pair (PureTerm.literal (BinaryNatural.encode 0))
      (PureTerm.first (PureTerm.ref (.successor .zero))))
    (PureTerm.cases (PureTerm.first (PureTerm.ref (.successor .zero)))
      (PureTerm.literal (qr 0 0))
      (PureTerm.call positiveDivide (PureTerm.pair (PureTerm.ref .zero)
        (PureTerm.second (PureTerm.ref (.successor (.successor .zero)))))))).toFunction

theorem divideCode_spec (a b : Checked BinaryNatural.type) :
    divideCode.meaning (.pair a b) = qr (BinaryNatural.value a / BinaryNatural.value b)
      (BinaryNatural.value a % BinaryNatural.value b) := by
  rcases BinaryNatural.natural_cases b with hb | ⟨bp, hb⟩
  · subst b
    change Checked.pair (BinaryNatural.encode 0) a = _
    simp [qr, BinaryNatural.value_zero, BinaryNatural.encode_value]
  · subst b
    rcases BinaryNatural.natural_cases a with ha | ⟨ap, ha⟩
    · subst a
      change qr 0 0 = _
      simp [BinaryNatural.value_zero]
    · subst a
      rw [← BinaryNatural.encodePositive_decodePositive ap,
        ← BinaryNatural.encodePositive_decodePositive bp]
      change positiveDivide.meaning (.pair (BinaryNatural.encodePositive _)
        (BinaryNatural.positive (BinaryNatural.encodePositive _))) = _
      have bpEncode : BinaryNatural.encode (BinaryNatural.positiveValue (BinaryNatural.decodePositive bp)) =
          BinaryNatural.positive (BinaryNatural.encodePositive (BinaryNatural.decodePositive bp)) := by
        simpa only [BinaryNatural.value_positive, BinaryNatural.decodePositive_encodePositive] using
          BinaryNatural.encode_value
            (BinaryNatural.positive (BinaryNatural.encodePositive (BinaryNatural.decodePositive bp)))
      have computed := positiveDivide_spec (BinaryNatural.decodePositive ap)
        (BinaryNatural.positiveValue (BinaryNatural.decodePositive bp))
        (BinaryNatural.positiveValue_pos (BinaryNatural.decodePositive bp))
      rw [bpEncode] at computed
      simpa only [BinaryNatural.value_positive, BinaryNatural.decodePositive_encodePositive] using computed

/-- Quotient/remainder, including the total convention n/0=0 and n%0=n. -/
def divide : Verified (.product BinaryNatural.type BinaryNatural.type) QR where
  code := divideCode
  model x := qr (BinaryNatural.value x.parts.1 / BinaryNatural.value x.parts.2)
    (BinaryNatural.value x.parts.1 % BinaryNatural.value x.parts.2)
  correct x := by
    have eta : Checked.pair x.parts.1 x.parts.2 = x := by
      obtain ⟨v, h⟩ := x; cases h; rfl
    simpa only [eta] using divideCode_spec x.parts.1 x.parts.2

theorem divide_spec (a b : Checked BinaryNatural.type) :
    divide.code.meaning (.pair a b) =
      .pair (BinaryNatural.encode (BinaryNatural.value a / BinaryNatural.value b))
        (BinaryNatural.encode (BinaryNatural.value a % BinaryNatural.value b)) :=
  divideCode_spec a b

end Ral.DomainStorageAccess
