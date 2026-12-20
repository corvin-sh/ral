import Ral.DomainRelationalCollectionExamples

set_option backward.isDefEq.respectTransparency.types false

namespace Ral.DomainRelationalJsonSize

open PureTerm Library SnapshotData DomainCollectionData DomainRelationalData
open DomainRelationalCollectionExamples

/-- This represents precisely an ASCII x-padding string, not arbitrary Text. -/
abbrev ScalarItem := Ty.product (FixedWord.type 63)
  (.product Binary.word (FixedWord.type 24))

/-- Above the production byte limit; arithmetic failure is never zero or wrap. -/
def rejection : Checked Scalar := FixedWord.ofNat 64 (2^64 - 1)

def sizeAdd : PureFunction (.product Scalar Scalar) Scalar :=
  (cases (call (FixedWord.checkedAdd 64) (ref .zero))
    (literal rejection) (ref .zero)).toFunction

def sizePlus (a b : PureFunction input Scalar) : PureFunction input Scalar :=
  (fork a b).compose sizeAdd

def sizeConstant (n : Nat) : PureFunction input Scalar := constant (FixedWord.ofNat 64 n)

private theorem identity_spec (x : Checked a) : (PureFunction.identity a).meaning x = x := rfl

private theorem fixed_injective (width : Nat) (a b : Checked (FixedWord.type width))
    (h : FixedWord.value width a = FixedWord.value width b) : a = b := by
  apply fixedOrder_antisymm width a b <;> simp [fixedOrder, h]

theorem sizeAdd_exact (a b : Checked Scalar)
    (fits : scalarValue a + scalarValue b < 2^64) :
    sizeAdd.meaning (.pair a b) = FixedWord.ofNat 64 (scalarValue a + scalarValue b) := by
  obtain ⟨result, success, value⟩ := (FixedWord.checkedAdd_success_iff 64 a b).mpr fits
  have same : result = FixedWord.ofNat 64 (scalarValue a + scalarValue b) := by
    apply fixed_injective
    rw [FixedWord.ofNat_exact 64 _ fits]
    exact value
  simp only [sizeAdd, toFunction_meaning, cases_value, call_value, ref_value,
    Environment.cons, success, Checked.branch_right]
  exact same

theorem sizeAdd_literals (a b : Nat) (fits : a + b < 2^64) :
    sizeAdd.meaning (.pair (FixedWord.ofNat 64 a) (FixedWord.ofNat 64 b)) =
      FixedWord.ofNat 64 (a + b) := by
  have ha : a < 2^64 := by omega
  have hb : b < 2^64 := by omega
  have va := FixedWord.ofNat_exact 64 a ha
  have vb := FixedWord.ofNat_exact 64 b hb
  simpa only [scalarValue, va, vb] using sizeAdd_exact
    (FixedWord.ofNat 64 a) (FixedWord.ofNat 64 b) (by simpa only [scalarValue, va, vb] using fits)

/-- Compose laws while both programs and their intermediate value are opaque.
    This avoids normalizing a concrete CEK run to infer a field operation. -/
theorem compose_at (f : PureFunction a b) (g : PureFunction b c)
    (x : Checked a) (middle : Checked b) (result : Checked c)
    (hf : f.meaning x = middle) (hg : g.meaning middle = result) :
    (f.compose g).meaning x = result := by
  rw [PureFunction.compose_meaning, hf, hg]

/-- Transport code and input separately, before specializing either to a large
    concrete program. In particular a local row alias is never normalized by
    unfolding the program that consumes it. -/
theorem meaning_transport (f g : PureFunction a b) (x y : Checked a) (result : Checked b)
    (code : f = g) (input : x = y) (law : g.meaning y = result) :
    f.meaning x = result := by
  rw [code, input]
  exact law

/-- Arithmetic composition is proved once over abstract callbacks. -/
theorem sizePlus_spec (f g : PureFunction input Scalar) (x : Checked input)
    (m n : Nat) (hf : f.meaning x = FixedWord.ofNat 64 m)
    (hg : g.meaning x = FixedWord.ofNat 64 n) (fits : m + n < 2^64) :
    (sizePlus f g).meaning x = FixedWord.ofNat 64 (m + n) := by
  rw [sizePlus, PureFunction.compose_meaning, fork_spec, hf, hg, sizeAdd_literals m n fits]

/-- Zero extension only: the 24-bit padding is never decoded to a Nat loop. -/
def widen (width : Nat) : (extra : Nat) → PureFunction (FixedWord.type width) (FixedWord.type (width + extra))
  | 0 => PureFunction.identity _
  | extra + 1 => fork (constant (boolean false)) (widen width extra)

theorem widen_value (width extra : Nat) (x : Checked (FixedWord.type width)) :
    FixedWord.value (width + extra) ((widen width extra).meaning x) = FixedWord.value width x := by
  induction extra with
  | zero => rfl
  | succ extra ih =>
    change 0 * 2 ^ (FixedWord.decode (width + extra)
      ((widen width extra).meaning x)).length +
        FixedWord.value (width + extra) ((widen width extra).meaning x) =
          FixedWord.value width x
    simpa only [Nat.zero_mul, Nat.zero_add] using ih

theorem widen_literal (width extra : Nat) (x : Checked (FixedWord.type width)) :
    (widen width extra).meaning x = FixedWord.ofNat (width + extra) (FixedWord.value width x) := by
  apply fixed_injective
  rw [widen_value, FixedWord.ofNat_exact]
  have h := FixedWord.value_bound (width + extra) ((widen width extra).meaning x)
  rwa [widen_value] at h

/-- A finite early-exit decimal threshold program. Each ordinary small integer
    takes one comparison, not nineteen additions. Reversed thresholds compare
    the unchanged two's-complement bits; MIN_I64 is never negated. -/
def thresholdSize (width : Nat) (reverse : Bool) : List (Nat × Nat) → Nat →
    PureFunction (FixedWord.type width) Scalar
  | [], fallback => sizeConstant fallback
  | (threshold, result) :: rest, fallback =>
    let test := if reverse then
      (fork (constant (FixedWord.ofNat width threshold)) (PureFunction.identity _)).compose
        (FixedWord.lessEqual width)
      else (fork (PureFunction.identity _) (constant (FixedWord.ofNat width threshold))).compose
        (FixedWord.lessEqual width)
    choose test (sizeConstant result) (thresholdSize width reverse rest fallback)

def thresholdModel (reverse : Bool) : List (Nat × Nat) → Nat → Nat → Nat
  | [], fallback, _ => fallback
  | (threshold, result) :: rest, fallback, value =>
    if (if reverse then threshold ≤ value else value ≤ threshold) then result
    else thresholdModel reverse rest fallback value

theorem thresholdSize_spec (width : Nat) (reverse : Bool) (entries : List (Nat × Nat))
    (fallback : Nat) (fits : ∀ e ∈ entries, e.1 < 2^width)
    (x : Checked (FixedWord.type width)) :
    (thresholdSize width reverse entries fallback).meaning x = FixedWord.ofNat 64
      (thresholdModel reverse entries fallback (FixedWord.value width x)) := by
  induction entries with
  | nil => rfl
  | cons e es ih =>
    rcases e with ⟨threshold, result⟩
    have h := fits (threshold, result) (by simp)
    have ht : ∀ e ∈ es, e.1 < 2^width := fun e he => fits e (by simp [he])
    cases reverse <;>
      simp only [thresholdSize, thresholdModel, Bool.false_eq_true,
        ↓reduceIte, choose_spec, PureFunction.compose_meaning, fork_spec, constant_spec, identity_spec,
        FixedWord.lessEqual_spec, FixedWord.ofNat_exact width threshold h,
        DomainAuthority.truth_boolean, decide_eq_true_eq, sizeConstant]
    all_goals change (if _ then _ else _) = _
    all_goals split <;> simp_all [ih ht]

theorem thresholdModel_bound (reverse : Bool) (entries : List (Nat × Nat))
    (fallback maximum value : Nat) (hf : fallback ≤ maximum)
    (he : ∀ e ∈ entries, e.2 ≤ maximum) :
    thresholdModel reverse entries fallback value ≤ maximum := by
  induction entries with
  | nil => exact hf
  | cons e es ih =>
    simp only [thresholdModel]
    by_cases chosen : (if reverse then e.1 ≤ value else value ≤ e.1)
    · rw [if_pos chosen]
      exact he e (by simp)
    · rw [if_neg chosen]
      exact ih (fun e h => he e (by simp [h]))

def decimalThresholds : List (Nat × Nat) :=
  (List.range 18).map fun n => (10^(n+1)-1, n+1)
def negativeThresholds : List (Nat × Nat) :=
  (List.range 18).map fun n => (2^64 - (10^(n+1)-1), n+2)

def decimalDigitCount (value : Nat) : Nat := thresholdModel false decimalThresholds 19 value
def signedDecimalLength (bits : Checked (FixedWord.type 64)) : Nat :=
  if FixedWord.value 64 bits ≤ 2^63-1 then decimalDigitCount (FixedWord.value 64 bits)
  else thresholdModel true negativeThresholds 20 (FixedWord.value 64 bits)

def idDigits : PureFunction (FixedWord.type 63) Scalar := thresholdSize 63 false decimalThresholds 19

def signedDigits : PureFunction (FixedWord.type 64) Scalar :=
  choose ((fork (PureFunction.identity _) (constant (FixedWord.ofNat 64 (2^63-1)))).compose
    (FixedWord.lessEqual 64))
    (thresholdSize 64 false decimalThresholds 19)
    (thresholdSize 64 true negativeThresholds 20)

theorem decimalDigitCount_bound (value : Nat) : decimalDigitCount value ≤ 19 :=
  thresholdModel_bound _ _ _ _ _ (by decide) (by decide)
theorem signedDecimalLength_bound (bits : Checked (FixedWord.type 64)) : signedDecimalLength bits ≤ 20 := by
  unfold signedDecimalLength
  split
  · have := decimalDigitCount_bound (FixedWord.value 64 bits); omega
  · exact thresholdModel_bound _ _ _ _ _ (by decide) (by decide)

theorem idDigits_spec (id : Checked (FixedWord.type 63)) :
    idDigits.meaning id = FixedWord.ofNat 64 (decimalDigitCount (FixedWord.value 63 id)) :=
  thresholdSize_spec 63 false decimalThresholds 19 (by decide +kernel) id

theorem signedDigits_spec (bits : Checked (FixedWord.type 64)) :
    signedDigits.meaning bits = FixedWord.ofNat 64 (signedDecimalLength bits) := by
  simp only [signedDigits, choose_spec, PureFunction.compose_meaning, fork_spec,
    constant_spec, identity_spec, FixedWord.lessEqual_spec,
    FixedWord.ofNat_exact 64 (2^63-1) (by decide), DomainAuthority.truth_boolean,
    decide_eq_true_eq, signedDecimalLength]
  change (if _ then _ else _) = _
  split
  · exact thresholdSize_spec 64 false decimalThresholds 19 (by decide +kernel) bits
  · exact thresholdSize_spec 64 true negativeThresholds 20 (by decide +kernel) bits

/-- Punctuation is measured from the actual compact JSON fragments. -/
def scalarOverhead : Nat :=
  "{\"id\":".utf8ByteSize + ",\"amount\":".utf8ByteSize +
    ",\"padding\":\"".utf8ByteSize + "\"}".utf8ByteSize

theorem scalarOverhead_eq : scalarOverhead = 30 := by decide

def scalarSizeModel (id : Checked (FixedWord.type 63))
    (amount : Checked (FixedWord.type 64)) (padding : Checked (FixedWord.type 24)) : Nat :=
  scalarOverhead + decimalDigitCount (FixedWord.value 63 id) + signedDecimalLength amount +
    FixedWord.value 24 padding

/-- The only partial source field is the list-encoded signed word. Width
    rejection is explicit; the materializer's signed fold also rejects it. -/
def signedWordSize : PureFunction Binary.word Scalar :=
  (cases (call (FixedWord.fromWord 64) (ref .zero))
    (literal rejection) (call signedDigits (ref .zero))).toFunction

private theorem signedWordApplication_spec
    (next : PureFunction (FixedWord.type 64) Scalar)
    (amount : Checked (FixedWord.type 64)) :
    (cases (call (FixedWord.fromWord 64) (ref .zero))
      (literal rejection) (call next (ref .zero))).toFunction.meaning
        (Binary.encode (FixedWord.decode 64 amount)) = next.meaning amount := by
  simp only [toFunction_meaning, cases_value, call_value, ref_value,
    Environment.cons, FixedWord.fromWord_spec, FixedWord.encode_decode, Library.optional,
    Checked.branch_right]

theorem signedWordSize_spec (amount : Checked (FixedWord.type 64)) :
    signedWordSize.meaning (Binary.encode (FixedWord.decode 64 amount)) =
      FixedWord.ofNat 64 (signedDecimalLength amount) := by
  exact (signedWordApplication_spec signedDigits amount).trans (signedDigits_spec amount)

theorem signedWordSize_width_rejected (amount : Checked Binary.word)
    (invalid : (Binary.decode amount).length ≠ 64) :
    signedWordSize.meaning amount = rejection := by
  have rejected := (FixedWord.fromWord_rejects 64 amount).mpr invalid
  simp only [signedWordSize, toFunction_meaning, cases_value, call_value, ref_value,
    Environment.cons, rejected, Checked.branch_left, literal_value]

def scalarSize : PureFunction ScalarItem Scalar :=
  let id := (fst _ _).compose idDigits
  let amount := (snd _ _).compose (fst _ _)
  let padding := (snd _ _).compose ((snd _ _).compose (widen 24 40))
  sizePlus (sizePlus (sizePlus (sizeConstant scalarOverhead) id)
    (amount.compose signedWordSize)) padding

/-- Exact signed width is an ingress/materializer premise, not an assertion that
    Binary.word itself is an i64. The scalar padding width is structural. -/
def ScalarCanonical (item : Checked ScalarItem) : Prop :=
  (Binary.decode item.parts.2.parts.1).length = 64

theorem scalarSizeModel_bound (id : Checked (FixedWord.type 63))
    (amount : Checked (FixedWord.type 64)) (padding : Checked (FixedWord.type 24)) :
    scalarSizeModel id amount padding ≤ 2^24 + 68 := by
  have := decimalDigitCount_bound (FixedWord.value 63 id)
  have := signedDecimalLength_bound amount
  have := FixedWord.value_bound 24 padding
  unfold scalarSizeModel
  rw [scalarOverhead_eq]
  omega

/-- In particular every checked addition is in range; the rejection branch
    cannot be taken by the indicated canonical source representation. -/
theorem scalarSize_spec (id : Checked (FixedWord.type 63))
    (amount : Checked (FixedWord.type 64)) (padding : Checked (FixedWord.type 24)) :
    scalarSize.meaning (.pair id (.pair (Binary.encode (FixedWord.decode 64 amount)) padding)) =
      FixedWord.ofNat 64 (scalarSizeModel id amount padding) := by
  have bound := scalarSizeModel_bound id amount padding
  have total : scalarSizeModel id amount padding < 2^64 := by omega
  unfold scalarSizeModel at total ⊢
  let word := Binary.encode (FixedWord.decode 64 amount)
  let rest := Checked.pair word padding
  let row := Checked.pair id rest
  let idFunction : PureFunction ScalarItem Scalar := (fst _ _).compose idDigits
  let amountField : PureFunction ScalarItem Binary.word := (snd _ _).compose (fst _ _)
  let paddingFunction : PureFunction ScalarItem Scalar :=
    (snd _ _).compose ((snd _ _).compose (widen 24 40))
  have idLaw : idFunction.meaning row =
      FixedWord.ofNat 64 (decimalDigitCount (FixedWord.value 63 id)) :=
    compose_at (fst _ _) idDigits row id _ (fst_spec row) (idDigits_spec id)
  have amountFieldLaw : amountField.meaning row = word :=
    compose_at (snd _ _) (fst _ _) row rest word (snd_spec row) (fst_spec rest)
  have amountLaw : (amountField.compose signedWordSize).meaning row =
      FixedWord.ofNat 64 (signedDecimalLength amount) :=
    compose_at amountField signedWordSize row (Binary.encode (FixedWord.decode 64 amount))
      (FixedWord.ofNat 64 (signedDecimalLength amount)) amountFieldLaw (signedWordSize_spec amount)
  have paddingLaw : paddingFunction.meaning row =
      FixedWord.ofNat 64 (FixedWord.value 24 padding) :=
    compose_at (snd _ _) ((snd _ _).compose (widen 24 40)) row rest _ (snd_spec row)
      (compose_at (snd _ _) (widen 24 40) rest padding _ (snd_spec rest)
        (widen_literal 24 40 padding))
  have headerLaw := sizePlus_spec (sizeConstant scalarOverhead) idFunction row
    scalarOverhead (decimalDigitCount (FixedWord.value 63 id))
    (constant_spec _ row) idLaw (by omega)
  have amountTotalLaw := sizePlus_spec (sizePlus (sizeConstant scalarOverhead) idFunction)
    (amountField.compose signedWordSize) row
    (scalarOverhead + decimalDigitCount (FixedWord.value 63 id)) (signedDecimalLength amount)
    headerLaw amountLaw (by omega)
  have result := sizePlus_spec
    (sizePlus (sizePlus (sizeConstant scalarOverhead) idFunction) (amountField.compose signedWordSize))
    paddingFunction row
    (scalarOverhead + decimalDigitCount (FixedWord.value 63 id) + signedDecimalLength amount)
    (FixedWord.value 24 padding) amountTotalLaw paddingLaw total
  have code : scalarSize =
      sizePlus
        (sizePlus (sizePlus (sizeConstant scalarOverhead) idFunction) (amountField.compose signedWordSize))
        paddingFunction := rfl
  exact meaning_transport scalarSize
    (sizePlus
      (sizePlus (sizePlus (sizeConstant scalarOverhead) idFunction) (amountField.compose signedWordSize))
      paddingFunction)
    (.pair id (.pair (Binary.encode (FixedWord.decode 64 amount)) padding)) row
    (FixedWord.ofNat 64
      (scalarOverhead + decimalDigitCount (FixedWord.value 63 id) + signedDecimalLength amount +
        FixedWord.value 24 padding))
    code (by rfl) result

/-- Width alone is sufficient for the implementation bound; no assumption
    about a fixture, a byte budget, or a supplied overflow flag is used. -/
theorem scalarSize_exact_of_canonical (item : Checked ScalarItem) (canonical : ScalarCanonical item) :
    ∃ size, size ≤ 2^24 + 68 ∧ scalarSize.meaning item = FixedWord.ofNat 64 size := by
  obtain ⟨amount, encoded⟩ := (FixedWord.encode_exists_iff 64
    (Binary.decode item.parts.2.parts.1)).mpr canonical
  have decoded := FixedWord.decode_encode 64 (Binary.decode item.parts.2.parts.1) amount encoded
  have word : Binary.encode (FixedWord.decode 64 amount) = item.parts.2.parts.1 := by
    rw [decoded, Binary.encode_decode]
  refine ⟨scalarSizeModel item.parts.1 amount item.parts.2.parts.2,
    scalarSizeModel_bound _ _ _, ?_⟩
  have law := scalarSize_spec item.parts.1 amount item.parts.2.parts.2
  simpa only [word, pair_eta] using law

theorem scalarSize_not_rejection (item : Checked ScalarItem) (canonical : ScalarCanonical item) :
    scalarSize.meaning item ≠ rejection := by
  obtain ⟨size, bound, exactSize⟩ := scalarSize_exact_of_canonical item canonical
  intro rejected
  rw [exactSize] at rejected
  have values := congrArg (FixedWord.value 64) rejected
  rw [FixedWord.ofNat_exact 64 size (by omega)] at values
  change size = FixedWord.value 64 (FixedWord.ofNat 64 (2^64-1)) at values
  rw [FixedWord.ofNat_exact 64 (2^64-1) (by decide)] at values
  omega

/-- No giant padding string or ListNat is allocated by the size callback. -/
theorem scalar_boundary_padding :
    scalarSizeModel (FixedWord.ofNat 63 1) (FixedWord.ofNat 64 7)
      (FixedWord.ofNat 24 8388576) = 8388608 := by decide

theorem scalar_min_i64_boundary :
    scalarSizeModel (FixedWord.ofNat 63 (2^63-1)) (FixedWord.ofNat 64 (2^63))
      (FixedWord.ofNat 24 8388539) = 8388608 := by decide

/-- Ordinary decimal syntax, restricted to the declared used/limit ≤ 100. -/
def smallDigits : PureFunction .nat Scalar :=
  choose (le (PureFunction.identity _) (number 9)) (sizeConstant 1)
    (choose (le (PureFunction.identity _) (number 99)) (sizeConstant 2) (sizeConstant 3))
def smallDigitsModel (n : Nat) : Nat := if n ≤ 9 then 1 else if n ≤ 99 then 2 else 3

theorem smallDigits_spec (x : Checked .nat) :
    smallDigits.meaning x = FixedWord.ofNat 64 (smallDigitsModel x.asNat) := by
  simp only [smallDigits, smallDigitsModel, choose_spec, le_spec, number, constant_spec,
    identity_spec, Checked.asNat_nat, DomainAuthority.truth_boolean, decide_eq_true_eq, sizeConstant]
  by_cases one : x.asNat ≤ 9 <;> by_cases two : x.asNat ≤ 99 <;> simp [one, two]

def escapeByteModel (n : Nat) : Nat :=
  if n = 34 ∨ n = 92 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 12 ∨ n = 13 then 2
  else if n ≤ 31 then 6 else 1

/-- Test the seven two-byte JSON escapes; all other C0 bytes use \\u00XX.
    Other canonical UTF8 bytes pass through unchanged (ensure_ascii=false). -/
def escapeByte : PureFunction .nat Scalar :=
  let input := PureFunction.identity .nat
  let fallback := choose (le input (number 31)) (sizeConstant 6) (sizeConstant 1)
  [34, 92, 8, 9, 10, 12, 13].foldr
    (fun n rest => choose (eqNat input (number n)) (sizeConstant 2) rest) fallback

theorem escapeByte_spec (x : Checked .nat) :
    escapeByte.meaning x = FixedWord.ofNat 64 (escapeByteModel x.asNat) := by
  simp only [escapeByte, List.foldr_cons, List.foldr_nil, choose_spec, eqNat_spec,
    le_spec, number, constant_spec, identity_spec, DomainAuthority.truth_boolean, beq_iff_eq,
    Checked.asNat_nat, decide_eq_true_eq, sizeConstant]
  change (if _ then _ else _) = _
  simp only [escapeByteModel]
  repeat (first | (solve | simp_all) | split)

theorem escapeByteModel_bound (n : Nat) : escapeByteModel n ≤ 6 := by
  unfold escapeByteModel
  split <;> (try split) <;> omega

/-- Symbolic accumulator helpers keep fold proofs independent of the concrete
    fixed-word type and of the arithmetic program's resource accounting. -/
def weightedBody (weight : PureFunction item accum)
    (combine : PureFunction (.product accum accum) accum)
    (initial : Checked accum) (context : List Ty) :
    PureTerm (.sum .unit (.product item accum) :: context) accum :=
  cases (ref .zero) (literal initial)
    (call combine (pair (call weight (first (ref .zero))) (second (ref .zero))))

theorem weightedFold_nil (weight : PureFunction item accum)
    (combine : PureFunction (.product accum accum) accum)
    (initial : Checked accum) (env : Environment context) :
    (sequenceFoldRun (weightedBody weight combine initial context) env []).value = initial := rfl

theorem weightedFold_cons (weight : PureFunction item accum)
    (combine : PureFunction (.product accum accum) accum)
    (initial : Checked accum) (env : Environment context)
    (x : Checked item) (xs : List (Checked item)) :
    (sequenceFoldRun (weightedBody weight combine initial context) env (x :: xs)).value =
      combine.meaning (.pair (weight.meaning x)
        (sequenceFoldRun (weightedBody weight combine initial context) env xs).value) := by
  simp only [sequenceFoldRun, weightedBody, cases_value, ref_value, Environment.cons,
    Checked.branch_right, call_value, pair_value, first_value, second_value, Checked.parts_pair]

theorem foldCode_value
    (body : PureTerm [.sum .unit (.product item accum), .list item] accum)
    (xs : Checked (.list item)) :
    ((sequenceFold (ref .zero) body).toFunction).meaning xs =
      (sequenceFoldRun body (Environment.empty.cons xs) (sequenceValues xs)).value := rfl

/-- Direct term projection of a fold, proved under symbolic component types. -/
theorem foldSecond_spec {left right : Ty}
    (body : PureTerm [.sum .unit (.product item (.product left right)), .list item] (.product left right))
    (xs : Checked (.list item)) (state : Checked (.product left right)) (result : Checked right)
    (run : (sequenceFoldRun body (Environment.empty.cons xs) (sequenceValues xs)).value = state)
    (output : state.parts.2 = result) :
    ((PureTerm.second (sequenceFold (ref .zero) body)).toFunction).meaning xs = result := by
  change (sequenceFoldRun body (Environment.empty.cons xs) (sequenceValues xs)).value.parts.2 = result
  rw [run, output]

/-- Right fold into a checked binary accumulator. No byte payload is copied. -/
def sizeFoldBody (weight : PureFunction item Scalar) (initial : Nat) (context : List Ty) :
    PureTerm (.sum .unit (.product item Scalar) :: context) Scalar :=
  weightedBody weight sizeAdd (FixedWord.ofNat 64 initial) context
def sizeFold (weight : PureFunction item Scalar) (initial : Nat) : PureFunction (.list item) Scalar :=
  (sequenceFold (ref .zero) (sizeFoldBody weight initial [_])).toFunction

def sizeFoldModel (weight : Checked item → Nat) (initial : Nat) (xs : List (Checked item)) : Nat :=
  xs.foldr (fun x n => weight x + n) initial

theorem sizeFold_loop (weight : PureFunction item Scalar) (model : Checked item → Nat)
    (exactWeight : ∀ x, weight.meaning x = FixedWord.ofNat 64 (model x))
    (initial : Nat) (env : Environment context) (xs : List (Checked item))
    (fits : sizeFoldModel model initial xs < 2^64) :
    (sequenceFoldRun (sizeFoldBody weight initial context) env xs).value =
      FixedWord.ofNat 64 (sizeFoldModel model initial xs) := by
  unfold sizeFoldBody
  induction xs with
  | nil => exact weightedFold_nil weight sizeAdd (FixedWord.ofNat 64 initial) env
  | cons x xs ih =>
    have tailFits : sizeFoldModel model initial xs < 2^64 := by
      simp only [sizeFoldModel, List.foldr_cons] at fits
      unfold sizeFoldModel
      omega
    rw [weightedFold_cons, ih tailFits, exactWeight]
    exact sizeAdd_literals _ _ fits

theorem sizeFold_spec (weight : PureFunction item Scalar) (model : Checked item → Nat)
    (exactWeight : ∀ x, weight.meaning x = FixedWord.ofNat 64 (model x))
    (initial : Nat) (xs : Checked (.list item))
    (fits : sizeFoldModel model initial (sequenceValues xs) < 2^64) :
    (sizeFold weight initial).meaning xs =
      FixedWord.ofNat 64 (sizeFoldModel model initial (sequenceValues xs)) :=
  (foldCode_value (sizeFoldBody weight initial [.list item]) xs).trans
    (sizeFold_loop weight model exactWeight initial (Environment.empty.cons xs) (sequenceValues xs) fits)

/-- Includes both surrounding quotes. -/
def textSizeModel (text : Checked Bytes) : Nat :=
  sizeFoldModel (fun b => escapeByteModel b.asNat) 2 (sequenceValues text)
def textSize : PureFunction Bytes Scalar := sizeFold escapeByte 2

theorem textSizeModel_bound (text : Checked Bytes) :
    textSizeModel text ≤ 6 * (sequenceValues text).length + 2 := by
  unfold textSizeModel sizeFoldModel
  induction sequenceValues text with
  | nil => simp
  | cons x xs ih =>
    have := escapeByteModel_bound x.asNat
    change xs.foldr (fun x n => escapeByteModel x.asNat + n) 2 ≤ 6 * xs.length + 2 at ih
    change escapeByteModel x.asNat + xs.foldr (fun x n => escapeByteModel x.asNat + n) 2 ≤
      6 * (xs.length + 1) + 2
    omega

theorem textSize_spec (text : Checked Bytes) (bound : (sequenceValues text).length ≤ 128) :
    textSize.meaning text = FixedWord.ofNat 64 (textSizeModel text) := by
  apply sizeFold_spec escapeByte (fun b => escapeByteModel b.asNat) escapeByte_spec 2 text
  have h := textSizeModel_bound text
  change textSizeModel text < 2^64
  omega

/-- Phase modulo three plus a binary length: the first byte of each group adds
    four, the next two add nothing. This implements padded base64 without ever
    constructing its characters or converting an aggregate Nat to a word. -/
abbrev Base64State := Ty.product .nat Scalar

theorem phaseStep_spec (advance : PureFunction (.product .nat accum) accum)
    (phase : Nat) (value : Checked accum) :
    (choose (eqNat (fst _ _) (number 0))
      (fork (number 1) advance)
      (choose (eqNat (fst _ _) (number 1))
        (fork (number 2) (snd _ _)) (fork (number 0) (snd _ _)))).meaning (.pair (.nat phase) value) =
      if phase = 0 then .pair (.nat 1) (advance.meaning (.pair (.nat phase) value))
      else if phase = 1 then .pair (.nat 2) value else .pair (.nat 0) value := by
  simp only [choose_spec, eqNat_spec, fst_spec, fork_spec, snd_spec, number, constant_spec,
    Checked.parts_pair, Checked.asNat_nat, DomainAuthority.truth_boolean, beq_iff_eq]

def base64Step : PureFunction Base64State Base64State :=
  choose (eqNat (fst _ _) (number 0))
    (fork (number 1) (sizePlus (snd _ _) (sizeConstant 4)))
    (choose (eqNat (fst _ _) (number 1))
      (fork (number 2) (snd _ _)) (fork (number 0) (snd _ _)))

def base64State (n : Nat) : Checked Base64State :=
  .pair (.nat (n % 3)) (FixedWord.ofNat 64 (4 * ((n + 2) / 3)))

/-- Project the pair while treating its fixed-word payload as an opaque value. -/
theorem base64State_size (n : Nat) :
    (base64State n).parts.2 = FixedWord.ofNat 64 (4 * ((n + 2) / 3)) :=
  congrArg Prod.snd
    (Checked.parts_pair (.nat (n % 3)) (FixedWord.ofNat 64 (4 * ((n + 2) / 3))))

def iterateBody (step : PureFunction accum accum) (initial : Checked accum) (context : List Ty) :
    PureTerm (.sum .unit (.product item accum) :: context) accum :=
  cases (ref .zero) (literal initial) (call step (second (ref .zero)))

theorem iterateFold_nil (step : PureFunction accum accum) (initial : Checked accum)
    (env : Environment context) :
    (sequenceFoldRun (iterateBody (item := item) step initial context) env []).value = initial := rfl

theorem iterateFold_cons (step : PureFunction accum accum) (initial : Checked accum)
    (env : Environment context) (x : Checked item) (xs : List (Checked item)) :
    (sequenceFoldRun (iterateBody step initial context) env (x :: xs)).value =
      step.meaning (sequenceFoldRun (iterateBody step initial context) env xs).value := by
  simp only [sequenceFoldRun, iterateBody, cases_value, ref_value, Environment.cons,
    Checked.branch_right, call_value, second_value, Checked.parts_pair]

def base64Body (context : List Ty) :
    PureTerm (.sum .unit (.product .nat Base64State) :: context) Base64State :=
  iterateBody base64Step (base64State 0) context

/-- Direct P0 projection avoids a composed function call around the fold.
    Its logical/native costs therefore differ from the former composed form. -/
def base64Size : PureFunction Bytes Scalar :=
  (PureTerm.second (sequenceFold (ref .zero) (base64Body [Bytes]))).toFunction
def base64SizeModel (bytes : Checked Bytes) : Nat := 4 * (((sequenceValues bytes).length + 2) / 3)

theorem base64Step_spec (n : Nat) (bound : n ≤ 128) :
    base64Step.meaning (base64State n) = base64State (n+1) := by
  have fits : 4 * ((n+2)/3) + 4 < 2^64 := by omega
  have increment := sizePlus_spec (snd .nat Scalar) (sizeConstant 4)
    (.pair (.nat (n % 3)) (FixedWord.ofNat 64 (4 * ((n+2)/3))))
    (4 * ((n+2)/3)) 4 (snd_spec _) (constant_spec _ _) fits
  have step := phaseStep_spec (sizePlus (snd .nat Scalar) (sizeConstant 4))
    (n % 3) (FixedWord.ofNat 64 (4 * ((n+2)/3)))
  rw [increment] at step
  have code : base64Step =
      choose (eqNat (fst _ _) (number 0))
        (fork (number 1) (sizePlus (snd .nat Scalar) (sizeConstant 4)))
        (choose (eqNat (fst _ _) (number 1))
          (fork (number 2) (snd _ _)) (fork (number 0) (snd _ _))) := rfl
  have input : base64State n =
      .pair (.nat (n % 3)) (FixedWord.ofNat 64 (4 * ((n+2)/3))) := rfl
  have named := (congrArg base64Step.meaning input).trans
    (congrArg (fun f : PureFunction Base64State Base64State =>
      f.meaning (.pair (.nat (n % 3)) (FixedWord.ofNat 64 (4 * ((n+2)/3))))) code)
  refine (named.trans step).trans ?_
  have rem := Nat.mod_lt n (by decide : 0 < 3)
  by_cases first : n % 3 = 0
  · have phase : (n+1) % 3 = 1 := by omega
    have size : 4 * ((n+1+2)/3) = 4 * ((n+2)/3) + 4 := by omega
    simp only [first, ↓reduceIte, base64State, phase, size]
  · by_cases second : n % 3 = 1
    · have phase : (n+1) % 3 = 2 := by omega
      have size : 4 * ((n+1+2)/3) = 4 * ((n+2)/3) := by omega
      simp only [second, Nat.one_ne_zero, ↓reduceIte, base64State, phase, size]
    · have phase : (n+1) % 3 = 0 := by omega
      have size : 4 * ((n+1+2)/3) = 4 * ((n+2)/3) := by omega
      simp only [first, second, ↓reduceIte, base64State, phase, size]

theorem base64_loop (env : Environment context) (xs : List (Checked .nat)) (bound : xs.length ≤ 128) :
    (sequenceFoldRun (base64Body context) env xs).value = base64State xs.length := by
  unfold base64Body
  induction xs with
  | nil => exact iterateFold_nil base64Step (base64State 0) env
  | cons x xs ih =>
    rw [iterateFold_cons, ih (by simpa only [List.length_cons] using Nat.le_of_succ_le bound)]
    exact base64Step_spec xs.length (by simp only [List.length_cons] at bound; omega)

theorem base64Size_spec (bytes : Checked Bytes) (bound : (sequenceValues bytes).length ≤ 128) :
    base64Size.meaning bytes = FixedWord.ofNat 64 (base64SizeModel bytes) := by
  have numeric : 4 * (((sequenceValues bytes).length + 2) / 3) = base64SizeModel bytes := rfl
  have encoded := congrArg (FixedWord.ofNat 64) numeric
  have output := (base64State_size (sequenceValues bytes).length).trans encoded
  exact foldSecond_spec (base64Body [Bytes]) bytes
    (base64State (sequenceValues bytes).length) (FixedWord.ofNat 64 (base64SizeModel bytes))
    (base64_loop (Environment.empty.cons bytes) (sequenceValues bytes) bound)
    output

theorem base64SizeModel_bound (bytes : Checked Bytes) (bound : (sequenceValues bytes).length ≤ 128) :
    base64SizeModel bytes ≤ 172 := by unfold base64SizeModel; omega

/-- Exact record punctuation; the two string quote pairs are accounted here
    except label quotes, which are already included in textSize. -/
def detailOverhead : Nat :=
  "{\"label\":".utf8ByteSize + ",\"bytes\":\"".utf8ByteSize +
    "\",\"used\":".utf8ByteSize + ",\"limit\":".utf8ByteSize + "}".utf8ByteSize

def readyOverhead : Nat := "{\"case\":\"Ready\",\"value\":".utf8ByteSize + "}".utf8ByteSize
def pendingSize : Nat := "{\"case\":\"Pending\"}".utf8ByteSize

def projectionOverhead : Nat :=
  "{\"a.id\":".utf8ByteSize + ",\"a.payload\":\"".utf8ByteSize +
    "\",\"b.detail\":".utf8ByteSize + ",\"b.state\":".utf8ByteSize + "}".utf8ByteSize

theorem punctuation_sizes : detailOverhead = 38 ∧ readyOverhead = 25 ∧
    pendingSize = 18 ∧ projectionOverhead = 47 := by decide

def detailSizeModel (d : Checked Detail) : Nat :=
  detailOverhead + textSizeModel d.parts.1 + base64SizeModel d.parts.2.parts.1 +
    smallDigitsModel d.parts.2.parts.2.parts.1.asNat + smallDigitsModel d.parts.2.parts.2.parts.2.asNat

def detailSize : PureFunction Detail Scalar :=
  sizePlus
    (sizePlus
      (sizePlus (sizePlus (sizeConstant detailOverhead) ((fst _ _).compose textSize))
        ((snd _ _).compose ((fst _ _).compose base64Size)))
      ((snd _ _).compose ((snd _ _).compose ((fst _ _).compose smallDigits))))
    ((snd _ _).compose ((snd _ _).compose ((snd _ _).compose smallDigits)))

def stateSizeModel (s : Checked State) : Nat :=
  match s.branch with
  | .inl _ => pendingSize
  | .inr d => readyOverhead + detailSizeModel d

def stateSize : PureFunction State Scalar :=
  (cases (ref .zero) (literal (FixedWord.ofNat 64 pendingSize))
    (call (sizePlus (sizeConstant readyOverhead) detailSize) (ref .zero))).toFunction

def typedSizeModel (p : Checked Projection) : Nat :=
  projectionOverhead + decimalDigitCount (FixedWord.value 63 p.parts.1) +
    base64SizeModel p.parts.2.parts.1 + detailSizeModel p.parts.2.parts.2.parts.1 +
    stateSizeModel p.parts.2.parts.2.parts.2

def typedSize : PureFunction Projection Scalar :=
  sizePlus
    (sizePlus
      (sizePlus (sizePlus (sizeConstant projectionOverhead) ((fst _ _).compose idDigits))
        ((snd _ _).compose ((fst _ _).compose base64Size)))
      ((snd _ _).compose ((snd _ _).compose ((fst _ _).compose detailSize))))
    ((snd _ _).compose ((snd _ _).compose ((snd _ _).compose stateSize)))

/-- Codec premises, not a universal Text/Bytes decoder. UTF8 canonicality is
    stated by equality to an actual String encoding, not merely byte bounds. -/
def CanonicalBytes (value : Checked Bytes) : Prop :=
  (sequenceValues value).length ≤ 128 ∧ ∀ b ∈ sequenceValues value, b.asNat < 256

def CanonicalText (value : Checked Bytes) : Prop :=
  (sequenceValues value).length ≤ 128 ∧ ∃ text : String, value = bytes text

def DetailCodec (d : Checked Detail) : Prop :=
  CanonicalText d.parts.1 ∧ CanonicalBytes d.parts.2.parts.1 ∧
    d.parts.2.parts.2.parts.1.asNat ≤ d.parts.2.parts.2.parts.2.asNat ∧
    d.parts.2.parts.2.parts.2.asNat ≤ 100

def StateCodec (s : Checked State) : Prop :=
  match s.branch with
  | .inl _ => True
  | .inr d => DetailCodec d

def TypedCodec (p : Checked Projection) : Prop :=
  CanonicalBytes p.parts.2.parts.1 ∧ DetailCodec p.parts.2.parts.2.parts.1 ∧
    StateCodec p.parts.2.parts.2.parts.2

theorem smallDigitsModel_bound (n : Nat) : smallDigitsModel n ≤ 3 := by
  unfold smallDigitsModel
  split <;> (try split) <;> omega

theorem detailSizeModel_bound (d : Checked Detail) (codec : DetailCodec d) : detailSizeModel d ≤ 986 := by
  have ht := textSizeModel_bound d.parts.1
  have hb := base64SizeModel_bound d.parts.2.parts.1 codec.2.1.1
  have hu := smallDigitsModel_bound d.parts.2.parts.2.parts.1.asNat
  have hl := smallDigitsModel_bound d.parts.2.parts.2.parts.2.asNat
  have htext := codec.1.1
  unfold detailSizeModel
  rw [punctuation_sizes.1]
  omega

theorem detailSize_spec (d : Checked Detail) (codec : DetailCodec d) :
    detailSize.meaning d = FixedWord.ofNat 64 (detailSizeModel d) := by
  have bound := detailSizeModel_bound d codec
  have total : detailSizeModel d < 2^64 := by omega
  unfold detailSizeModel at total ⊢
  let textFunction : PureFunction Detail Scalar := (fst _ _).compose textSize
  let payloadFunction : PureFunction Detail Scalar :=
    (snd _ _).compose ((fst _ _).compose base64Size)
  let usedFunction : PureFunction Detail Scalar :=
    (snd _ _).compose ((snd _ _).compose ((fst _ _).compose smallDigits))
  let limitFunction : PureFunction Detail Scalar :=
    (snd _ _).compose ((snd _ _).compose ((snd _ _).compose smallDigits))
  have textLaw : textFunction.meaning d = FixedWord.ofNat 64 (textSizeModel d.parts.1) :=
    compose_at (fst _ _) textSize d d.parts.1 _ (fst_spec d) (textSize_spec _ codec.1.1)
  have payloadLaw : payloadFunction.meaning d =
      FixedWord.ofNat 64 (base64SizeModel d.parts.2.parts.1) :=
    compose_at (snd _ _) ((fst _ _).compose base64Size) d d.parts.2 _ (snd_spec d)
      (compose_at (fst _ _) base64Size d.parts.2 d.parts.2.parts.1 _ (fst_spec _)
        (base64Size_spec _ codec.2.1.1))
  have usedLaw : usedFunction.meaning d =
      FixedWord.ofNat 64 (smallDigitsModel d.parts.2.parts.2.parts.1.asNat) :=
    compose_at (snd _ _) ((snd _ _).compose ((fst _ _).compose smallDigits))
      d d.parts.2 _ (snd_spec d)
      (compose_at (snd _ _) ((fst _ _).compose smallDigits)
        d.parts.2 d.parts.2.parts.2 _ (snd_spec _)
        (compose_at (fst _ _) smallDigits d.parts.2.parts.2 d.parts.2.parts.2.parts.1 _
          (fst_spec _) (smallDigits_spec _)))
  have limitLaw : limitFunction.meaning d =
      FixedWord.ofNat 64 (smallDigitsModel d.parts.2.parts.2.parts.2.asNat) :=
    compose_at (snd _ _) ((snd _ _).compose ((snd _ _).compose smallDigits))
      d d.parts.2 _ (snd_spec d)
      (compose_at (snd _ _) ((snd _ _).compose smallDigits)
        d.parts.2 d.parts.2.parts.2 _ (snd_spec _)
        (compose_at (snd _ _) smallDigits d.parts.2.parts.2 d.parts.2.parts.2.parts.2 _
          (snd_spec _) (smallDigits_spec _)))
  let header := sizePlus (sizeConstant detailOverhead) textFunction
  let payload := sizePlus header payloadFunction
  let used := sizePlus payload usedFunction
  have headerLaw := sizePlus_spec (sizeConstant detailOverhead) textFunction d
    detailOverhead (textSizeModel d.parts.1) (constant_spec _ d) textLaw (by omega)
  have payloadTotalLaw := sizePlus_spec header payloadFunction d
    (detailOverhead + textSizeModel d.parts.1) (base64SizeModel d.parts.2.parts.1)
    headerLaw payloadLaw (by omega)
  have usedTotalLaw := sizePlus_spec payload usedFunction d
    (detailOverhead + textSizeModel d.parts.1 + base64SizeModel d.parts.2.parts.1)
    (smallDigitsModel d.parts.2.parts.2.parts.1.asNat) payloadTotalLaw usedLaw (by omega)
  have result := sizePlus_spec used limitFunction d
    (detailOverhead + textSizeModel d.parts.1 + base64SizeModel d.parts.2.parts.1 +
      smallDigitsModel d.parts.2.parts.2.parts.1.asNat)
    (smallDigitsModel d.parts.2.parts.2.parts.2.asNat) usedTotalLaw limitLaw total
  exact meaning_transport detailSize (sizePlus used limitFunction) d d _ rfl rfl result

theorem stateSizeModel_bound (s : Checked State) (codec : StateCodec s) : stateSizeModel s ≤ 1011 := by
  unfold stateSizeModel
  cases h : s.branch with
  | inl unit =>
    change pendingSize ≤ 1011
    rw [punctuation_sizes.2.2.1]
    omega
  | inr d =>
    change readyOverhead + detailSizeModel d ≤ 1011
    have hd : DetailCodec d := by simpa only [StateCodec, h] using codec
    have := detailSizeModel_bound d hd
    rw [punctuation_sizes.2.1]
    omega

private theorem stateApplication_spec (next : PureFunction Detail Scalar) (s : Checked State) :
    (cases (ref .zero) (literal (FixedWord.ofNat 64 pendingSize))
      (call next (ref .zero))).toFunction.meaning s =
      match s.branch with
      | .inl _ => FixedWord.ofNat 64 pendingSize
      | .inr d => next.meaning d := by
  simp only [toFunction_meaning, cases_value, ref_value, Environment.cons,
    literal_value, call_value]
  cases s.branch <;> rfl

theorem stateSize_spec (s : Checked State) (codec : StateCodec s) :
    stateSize.meaning s = FixedWord.ofNat 64 (stateSizeModel s) := by
  have evaluated := stateApplication_spec (sizePlus (sizeConstant readyOverhead) detailSize) s
  change stateSize.meaning s = _ at evaluated
  rw [evaluated]
  unfold stateSizeModel
  cases h : s.branch with
  | inl unit => rfl
  | inr d =>
    have hd : DetailCodec d := by simpa only [StateCodec, h] using codec
    have bound := detailSizeModel_bound d hd
    apply sizePlus_spec (sizeConstant readyOverhead) detailSize d
      readyOverhead (detailSizeModel d) (constant_spec _ d) (detailSize_spec d hd)
    rw [punctuation_sizes.2.1]
    omega

theorem typedSizeModel_bound (p : Checked Projection) (codec : TypedCodec p) : typedSizeModel p ≤ 2235 := by
  have hi := decimalDigitCount_bound (FixedWord.value 63 p.parts.1)
  have hb := base64SizeModel_bound p.parts.2.parts.1 codec.1.1
  have hd := detailSizeModel_bound p.parts.2.parts.2.parts.1 codec.2.1
  have hs := stateSizeModel_bound p.parts.2.parts.2.parts.2 codec.2.2
  unfold typedSizeModel
  rw [punctuation_sizes.2.2.2]
  omega

theorem typedSize_spec (p : Checked Projection) (codec : TypedCodec p) :
    typedSize.meaning p = FixedWord.ofNat 64 (typedSizeModel p) := by
  have bound := typedSizeModel_bound p codec
  have total : typedSizeModel p < 2^64 := by omega
  unfold typedSizeModel at total ⊢
  -- Instantiate opaque composition laws instead of rewriting concrete word programs.
  let idFunction : PureFunction Projection Scalar := (fst _ _).compose idDigits
  let payloadFunction : PureFunction Projection Scalar :=
    (snd _ _).compose ((fst _ _).compose base64Size)
  let detailFunction : PureFunction Projection Scalar :=
    (snd _ _).compose ((snd _ _).compose ((fst _ _).compose detailSize))
  let stateFunction : PureFunction Projection Scalar :=
    (snd _ _).compose ((snd _ _).compose ((snd _ _).compose stateSize))
  have idLaw : idFunction.meaning p =
      FixedWord.ofNat 64 (decimalDigitCount (FixedWord.value 63 p.parts.1)) :=
    compose_at (fst _ _) idDigits p p.parts.1 _ (fst_spec p) (idDigits_spec _)
  have payloadLaw : payloadFunction.meaning p =
      FixedWord.ofNat 64 (base64SizeModel p.parts.2.parts.1) :=
    compose_at (snd _ _) ((fst _ _).compose base64Size) p p.parts.2 _ (snd_spec p)
      (compose_at (fst _ _) base64Size p.parts.2 p.parts.2.parts.1 _ (fst_spec _)
        (base64Size_spec _ codec.1.1))
  have detailLaw : detailFunction.meaning p =
      FixedWord.ofNat 64 (detailSizeModel p.parts.2.parts.2.parts.1) :=
    compose_at (snd _ _) ((snd _ _).compose ((fst _ _).compose detailSize))
      p p.parts.2 _ (snd_spec p)
      (compose_at (snd _ _) ((fst _ _).compose detailSize)
        p.parts.2 p.parts.2.parts.2 _ (snd_spec _)
        (compose_at (fst _ _) detailSize p.parts.2.parts.2 p.parts.2.parts.2.parts.1 _
          (fst_spec _) (detailSize_spec _ codec.2.1)))
  have stateLaw : stateFunction.meaning p =
      FixedWord.ofNat 64 (stateSizeModel p.parts.2.parts.2.parts.2) :=
    compose_at (snd _ _) ((snd _ _).compose ((snd _ _).compose stateSize))
      p p.parts.2 _ (snd_spec p)
      (compose_at (snd _ _) ((snd _ _).compose stateSize)
        p.parts.2 p.parts.2.parts.2 _ (snd_spec _)
        (compose_at (snd _ _) stateSize p.parts.2.parts.2 p.parts.2.parts.2.parts.2 _
          (snd_spec _) (stateSize_spec _ codec.2.2)))
  let header := sizePlus (sizeConstant projectionOverhead) idFunction
  let payload := sizePlus header payloadFunction
  let detail := sizePlus payload detailFunction
  have headerLaw := sizePlus_spec (sizeConstant projectionOverhead) idFunction p
    projectionOverhead (decimalDigitCount (FixedWord.value 63 p.parts.1))
    (constant_spec _ p) idLaw (by omega)
  have payloadTotalLaw := sizePlus_spec header payloadFunction p
    (projectionOverhead + decimalDigitCount (FixedWord.value 63 p.parts.1))
    (base64SizeModel p.parts.2.parts.1) headerLaw payloadLaw (by omega)
  have detailTotalLaw := sizePlus_spec payload detailFunction p
    (projectionOverhead + decimalDigitCount (FixedWord.value 63 p.parts.1) +
      base64SizeModel p.parts.2.parts.1)
    (detailSizeModel p.parts.2.parts.2.parts.1) payloadTotalLaw detailLaw (by omega)
  have result := sizePlus_spec detail stateFunction p
    (projectionOverhead + decimalDigitCount (FixedWord.value 63 p.parts.1) +
      base64SizeModel p.parts.2.parts.1 + detailSizeModel p.parts.2.parts.2.parts.1)
    (stateSizeModel p.parts.2.parts.2.parts.2) detailTotalLaw stateLaw total
  have code : typedSize = sizePlus detail stateFunction := rfl
  exact meaning_transport typedSize (sizePlus detail stateFunction) p p _ code rfl result

/-- Direct Plan.bytes interpretation, without re-running a byte fold. -/
theorem typedSize_value (p : Checked Projection) (codec : TypedCodec p) :
    scalarValue (typedSize.meaning p) = typedSizeModel p := by
  rw [typedSize_spec p codec]
  apply FixedWord.ofNat_exact
  have := typedSizeModel_bound p codec
  omega

theorem scalarSize_value (id : Checked (FixedWord.type 63))
    (amount : Checked (FixedWord.type 64)) (padding : Checked (FixedWord.type 24)) :
    scalarValue (scalarSize.meaning
      (.pair id (.pair (Binary.encode (FixedWord.decode 64 amount)) padding))) =
        scalarSizeModel id amount padding := by
  rw [scalarSize_spec]
  apply FixedWord.ofNat_exact
  have := scalarSizeModel_bound id amount padding
  omega

/- Connecting either arithmetic model to an external serde/Python serializer
    still requires that serializer's exact compact UTF8 representation relation.
    These P0 laws do not certify a host JSON implementation or decode all Text.
    For scalar rows that relation must identify padding with ASCII x repeated
    paddingLength; for typed rows it must include TypedCodec and padded base64. -/

/-- These are source-derived semantic examples, not a fixture lookup in P0. -/
theorem unicode_pending_size :
    typedSizeModel (projection.meaning (.pair firstLink firstDocument)) = 127 := by
  have projected : projection.meaning (.pair firstLink firstDocument) =
      .pair (FixedWord.ofNat 63 11)
        (.pair (sequence [.nat 1, .nat 2]) (.pair firstDetail (.left .unit))) := rfl
  rw [projected]
  decide +kernel

theorem ready_size :
    typedSizeModel (projection.meaning (.pair secondLink secondDocument)) = 178 := by
  rw [project_second]
  decide +kernel

theorem escape_examples : escapeByteModel 34 = 2 ∧ escapeByteModel 92 = 2 ∧
    escapeByteModel 0 = 6 ∧ escapeByteModel 10 = 2 ∧ escapeByteModel 195 = 1 := by decide

def typedDefinition : Module.Definition (PureFunction Projection Scalar) :=
  ⟨⟨"relational-json.typed-size", 1⟩, typedSize⟩
def typedSpecification : Module.Specification (PureFunction Projection Scalar) :=
  ⟨⟨"relational-json.typed-size-exact", 1⟩, fun function => ∀ p, TypedCodec p →
    function.meaning p = FixedWord.ofNat 64 (typedSizeModel p)⟩
theorem typedCertificate : Module.Certificate True typedSpecification typedDefinition :=
  ⟨fun _ => typedSize_spec⟩
def typedClient := Module.importDefinition typedDefinition typedSpecification typedCertificate True.intro

def scalarDefinition : Module.Definition (PureFunction ScalarItem Scalar) :=
  ⟨⟨"relational-json.scalar-size", 1⟩, scalarSize⟩
def scalarSpecification : Module.Specification (PureFunction ScalarItem Scalar) :=
  ⟨⟨"relational-json.scalar-size-exact", 1⟩, fun function => ∀ id amount padding,
    function.meaning (.pair id (.pair (Binary.encode (FixedWord.decode 64 amount)) padding)) =
      FixedWord.ofNat 64 (scalarSizeModel id amount padding)⟩
theorem scalarCertificate : Module.Certificate True scalarSpecification scalarDefinition :=
  ⟨fun _ => scalarSize_spec⟩
def scalarClient := Module.importDefinition scalarDefinition scalarSpecification scalarCertificate True.intro

end Ral.DomainRelationalJsonSize
