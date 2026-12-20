import Ral.BinaryNatural
import Ral.BinarySubtract
import Ral.SequenceTraversal

namespace Ral.Library.BinaryNaturalSubtract

open PureTerm BinaryNatural

/- The first pass consumes low bits and keeps a reversed difference spine.
   The second pass reverses that spine and folds the canonical bit constructor.
   All loop counts are bit depths or actual list lengths, never magnitudes. -/

private def fromDigits : List Bool → Checked type
  | [] => zero
  | digit :: rest => bit digit (fromDigits rest)

private def assembleFold (context : List Ty) :
    PureTerm (.sum .unit (.product .boolean type) :: context) type :=
  cases (ref .zero) (literal zero) (call bitFunction (ref .zero))

private theorem assemble_loop (env : Environment context) (digits : List Bool) :
    (sequenceFoldRun (assembleFold context) env (digits.map boolean)).value =
      fromDigits digits := by
  induction digits with
  | nil => rfl
  | cons digit rest ih =>
    change bitFunction.meaning (.pair (boolean digit)
      (sequenceFoldRun (assembleFold context) env (rest.map boolean)).value) = _
    rw [ih, bitFunction_spec]
    rfl

private def assemble : PureFunction (.list .boolean) type :=
  (sequenceFold (call (Traversal.reverseRows .boolean) (ref .zero))
    (assembleFold [.list .boolean])).toFunction

private theorem assemble_spec (digits : List Bool) :
    assemble.meaning (sequence (digits.map boolean)) = fromDigits digits.reverse := by
  change (sequenceFoldRun (assembleFold [.list .boolean])
    (Environment.empty.cons (sequence (digits.map boolean)))
    (sequenceValues ((Traversal.reverseRows .boolean).meaning
      (sequence (digits.map boolean))))).value = _
  rw [Traversal.reverseRows_spec, ← List.map_reverse, sequenceValues_sequence]
  exact assemble_loop _ _

private def scanType : Ty :=
  .product type (.product type (.product .boolean (.list .boolean)))

private structure Scan where
  lhs : Checked type
  rhs : Checked type
  borrow : Bool
  digits : List Bool

private def encodeScan (s : Scan) : Checked scanType :=
  .pair s.lhs (.pair s.rhs (.pair (boolean s.borrow) (sequence (s.digits.map boolean))))

private def scanNext (s : Scan) : Scan :=
  let next := BinarySubtract.fullSubtractBit (lowBit s.lhs) (lowBit s.rhs) s.borrow
  ⟨half s.lhs, half s.rhs, next.1, next.2 :: s.digits⟩

private def scanStep : PureFunction scanType scanType :=
  (bind (call splitBit (first (ref .zero)))
    (bind (call splitBit (first (second (ref (.successor .zero)))))
      (bind (call BinarySubtract.fullSubtractor
        (pair (first (ref (.successor .zero)))
          (pair (first (ref .zero))
            (first (second (second (ref (.successor (.successor .zero)))))))))
        (pair (second (ref (.successor (.successor .zero))))
          (pair (second (ref (.successor .zero)))
            (pair (first (ref .zero))
              (sequenceCons (second (ref .zero))
                (second (second (second
                  (ref (.successor (.successor (.successor .zero)))))))))))))).toFunction

set_option backward.isDefEq.respectTransparency.types false in
set_option backward.isDefEq.respectTransparency false in
private theorem scanStep_spec (s : Scan) :
    scanStep.meaning (encodeScan s) = encodeScan (scanNext s) := by
  simp only [scanStep, toFunction_meaning, bind_value, call_value, first_value,
    second_value, ref_value, pair_value, sequenceCons_value, scanType, Binary.bitPair,
    Environment.cons, encodeScan, Checked.parts_pair, splitBit_spec]
  rw [show Checked.pair (boolean (lowBit s.rhs)) (boolean s.borrow) =
      Binary.encodePair (lowBit s.rhs, s.borrow) from rfl,
    BinarySubtract.fullSubtractor_spec]
  rfl

private def scanIterate : Nat → Scan → Scan
  | 0, s => s
  | count + 1, s => scanIterate count (scanNext s)

private theorem scanIterate_encoded (count : Nat) (s : Scan) :
    repeatValue scanStep.meaning count (encodeScan s) = encodeScan (scanIterate count s) := by
  induction count generalizing s with
  | zero => rfl
  | succ count ih => simp only [repeatValue, scanStep_spec, scanIterate, ih]

private theorem scanIterate_add (m n : Nat) (s : Scan) :
    scanIterate n (scanIterate m s) = scanIterate (m + n) s := by
  induction m generalizing s with
  | zero => simp only [scanIterate, Nat.zero_add]
  | succ m ih => simpa only [Nat.succ_add, scanIterate] using ih (scanNext s)

/-- Mathematical low-bit-first borrow recurrence, not an implementation oracle. -/
private def differenceDigits : Nat → Checked type → Checked type → Bool → List Bool
  | 0, _, _, _ => []
  | count + 1, lhs, rhs, borrow =>
    let next := BinarySubtract.fullSubtractBit (lowBit lhs) (lowBit rhs) borrow
    next.2 :: differenceDigits count (half lhs) (half rhs) next.1

private theorem scanIterate_digits (count : Nat) (s : Scan) :
    (scanIterate count s).digits.reverse =
      s.digits.reverse ++ differenceDigits count s.lhs s.rhs s.borrow := by
  induction count generalizing s with
  | zero => simp only [scanIterate, differenceDigits, List.append_nil]
  | succ count ih =>
    rw [scanIterate, ih]
    simp only [scanNext, differenceDigits, List.reverse_cons, List.append_assoc,
      List.singleton_append]

private theorem value_of_depth_zero (n : Checked type) (h : depth n = 0) :
    value n = 0 := by
  rcases natural_cases n with hz | ⟨p, hp⟩
  · subst n; rfl
  · subst n
    have positive := positiveDepth_pos (decodePositive p)
    change positiveDepth (decodePositive p) = 0 at h
    omega

private theorem bitValue_le_one (digit : Bool) : bitValue digit ≤ 1 := by
  cases digit <;> decide

private theorem differenceDigits_value (count : Nat) (lhs rhs : Checked type)
    (borrow : Bool) (leftDepth : depth lhs ≤ count) (rightDepth : depth rhs ≤ count)
    (ordered : value rhs + bitValue borrow ≤ value lhs) :
    value (fromDigits (differenceDigits count lhs rhs borrow)) =
      value lhs - (value rhs + bitValue borrow) := by
  induction count generalizing lhs rhs borrow with
  | zero =>
    have hl := value_of_depth_zero lhs (by omega)
    simp only [differenceDigits, fromDigits, value_zero, hl, Nat.zero_sub]
  | succ count ih =>
    let next := BinarySubtract.fullSubtractBit (lowBit lhs) (lowBit rhs) borrow
    have hl := value_half lhs
    have hr := value_half rhs
    have conservation :=
      BinarySubtract.fullSubtractBit_conservation (lowBit lhs) (lowBit rhs) borrow
    change bitValue next.2 + bitValue (lowBit rhs) + bitValue borrow =
      bitValue (lowBit lhs) + 2 * bitValue next.1 at conservation
    have digitBound := bitValue_le_one next.2
    have nextOrdered : value (half rhs) + bitValue next.1 ≤ value (half lhs) := by
      omega
    have tail := ih (half lhs) (half rhs) next.1
      (by rw [depth_half]; omega) (by rw [depth_half]; omega) nextOrdered
    change value (bit next.2
      (fromDigits (differenceDigits count (half lhs) (half rhs) next.1))) = _
    rw [value_bit, tail]
    omega

private def rawBody : PureTerm [.product type type] type :=
  call assemble (second (second (second
    (natFold (call bitDepth (second (ref .zero)))
      (natFold (call bitDepth (first (ref .zero)))
        (pair (first (ref .zero))
          (pair (second (ref .zero))
            (pair (literal (boolean false)) (literal (sequence [])))))
        (call scanStep (ref (.successor .zero))))
      (call scanStep (ref (.successor .zero)))))))

private def rawSubtract : PureFunction (.product type type) type := rawBody.toFunction

set_option backward.isDefEq.respectTransparency.types false in
private theorem rawSubtract_scan (lhs rhs : Checked type) :
    rawSubtract.meaning (.pair lhs rhs) =
      fromDigits (scanIterate (depth lhs + depth rhs) ⟨lhs, rhs, false, []⟩).digits.reverse := by
  simp only [rawSubtract, toFunction_meaning, rawBody, second_value, natFold_value,
    call_value, first_value, ref_value, pair_value, literal_value,
    Environment.cons, Checked.parts_pair, bitDepth_spec, Checked.asNat_nat]
  erw [natLoop_call_value, natLoop_call_value]
  erw [show Checked.pair lhs (Checked.pair rhs
      (Checked.pair (boolean false) (sequence []))) =
      encodeScan ⟨lhs, rhs, false, []⟩ from rfl,
    scanIterate_encoded, scanIterate_encoded, scanIterate_add]
  exact assemble_spec _

private theorem rawSubtract_value (lhs rhs : Checked type) (ordered : value rhs ≤ value lhs) :
    value (rawSubtract.meaning (.pair lhs rhs)) = value lhs - value rhs := by
  rw [rawSubtract_scan, scanIterate_digits]
  simp only [List.reverse_nil, List.nil_append]
  exact differenceDigits_value (depth lhs + depth rhs) lhs rhs false
    (by omega) (by omega) (by simpa [bitValue, Binary.bitValue] using ordered)

/-- Unbounded truncated subtraction. Underflow returns zero; the accepted branch
    scans both bit depths, including each implicit terminal one, and normalizes
    all leading zero bits through the shared canonical constructor. -/
def subtractBody : PureTerm [.product type type] type :=
  cases (call BinaryNatural.lessEqual (pair (second (ref .zero)) (first (ref .zero))))
    (call rawSubtract (ref (.successor .zero)))
    (literal zero)

def subtract : PureFunction (.product type type) type := subtractBody.toFunction

set_option backward.isDefEq.respectTransparency.types false in
set_option backward.isDefEq.respectTransparency false in
/-- Universal semantics for arbitrary typed canonical inputs. -/
theorem subtract_checked (lhs rhs : Checked type) :
    subtract.meaning (.pair lhs rhs) = encode (value lhs - value rhs) := by
  by_cases ordered : value rhs ≤ value lhs
  · have comparison : BinaryNatural.lessEqual.meaning (.pair rhs lhs) = boolean true := by
      simp only [BinaryNatural.lessEqual_checked, ordered, decide_true]
    have branch : subtract.meaning (.pair lhs rhs) = rawSubtract.meaning (.pair lhs rhs) := by
      simp only [subtract, toFunction_meaning, subtractBody, cases_value, call_value,
        pair_value, first_value, second_value, ref_value, Environment.cons,
        Checked.parts_pair, comparison] <;> rfl
    rw [branch]
    apply value_injective
    rw [rawSubtract_value lhs rhs ordered, value_encode]
  · have comparison : BinaryNatural.lessEqual.meaning (.pair rhs lhs) = boolean false := by
      simp only [BinaryNatural.lessEqual_checked, ordered, decide_false]
    have branch : subtract.meaning (.pair lhs rhs) = zero := by
      simp only [subtract, toFunction_meaning, subtractBody, cases_value, call_value,
        pair_value, first_value, second_value, ref_value, Environment.cons,
        Checked.parts_pair, comparison] <;> rfl
    rw [branch]
    apply value_injective
    rw [value_zero, value_encode]
    omega

theorem subtract_spec (m n : Nat) :
    subtract.meaning (.pair (encode m) (encode n)) = encode (m - n) := by
  rw [subtract_checked, value_encode, value_encode]

private theorem pair_eta (input : Checked (.product a b)) :
    Checked.pair input.parts.1 input.parts.2 = input := by
  obtain ⟨raw, typed⟩ := input
  cases typed
  rfl

theorem subtract_checked_input (input : Checked (.product type type)) :
    subtract.meaning input = encode (value input.parts.1 - value input.parts.2) := by
  simpa only [pair_eta] using subtract_checked input.parts.1 input.parts.2

theorem subtract_zero_right (lhs : Checked type) :
    subtract.meaning (.pair lhs zero) = lhs := by
  rw [subtract_checked, value_zero, Nat.sub_zero, encode_value]

theorem subtract_zero_left (rhs : Checked type) :
    subtract.meaning (.pair zero rhs) = zero := by
  rw [subtract_checked, value_zero, Nat.zero_sub]
  rfl

theorem subtract_self (n : Checked type) : subtract.meaning (.pair n n) = zero := by
  rw [subtract_checked, Nat.sub_self]
  rfl

theorem subtract_underflow (lhs rhs : Checked type) (underflow : value lhs < value rhs) :
    subtract.meaning (.pair lhs rhs) = zero := by
  rw [subtract_checked, Nat.sub_eq_zero_of_le (by omega)]
  rfl

theorem subtract_meaning_exact (input : Checked (.product type type)) :
    subtract.meaning input = (subtractBody.run (Environment.empty.cons input)).value := rfl

theorem subtract_steps_exact (input : Checked (.product type type)) :
    subtract.steps input = (subtractBody.run (Environment.empty.cons input)).steps := rfl

theorem subtract_cells_exact (input : Checked (.product type type)) :
    subtract.cells input = (subtractBody.run (Environment.empty.cons input)).cells := rfl

theorem subtract_reaches (input : Checked (.product type type)) (world : World [] .unit) :
    Reaches (.evaluate subtract.code (Environment.empty.cons input) .done) world
      (.returning (encode (value input.parts.1 - value input.parts.2)) .done) world
      (subtract.steps input) (subtract.cells input) := by
  rw [← subtract_checked_input]
  exact subtract.correct input world

theorem subtract_executes (input : Checked (.product type type)) (world : World [] .unit) :
    evaluate (subtract.steps input + extraSteps) (subtract.cells input + extraCells)
      subtract.code (Environment.empty.cons input) world =
      .success (encode (value input.parts.1 - value input.parts.2)) world extraSteps extraCells := by
  rw [← subtract_checked_input]
  exact (subtract.correct input world).execute

def definition : Module.Definition (PureFunction (.product type type) type) :=
  ⟨⟨"binary-natural.subtract", 1⟩, subtract⟩

def specification : Module.Specification (PureFunction (.product type type) type) :=
  ⟨⟨"binary-natural.subtract-exact", 1⟩, fun function => ∀ input,
    function.meaning input = encode (value input.parts.1 - value input.parts.2)⟩

theorem certificate : Module.Certificate True specification definition :=
  ⟨fun _ => subtract_checked_input⟩

def client := Module.importDefinition definition specification certificate True.intro

theorem client_spec (input : Checked (.product type type)) :
    client.val.meaning input = encode (value input.parts.1 - value input.parts.2) :=
  client.property.2 input

theorem client_executes (input : Checked (.product type type)) (world : World [] .unit) :
    evaluate (client.val.steps input + extraSteps) (client.val.cells input + extraCells)
      client.val.code (Environment.empty.cons input) world =
      .success (encode (value input.parts.1 - value input.parts.2)) world extraSteps extraCells := by
  rw [← client_spec]
  exact (client.val.correct input world).execute

end Ral.Library.BinaryNaturalSubtract
