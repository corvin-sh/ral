import Ral.BinaryNaturalData
import Ral.BinaryWord
import Ral.LibraryEquality
import Ral.Module

namespace Ral.Library.BinaryNatural

open PureTerm

/- The positive representation is definitionally the existing list-of-bits
   recursive type. Its empty list denotes one, not zero. All recursion below
   uses P0 fold/natFold; no arithmetic operation is added to the machine. -/
private def digits : Positive → List (Checked .boolean)
  | .one => []
  | .bit digit tail => boolean digit :: digits tail

private theorem sequence_digits (p : Positive) :
    sequence (digits p) = encodePositive p := by
  induction p with
  | one => rfl
  | bit digit tail ih =>
    change positiveBit digit (sequence (digits tail)) = positiveBit digit (encodePositive tail)
    rw [ih]

private theorem digits_depth (p : Positive) : (digits p).length + 1 = positiveDepth p := by
  induction p with
  | one => rfl
  | bit digit tail ih => simp only [digits, List.length_cons, positiveDepth]; omega

/-- Mathematical carry model; recursion follows the bit spine. -/
def positiveSuccessor : Positive → Positive
  | .one => .bit false .one
  | .bit false tail => .bit true tail
  | .bit true tail => .bit false (positiveSuccessor tail)

theorem positiveSuccessor_value (p : Positive) :
    positiveValue (positiveSuccessor p) = positiveValue p + 1 := by
  induction p with
  | one => rfl
  | bit digit tail ih =>
    cases digit <;>
      simp only [positiveSuccessor, positiveValue, bitValue, Binary.bitValue,
        Bool.false_eq_true, ↓reduceIte] <;> omega

private def bitTerm (digit : PureTerm context .boolean)
    (tail : PureTerm context positiveType) : PureTerm context positiveType :=
  roll (right (pair digit tail))

private def successorPairType : Ty := .product positiveType positiveType

/-- Reconstruct the original suffix alongside its increment. This lets a zero
    low bit reuse the unchanged suffix, without restarting a recursive call. -/
private def successorStep :
    PureFunction (.product .boolean successorPairType) successorPairType :=
  (pair
    (bitTerm (first (ref .zero)) (first (second (ref .zero))))
    (cases (first (ref .zero))
      (bitTerm (literal (boolean false)) (second (second (ref (.successor .zero)))))
      (bitTerm (literal (boolean true)) (first (second (ref (.successor .zero))))))).toFunction

private theorem successorStep_spec (digit : Bool) (tail : Positive) :
    successorStep.meaning (.pair (boolean digit)
      (.pair (encodePositive tail) (encodePositive (positiveSuccessor tail)))) =
    .pair (encodePositive (.bit digit tail))
      (encodePositive (positiveSuccessor (.bit digit tail))) := by
  cases digit <;> rfl

private def successorFoldBody (context : List Ty) :
    PureTerm (.sum .unit (.product .boolean successorPairType) :: context) successorPairType :=
  cases (ref .zero)
    (literal (.pair positiveOne (positiveBit false positiveOne)))
    (call successorStep (ref .zero))

private theorem successor_loop (env : Environment context) (p : Positive) :
    (sequenceFoldRun (successorFoldBody context) env (digits p)).value =
      .pair (encodePositive p) (encodePositive (positiveSuccessor p)) := by
  induction p with
  | one => rfl
  | bit digit tail ih =>
    change successorStep.meaning (.pair (boolean digit)
      (sequenceFoldRun (successorFoldBody context) env (digits tail)).value) = _
    rw [ih]
    exact successorStep_spec digit tail

/-- A single structural fold over the binary representation, with exact P0 costs. -/
def positiveSuccessorFunction : PureFunction positiveType positiveType :=
  (second (sequenceFold (ref .zero) (successorFoldBody [positiveType]))).toFunction

theorem positiveSuccessorFunction_spec (p : Positive) :
    positiveSuccessorFunction.meaning (encodePositive p) =
      encodePositive (positiveSuccessor p) := by
  change (sequenceFoldRun (successorFoldBody [positiveType])
    (Environment.empty.cons (encodePositive p))
    (sequenceValues (encodePositive p))).value.parts.2 = _
  rw [← sequence_digits p, sequenceValues_sequence, successor_loop]
  rfl

/-- Unbounded binary successor; no conversion to a unary magnitude occurs. -/
def successor : PureFunction type type :=
  (cases (ref .zero) (literal one)
    (right (call positiveSuccessorFunction (ref .zero)))).toFunction

theorem successor_zero : successor.meaning zero = one := rfl

theorem successor_positive (p : Positive) :
    successor.meaning (positive (encodePositive p)) =
      positive (encodePositive (positiveSuccessor p)) := by
  change positive (positiveSuccessorFunction.meaning (encodePositive p)) = _
  rw [positiveSuccessorFunction_spec]

theorem successor_value (n : Checked type) :
    value (successor.meaning n) = value n + 1 := by
  rcases natural_cases n with h | ⟨p, h⟩
  · subst n; rfl
  · subst n
    rw [← encodePositive_decodePositive p, successor_positive]
    simp only [value_positive, decodePositive_encodePositive, positiveSuccessor_value]

theorem successor_checked (n : Checked type) :
    successor.meaning n = encode (value n + 1) := by
  apply value_injective
  rw [successor_value, value_encode]

theorem successor_spec (n : Nat) : successor.meaning (encode n) = encode (n + 1) := by
  rw [successor_checked, value_encode]

theorem successor_no_carry (tail : Positive) :
    successor.meaning (positive (encodePositive (.bit false tail))) =
      positive (encodePositive (.bit true tail)) :=
  successor_positive (.bit false tail)

theorem successor_carry (tail : Positive) :
    successor.meaning (positive (encodePositive (.bit true tail))) =
      positive (encodePositive (.bit false (positiveSuccessor tail))) :=
  successor_positive (.bit true tail)

theorem successor_roundtrip (n : Checked type) :
    encode (value (successor.meaning n)) = successor.meaning n :=
  encode_value _

theorem successor_ne_zero (n : Checked type) : successor.meaning n ≠ zero := by
  intro h
  have law := successor_value n
  rw [h, value_zero] at law
  omega

theorem successor_injective {m n : Checked type}
    (equal : successor.meaning m = successor.meaning n) : m = n := by
  apply value_injective
  have h := congrArg value equal
  rw [successor_value, successor_value] at h
  omega

/-- Only the bit depth is represented in P0 Nat. The comparison loop is bounded
    by the sum of the two bit depths, never by either represented magnitude. -/
def bitDepth : PureFunction type .nat :=
  (cases (ref .zero) (literal (.nat 0))
    (PureTerm.successor (call (Library.length .boolean) (ref .zero)))).toFunction

theorem bitDepth_spec (n : Checked type) : bitDepth.meaning n = .nat (depth n) := by
  rcases natural_cases n with h | ⟨p, h⟩
  · subst n; rfl
  · subst n
    rw [← encodePositive_decodePositive p]
    have lengthLaw := Library.length_spec (digits (decodePositive p))
    rw [sequence_digits] at lengthLaw
    change Checked.nat (((Library.length .boolean).meaning
      (encodePositive (decodePositive p))).asNat + 1) = _
    rw [lengthLaw]
    simp only [Checked.asNat_nat, depth_positive, decodePositive_encodePositive,
      digits_depth]

def lowBit (n : Checked type) : Bool :=
  match n.branch with
  | .inl _ => false
  | .inr p => match decodePositive p with
    | .one => true
    | .bit digit _ => digit

def half (n : Checked type) : Checked type :=
  match n.branch with
  | .inl _ => zero
  | .inr p => match decodePositive p with
    | .one => zero
    | .bit _ tail => positive (encodePositive tail)

/-- Constant-depth P0 destructor, including the terminal leading one. -/
def splitBit : PureFunction type (.product .boolean type) :=
  (cases (ref .zero) (literal (.pair (boolean false) zero))
    (cases (unroll (ref .zero)) (literal (.pair (boolean true) zero))
      (pair (first (ref .zero)) (right (second (ref .zero)))))).toFunction

theorem splitBit_spec (n : Checked type) :
    splitBit.meaning n = .pair (boolean (lowBit n)) (half n) := by
  rcases natural_cases n with h | ⟨p, h⟩
  · subst n; rfl
  · subst n
    rcases positive_cases p with h | ⟨digit, tail, h⟩
    · subst p; rfl
    · subst p
      simp only [lowBit, half, positive_branch, decodePositive_positiveBit,
        encodePositive_decodePositive]
      rfl

theorem value_half (n : Checked type) :
    value n = 2 * value (half n) + bitValue (lowBit n) := by
  rcases natural_cases n with h | ⟨p, h⟩
  · subst n; rfl
  · subst n
    rcases positive_cases p with h | ⟨digit, tail, h⟩
    · subst p; rfl
    · subst p
      simp only [lowBit, half, positive_branch, decodePositive_positiveBit,
        encodePositive_decodePositive, value_positiveBit]

theorem depth_half (n : Checked type) : depth (half n) = depth n - 1 := by
  rcases natural_cases n with h | ⟨p, h⟩
  · subst n; rfl
  · subst n
    rcases positive_cases p with h | ⟨digit, tail, h⟩
    · subst p; rfl
    · subst p
      simp only [half, positive_branch, decodePositive_positiveBit,
        encodePositive_decodePositive, depth_positiveBit, Nat.add_sub_cancel]

private theorem pair_eta (input : Checked (.product a b)) :
    Checked.pair input.parts.1 input.parts.2 = input := by
  obtain ⟨raw, typed⟩ := input
  cases typed
  rfl

/-- Canonical binary construction, including normalization of a leading zero. -/
def bitFunction : PureFunction (.product .boolean type) type :=
  (cases (second (ref .zero))
    (cases (first (ref (.successor .zero))) (literal one) (literal zero))
    (right (roll (right
      (pair (first (ref (.successor .zero))) (ref .zero)))))).toFunction

theorem bitFunction_spec (digit : Bool) (tail : Checked type) :
    bitFunction.meaning (.pair (boolean digit) tail) = bit digit tail := by
  rcases natural_cases tail with h | ⟨p, h⟩
  · subst tail; cases digit <;> rfl
  · subst tail; cases digit <;> rfl

theorem bitFunction_checked (input : Checked (.product .boolean type)) :
    bitFunction.meaning input = bit (Binary.decodeBit input.parts.1) input.parts.2 := by
  simpa only [Binary.boolean_decodeBit, pair_eta] using
    bitFunction_spec (Binary.decodeBit input.parts.1) input.parts.2

private theorem value_of_depth_zero (n : Checked type) (h : depth n = 0) : value n = 0 := by
  rcases natural_cases n with hz | ⟨p, hp⟩
  · subst n; rfl
  · subst n
    have positive := positiveDepth_pos (decodePositive p)
    change positiveDepth (decodePositive p) = 0 at h
    omega

private def scanType : Ty := .product type (.product type .boolean)

private structure Scan where
  lhs : Checked type
  rhs : Checked type
  flag : Bool

private def encodeScan (s : Scan) : Checked scanType :=
  .pair s.lhs (.pair s.rhs (boolean s.flag))

private def nextFlag (a b flag : Bool) : Bool := if a = b then flag else b

private def flagStep : PureFunction (.product .boolean (.product .boolean .boolean)) .boolean :=
  (cases (first (ref .zero))
    (call (Binary.boolBinary (fun b flag => boolean (nextFlag true b flag)))
      (second (ref (.successor .zero))))
    (call (Binary.boolBinary (fun b flag => boolean (nextFlag false b flag)))
      (second (ref (.successor .zero))))).toFunction

private theorem flagStep_spec (a b flag : Bool) :
    flagStep.meaning (.pair (boolean a) (.pair (boolean b) (boolean flag))) =
      boolean (nextFlag a b flag) := by
  cases a <;> cases b <;> cases flag <;> rfl

private def scanNext (s : Scan) : Scan :=
  ⟨half s.lhs, half s.rhs, nextFlag (lowBit s.lhs) (lowBit s.rhs) s.flag⟩

/-- Compare low bits, then discard them. A differing higher bit overwrites the
    previous comparison; equal higher bits retain it. Zero is padded by zero. -/
private def scanStep : PureFunction scanType scanType :=
  (bind (call splitBit (first (ref .zero)))
    (bind (call splitBit (first (second (ref (.successor .zero)))))
      (pair (second (ref (.successor .zero)))
        (pair (second (ref .zero))
          (call flagStep
            (pair (first (ref (.successor .zero)))
              (pair (first (ref .zero))
                (second (second (ref (.successor (.successor .zero)))))))))))).toFunction

private theorem scanStep_spec (s : Scan) :
    scanStep.meaning (encodeScan s) = encodeScan (scanNext s) := by
  simp only [scanStep, toFunction_meaning, bind_value, call_value, first_value,
    second_value, ref_value, pair_value, Environment.cons, encodeScan,
    Checked.parts_pair, splitBit_spec, flagStep_spec]
  rfl

private def scanIterate : Nat → Scan → Scan
  | 0, s => s
  | count + 1, s => scanIterate count (scanNext s)

private theorem scanIterate_encoded (count : Nat) (s : Scan) :
    repeatValue scanStep.meaning count (encodeScan s) = encodeScan (scanIterate count s) := by
  induction count generalizing s with
  | zero => rfl
  | succ count ih =>
    simp only [repeatValue, scanStep_spec, scanIterate, ih]

private theorem scanIterate_add (m n : Nat) (s : Scan) :
    scanIterate n (scanIterate m s) = scanIterate (m + n) s := by
  induction m generalizing s with
  | zero => simp only [scanIterate, Nat.zero_add]
  | succ m ih =>
    simpa only [Nat.succ_add, scanIterate] using ih (scanNext s)

private def scanOrdered (s : Scan) : Prop :=
  value s.lhs < value s.rhs ∨ (value s.lhs = value s.rhs ∧ s.flag = true)

private theorem scanNext_ordered (s : Scan) : scanOrdered (scanNext s) ↔ scanOrdered s := by
  have leftValue := value_half s.lhs
  have rightValue := value_half s.rhs
  dsimp only [scanOrdered, scanNext]
  cases hl : lowBit s.lhs <;> cases hr : lowBit s.rhs <;> cases hf : s.flag <;>
    simp_all [nextFlag, bitValue, Binary.bitValue] <;> omega

private theorem scanIterate_ordered (count : Nat) (s : Scan) :
    scanOrdered (scanIterate count s) ↔ scanOrdered s := by
  induction count generalizing s with
  | zero => rfl
  | succ count ih =>
    exact (ih (scanNext s)).trans (scanNext_ordered s)

private theorem scanIterate_depth (count : Nat) (s : Scan) :
    depth (scanIterate count s).lhs = depth s.lhs - count ∧
    depth (scanIterate count s).rhs = depth s.rhs - count := by
  induction count generalizing s with
  | zero => exact ⟨rfl, rfl⟩
  | succ count ih =>
    have h := ih (scanNext s)
    simp only [scanNext, depth_half] at h
    constructor <;> simp only [scanIterate, scanNext] <;> omega

/-- Two bit-depth-bounded scans. Both loop counts are computed structurally
    from the input spines; the program is finite and independent of magnitudes. -/
def lessEqual : PureFunction (.product type type) .boolean :=
  (second (second
    (natFold (call bitDepth (second (ref .zero)))
      (natFold (call bitDepth (first (ref .zero)))
        (pair (first (ref .zero))
          (pair (second (ref .zero)) (literal (boolean true))))
        (call scanStep (ref (.successor .zero))))
      (call scanStep (ref (.successor .zero)))))).toFunction

set_option backward.isDefEq.respectTransparency.types false in
private theorem lessEqual_scan (lhs rhs : Checked type) :
    lessEqual.meaning (.pair lhs rhs) =
      boolean (scanIterate (depth lhs + depth rhs) ⟨lhs, rhs, true⟩).flag := by
  simp only [lessEqual, toFunction_meaning, second_value, natFold_value,
    call_value, first_value, ref_value, pair_value, literal_value,
    Environment.cons, Checked.parts_pair, bitDepth_spec, Checked.asNat_nat]
  erw [natLoop_call_value, natLoop_call_value]
  erw [show Checked.pair lhs (Checked.pair rhs (boolean true)) =
      encodeScan ⟨lhs, rhs, true⟩ from rfl,
    scanIterate_encoded, scanIterate_encoded, scanIterate_add]
  rfl

private theorem lessEqual_flag (lhs rhs : Checked type) :
    (scanIterate (depth lhs + depth rhs) ⟨lhs, rhs, true⟩).flag = true ↔
      value lhs ≤ value rhs := by
  let initial : Scan := ⟨lhs, rhs, true⟩
  let final := scanIterate (depth lhs + depth rhs) initial
  have bounds := scanIterate_depth (depth lhs + depth rhs) initial
  have hl : depth final.lhs = 0 := by dsimp [final, initial] at *; omega
  have hr : depth final.rhs = 0 := by dsimp [final, initial] at *; omega
  have vl := value_of_depth_zero final.lhs hl
  have vr := value_of_depth_zero final.rhs hr
  have invariant := scanIterate_ordered (depth lhs + depth rhs) initial
  change scanOrdered final ↔ scanOrdered initial at invariant
  simp [scanOrdered, vl, vr, initial] at invariant
  change final.flag = true ↔ value lhs ≤ value rhs
  constructor
  · intro h
    have ordered := invariant.mp h
    omega
  · intro h
    apply invariant.mpr
    omega

/-- Universal typed semantics, including every canonical arbitrary-size input. -/
theorem lessEqual_checked (lhs rhs : Checked type) :
    lessEqual.meaning (.pair lhs rhs) = boolean (decide (value lhs ≤ value rhs)) := by
  rw [lessEqual_scan]
  congr 1
  have law := lessEqual_flag lhs rhs
  cases h : (scanIterate (depth lhs + depth rhs) ⟨lhs, rhs, true⟩).flag
  · have notLe : ¬value lhs ≤ value rhs := by
      intro le
      have yes := law.mpr le
      simp_all
    simp only [notLe, decide_false]
  · have le : value lhs ≤ value rhs := law.mp (by simp_all)
    simp only [le, decide_true]

theorem lessEqual_spec (m n : Nat) :
    lessEqual.meaning (.pair (encode m) (encode n)) = boolean (decide (m ≤ n)) := by
  rw [lessEqual_checked, value_encode, value_encode]

theorem lessEqual_iff (m n : Nat) :
    Binary.decodeBit (lessEqual.meaning (.pair (encode m) (encode n))) = true ↔ m ≤ n := by
  rw [lessEqual_spec, Binary.decodeBit_boolean]
  simp only [decide_eq_true_eq]

theorem lessEqual_checked_iff (lhs rhs : Checked type) :
    Binary.decodeBit (lessEqual.meaning (.pair lhs rhs)) = true ↔
      value lhs ≤ value rhs := by
  rw [lessEqual_checked, Binary.decodeBit_boolean]
  simp only [decide_eq_true_eq]

theorem lessEqual_reflexive (n : Checked type) :
    lessEqual.meaning (.pair n n) = boolean true := by
  simp only [lessEqual_checked, Nat.le_refl, decide_true]

theorem lessEqual_zero_left (n : Checked type) :
    lessEqual.meaning (.pair zero n) = boolean true := by
  simp only [lessEqual_checked, value_zero, Nat.zero_le, decide_true]

theorem lessEqual_zero_right (n : Checked type) :
    lessEqual.meaning (.pair n zero) = boolean (decide (n = zero)) := by
  rw [lessEqual_checked, value_zero]
  simp only [Nat.le_zero, value_eq_zero]

theorem lessEqual_successor (n : Checked type) :
    lessEqual.meaning (.pair n (successor.meaning n)) = boolean true := by
  have h : value n ≤ value n + 1 := by omega
  simp only [lessEqual_checked, successor_value, h, decide_true]

theorem successor_not_lessEqual (n : Checked type) :
    lessEqual.meaning (.pair (successor.meaning n) n) = boolean false := by
  have h : ¬value n + 1 ≤ value n := by omega
  simp only [lessEqual_checked, successor_value, h, decide_false]

private def digitEquality : Equality .boolean where
  compare := Binary.boolBinary (fun a b => boolean (a == b))
  correct := by
    intro x y
    rw [← Binary.boolean_decodeBit x, ← Binary.boolean_decodeBit y]
    cases Binary.decodeBit x <;> cases Binary.decodeBit y <;> rfl

/-- Canonical representation equality compares bit spines once. -/
def equal : PureFunction (.product type type) .boolean :=
  (cases (first (ref .zero))
    (cases (second (ref (.successor .zero)))
      (literal (boolean true)) (literal (boolean false)))
    (cases (second (ref (.successor .zero)))
      (literal (boolean false))
      (call (sequenceEquality digitEquality).compare
        (pair (ref (.successor .zero)) (ref .zero))))).toFunction

set_option backward.isDefEq.respectTransparency.types false in
set_option backward.isDefEq.respectTransparency false in
theorem equal_checked (lhs rhs : Checked type) :
    equal.meaning (.pair lhs rhs) = boolean (decide (lhs = rhs)) := by
  rcases natural_cases lhs with hl | ⟨left, hl⟩ <;>
    rcases natural_cases rhs with hr | ⟨right, hr⟩ <;> subst lhs <;> subst rhs
  · rfl
  · rfl
  · rfl
  · simp only [equal, toFunction_meaning, cases_value, first_value, second_value,
      ref_value, call_value, pair_value, Environment.cons, Checked.parts_pair,
      type, positiveType, Ty.list, positive, Checked.branch_right]
    erw [(sequenceEquality digitEquality).correct]
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, positive, Checked.right, Subtype.mk.injEq, Value.right.injEq]
    exact Subtype.ext_iff

theorem equal_values (lhs rhs : Checked type) :
    equal.meaning (.pair lhs rhs) = boolean (value lhs == value rhs) := by
  rw [equal_checked]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, beq_iff_eq]
  exact ⟨congrArg value, value_injective⟩

def equality : Equality type := ⟨equal, equal_checked⟩

private def binaryLengthBody (item : Ty) (context : List Ty) :
    PureTerm (.sum .unit (.product item type) :: context) type :=
  cases (ref .zero) (literal zero) (call successor (second (ref .zero)))

private theorem binaryLength_loop (env : Environment context) (values : List (Checked item)) :
    (sequenceFoldRun (binaryLengthBody item context) env values).value =
      encode values.length := by
  induction values with
  | nil => rfl
  | cons head tail ih =>
    change successor.meaning
      (sequenceFoldRun (binaryLengthBody item context) env tail).value = _
    rw [ih, successor_spec]
    rfl

/-- Count a list directly into binary, without a magnitude-indexed conversion. -/
def length (item : Ty) : PureFunction (.list item) type :=
  (sequenceFold (ref .zero) (binaryLengthBody item [.list item])).toFunction

theorem length_spec (values : List (Checked item)) :
    (length item).meaning (sequence values) = encode values.length := by
  change (sequenceFoldRun (binaryLengthBody item [.list item])
    (Environment.empty.cons (sequence values)) (sequenceValues (sequence values))).value = _
  rw [sequenceValues_sequence]
  exact binaryLength_loop _ _

theorem length_checked (input : Checked (.list item)) :
    (length item).meaning input = encode (sequenceValues input).length := by
  simpa only [sequence_sequenceValues] using length_spec (sequenceValues input)

/-- Exact CEK paths are inherited from the P0 constructions, not from a
    separate interpreter or a host-arithmetic correctness assumption. -/
theorem successor_reaches (n : Checked type) (world : World [] .unit) :
    Reaches (.evaluate successor.code (Environment.empty.cons n) .done) world
      (.returning (encode (value n + 1)) .done) world
      (successor.steps n) (successor.cells n) := by
  rw [← successor_checked]
  exact successor.correct n world

theorem lessEqual_reaches (lhs rhs : Checked type) (world : World [] .unit) :
    Reaches (.evaluate lessEqual.code (Environment.empty.cons (.pair lhs rhs)) .done) world
      (.returning (boolean (decide (value lhs ≤ value rhs))) .done) world
      (lessEqual.steps (.pair lhs rhs)) (lessEqual.cells (.pair lhs rhs)) := by
  rw [← lessEqual_checked]
  exact lessEqual.correct (.pair lhs rhs) world

theorem successor_executes (n : Checked type) (world : World [] .unit) :
    evaluate (successor.steps n + extraSteps) (successor.cells n + extraCells)
      successor.code (Environment.empty.cons n) world =
      .success (encode (value n + 1)) world extraSteps extraCells :=
  (successor_reaches n world).execute

theorem lessEqual_executes (lhs rhs : Checked type) (world : World [] .unit) :
    evaluate (lessEqual.steps (.pair lhs rhs) + extraSteps)
      (lessEqual.cells (.pair lhs rhs) + extraCells)
      lessEqual.code (Environment.empty.cons (.pair lhs rhs)) world =
      .success (boolean (decide (value lhs ≤ value rhs))) world extraSteps extraCells :=
  (lessEqual_reaches lhs rhs world).execute

def successorDefinition : Module.Definition (PureFunction type type) :=
  ⟨⟨"binary-natural.successor", 1⟩, successor⟩

def successorSpecification : Module.Specification (PureFunction type type) :=
  ⟨⟨"binary-natural.successor-exact", 1⟩, fun function => ∀ n,
    function.meaning n = encode (value n + 1)⟩

theorem successorCertificate :
    Module.Certificate True successorSpecification successorDefinition :=
  ⟨fun _ => successor_checked⟩

def successorClient := Module.importDefinition successorDefinition successorSpecification
  successorCertificate True.intro

theorem successorClient_spec (n : Checked type) :
    successorClient.val.meaning n = encode (value n + 1) :=
  successorClient.property.2 n

def lessEqualDefinition : Module.Definition (PureFunction (.product type type) .boolean) :=
  ⟨⟨"binary-natural.less-equal", 1⟩, lessEqual⟩

def lessEqualSpecification : Module.Specification (PureFunction (.product type type) .boolean) :=
  ⟨⟨"binary-natural.less-equal-exact", 1⟩, fun function => ∀ input,
    function.meaning input = boolean (decide (value input.parts.1 ≤ value input.parts.2))⟩

theorem lessEqual_checked_input (input : Checked (.product type type)) :
    lessEqual.meaning input = boolean (decide (value input.parts.1 ≤ value input.parts.2)) := by
  simpa only [pair_eta] using lessEqual_checked input.parts.1 input.parts.2

theorem lessEqualCertificate :
    Module.Certificate True lessEqualSpecification lessEqualDefinition :=
  ⟨fun _ => lessEqual_checked_input⟩

def lessEqualClient := Module.importDefinition lessEqualDefinition lessEqualSpecification
  lessEqualCertificate True.intro

theorem lessEqualClient_spec (input : Checked (.product type type)) :
    lessEqualClient.val.meaning input =
      boolean (decide (value input.parts.1 ≤ value input.parts.2)) :=
  lessEqualClient.property.2 input

theorem successorClient_executes (n : Checked type) (world : World [] .unit) :
    evaluate (successorClient.val.steps n + extraSteps)
      (successorClient.val.cells n + extraCells)
      successorClient.val.code (Environment.empty.cons n) world =
      .success (encode (value n + 1)) world extraSteps extraCells := by
  rw [← successorClient_spec]
  exact (successorClient.val.correct n world).execute

theorem lessEqualClient_executes (input : Checked (.product type type))
    (world : World [] .unit) :
    evaluate (lessEqualClient.val.steps input + extraSteps)
      (lessEqualClient.val.cells input + extraCells)
      lessEqualClient.val.code (Environment.empty.cons input) world =
      .success (boolean (decide (value input.parts.1 ≤ value input.parts.2)))
        world extraSteps extraCells := by
  rw [← lessEqualClient_spec]
  exact (lessEqualClient.val.correct input world).execute

end Ral.Library.BinaryNatural
