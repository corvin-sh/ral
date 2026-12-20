import Ral.BinaryNatural
import Ral.SequenceTraversal

namespace Ral.Library.BinaryNaturalAdd

open PureTerm BinaryNatural

/- The scan consumes low bits, including each implicit leading one, and saves
   sum bits in reverse order. A final structural reversal/fold reconstructs the
   canonical result. All Nat iteration counts are input bit depths. -/
private def scanType : Ty :=
  .product type (.product type (.product .boolean (.list .boolean)))

private structure Scan where
  lhs : Checked type
  rhs : Checked type
  carry : Bool
  bits : List Bool

private def encodeScan (s : Scan) : Checked scanType :=
  .pair s.lhs (.pair s.rhs (.pair (boolean s.carry) (sequence (s.bits.map boolean))))

private def scanNext (s : Scan) : Scan :=
  let digit := Binary.fullBit (lowBit s.lhs) (lowBit s.rhs) s.carry
  ⟨half s.lhs, half s.rhs, digit.1, digit.2 :: s.bits⟩

private def scanStep : PureFunction scanType scanType :=
  (bind (call splitBit (first (ref .zero)))
    (bind (call splitBit (first (second (ref (.successor .zero)))))
      (bind (call Binary.fullAdder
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
  rw [show Checked.pair (boolean (lowBit s.rhs)) (boolean s.carry) =
    Binary.encodePair (lowBit s.rhs, s.carry) from rfl,
    Binary.fullAdder_spec]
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
  | succ m ih =>
    simpa only [Nat.succ_add, scanIterate] using ih (scanNext s)

private theorem scanIterate_depth (count : Nat) (s : Scan) :
    depth (scanIterate count s).lhs = depth s.lhs - count ∧
    depth (scanIterate count s).rhs = depth s.rhs - count := by
  induction count generalizing s with
  | zero => exact ⟨rfl, rfl⟩
  | succ count ih =>
    have h := ih (scanNext s)
    simp only [scanNext, depth_half] at h
    constructor <;> simp only [scanIterate, scanNext] <;> omega

private theorem value_of_depth_zero (n : Checked type) (h : depth n = 0) :
    value n = 0 := by
  rcases natural_cases n with hz | ⟨p, hp⟩
  · subst n; rfl
  · subst n
    have positive := positiveDepth_pos (decodePositive p)
    change positiveDepth (decodePositive p) = 0 at h
    omega

/-- Restore a most-significant-first stack onto its higher suffix. -/
private def attach : List Bool → Checked type → Checked type
  | [], tail => tail
  | digit :: rest, tail => attach rest (bit digit tail)

private def residual (s : Scan) : Checked type :=
  encode (value s.lhs + value s.rhs + bitValue s.carry)

private theorem scanNext_residual (s : Scan) :
    bit (Binary.fullBit (lowBit s.lhs) (lowBit s.rhs) s.carry).2
      (residual (scanNext s)) = residual s := by
  apply value_injective
  have hl := value_half s.lhs
  have hr := value_half s.rhs
  have hc := Binary.fullBit_conservation (lowBit s.lhs) (lowBit s.rhs) s.carry
  simp only [value_bit, residual, value_encode, scanNext]
  change 2 * (value (half s.lhs) + value (half s.rhs) +
    Binary.bitValue (Binary.fullBit (lowBit s.lhs) (lowBit s.rhs) s.carry).1) +
      Binary.bitValue (Binary.fullBit (lowBit s.lhs) (lowBit s.rhs) s.carry).2 = _
  change value s.lhs = 2 * value (half s.lhs) + Binary.bitValue (lowBit s.lhs) at hl
  change value s.rhs = 2 * value (half s.rhs) + Binary.bitValue (lowBit s.rhs) at hr
  change _ = value s.lhs + value s.rhs + Binary.bitValue s.carry
  omega

private theorem scanNext_preserves (s : Scan) :
    attach (scanNext s).bits (residual (scanNext s)) = attach s.bits (residual s) := by
  change attach s.bits (bit (Binary.fullBit (lowBit s.lhs) (lowBit s.rhs) s.carry).2
    (residual (scanNext s))) = _
  rw [scanNext_residual]

private theorem scanIterate_preserves (count : Nat) (s : Scan) :
    attach (scanIterate count s).bits (residual (scanIterate count s)) =
      attach s.bits (residual s) := by
  induction count generalizing s with
  | zero => rfl
  | succ count ih => exact (ih (scanNext s)).trans (scanNext_preserves s)

private def restore : List Bool → Checked type → Checked type
  | [], tail => tail
  | digit :: rest, tail => bit digit (restore rest tail)

private theorem restore_append (xs ys : List Bool) (tail : Checked type) :
    restore (xs ++ ys) tail = restore xs (restore ys tail) := by
  induction xs with
  | nil => rfl
  | cons digit rest ih => simp only [List.cons_append, restore, ih]

private theorem restore_reverse (bits : List Bool) (tail : Checked type) :
    restore bits.reverse tail = attach bits tail := by
  induction bits generalizing tail with
  | nil => rfl
  | cons digit rest ih =>
    simp only [List.reverse_cons, restore_append, restore, attach, ih]

private def restoreBody (context : List Ty) :
    PureTerm (.sum .unit (.product .boolean type) :: context) type :=
  cases (ref .zero) (literal zero) (call bitFunction (ref .zero))

private theorem restore_loop (env : Environment context) (bits : List Bool) :
    (sequenceFoldRun (restoreBody context) env (bits.map boolean)).value =
      restore bits zero := by
  induction bits with
  | nil => rfl
  | cons digit rest ih =>
    change bitFunction.meaning (.pair (boolean digit)
      (sequenceFoldRun (restoreBody context) env (rest.map boolean)).value) = _
    rw [ih, bitFunction_spec]
    rfl

private def finishType : Ty := .product .boolean (.list .boolean)

/-- Include the final carry before reversal. Leading zero normalization is
    exclusively the shared canonical bit constructor's responsibility. -/
private def finish : PureFunction finishType type :=
  (sequenceFold
    (call (Traversal.reverseRows .boolean)
      (sequenceCons (first (ref .zero)) (second (ref .zero))))
    (restoreBody [finishType])).toFunction

private theorem finish_spec (carry : Bool) (bits : List Bool) :
    finish.meaning (.pair (boolean carry) (sequence (bits.map boolean))) =
      attach bits (bit carry zero) := by
  change (sequenceFoldRun (restoreBody [finishType])
    (Environment.empty.cons (.pair (boolean carry) (sequence (bits.map boolean))))
    (sequenceValues ((Traversal.reverseRows .boolean).meaning
      (sequence ((carry :: bits).map boolean))))).value = _
  erw [Traversal.reverseRows_spec, sequenceValues_sequence, ← List.map_reverse,
    restore_loop, restore_reverse]
  rfl

private def scan : PureFunction (.product type type) scanType :=
  (natFold (call bitDepth (second (ref .zero)))
    (natFold (call bitDepth (first (ref .zero)))
      (pair (first (ref .zero))
        (pair (second (ref .zero))
          (pair (literal (boolean false)) (literal (sequence [])))))
      (call scanStep (ref (.successor .zero))))
    (call scanStep (ref (.successor .zero)))).toFunction

set_option backward.isDefEq.respectTransparency.types false in
private theorem scan_spec (lhs rhs : Checked type) :
    scan.meaning (.pair lhs rhs) =
      encodeScan (scanIterate (depth lhs + depth rhs) ⟨lhs, rhs, false, []⟩) := by
  simp only [scan, toFunction_meaning, natFold_value, call_value, first_value,
    second_value, ref_value, pair_value, literal_value, Environment.cons,
    Checked.parts_pair, bitDepth_spec, Checked.asNat_nat]
  erw [natLoop_call_value, natLoop_call_value]
  erw [show Checked.pair lhs (Checked.pair rhs
      (Checked.pair (boolean false) (sequence []))) =
      encodeScan ⟨lhs, rhs, false, []⟩ from rfl,
    scanIterate_encoded, scanIterate_encoded, scanIterate_add]

/-- Arbitrary-precision binary addition with finite P0 syntax. Two depth-bounded
    scans handle unequal input lengths; the saved result bits are restored by
    structural list traversal. No magnitude is converted to P0 Nat. -/
def add : PureFunction (.product type type) type :=
  (call finish (second (second (call scan (ref .zero))))).toFunction

set_option backward.isDefEq.respectTransparency.types false in
set_option backward.isDefEq.respectTransparency false in
private theorem add_scan (lhs rhs : Checked type) :
    add.meaning (.pair lhs rhs) =
      let final := scanIterate (depth lhs + depth rhs) ⟨lhs, rhs, false, []⟩
      attach final.bits (bit final.carry zero) := by
  simp only [add, toFunction_meaning, call_value, second_value, ref_value,
    Environment.cons, scan_spec, encodeScan, Checked.parts_pair, finish_spec]

/-- Universal typed semantics, including zero, unequal lengths and final carry. -/
theorem add_checked (lhs rhs : Checked type) :
    add.meaning (.pair lhs rhs) = encode (value lhs + value rhs) := by
  let initial : Scan := ⟨lhs, rhs, false, []⟩
  let final := scanIterate (depth lhs + depth rhs) initial
  have bounds := scanIterate_depth (depth lhs + depth rhs) initial
  have hl : depth final.lhs = 0 := by dsimp [final, initial] at *; omega
  have hr : depth final.rhs = 0 := by dsimp [final, initial] at *; omega
  have vl := value_of_depth_zero final.lhs hl
  have vr := value_of_depth_zero final.rhs hr
  have terminal : residual final = bit final.carry zero := by
    apply value_injective
    simp only [residual, value_encode, vl, vr, value_bit, value_zero,
      Nat.zero_add, Nat.mul_zero]
  have invariant := scanIterate_preserves (depth lhs + depth rhs) initial
  change attach final.bits (residual final) = attach initial.bits (residual initial) at invariant
  rw [terminal] at invariant
  rw [add_scan]
  change attach final.bits (bit final.carry zero) = _
  exact invariant

 theorem add_spec (m n : Nat) :
    add.meaning (.pair (encode m) (encode n)) = encode (m + n) := by
  rw [add_checked, value_encode, value_encode]

 theorem add_value (lhs rhs : Checked type) :
    value (add.meaning (.pair lhs rhs)) = value lhs + value rhs := by
  rw [add_checked, value_encode]

 theorem add_zero_left (n : Checked type) : add.meaning (.pair zero n) = n := by
  simp only [add_checked, value_zero, Nat.zero_add, encode_value]

 theorem add_zero_right (n : Checked type) : add.meaning (.pair n zero) = n := by
  simp only [add_checked, value_zero, Nat.add_zero, encode_value]

 theorem add_one (n : Checked type) :
    add.meaning (.pair n one) = BinaryNatural.successor.meaning n := by
  rw [add_checked, value_one, successor_checked]

 theorem add_commutative (lhs rhs : Checked type) :
    add.meaning (.pair lhs rhs) = add.meaning (.pair rhs lhs) := by
  simp only [add_checked, Nat.add_comm]

private theorem pair_eta (input : Checked (.product a b)) :
    Checked.pair input.parts.1 input.parts.2 = input := by
  obtain ⟨raw, typed⟩ := input
  cases typed
  rfl

 theorem add_checked_input (input : Checked (.product type type)) :
    add.meaning input = encode (value input.parts.1 + value input.parts.2) := by
  simpa only [pair_eta] using add_checked input.parts.1 input.parts.2

/-- Exact CEK costs belong to the executable shared PureResult, not a separate
    arithmetic interpreter or an assumed cost formula. -/
theorem add_reaches (lhs rhs : Checked type) (world : World [] .unit) :
    Reaches (.evaluate add.code (Environment.empty.cons (.pair lhs rhs)) .done) world
      (.returning (encode (value lhs + value rhs)) .done) world
      (add.steps (.pair lhs rhs)) (add.cells (.pair lhs rhs)) := by
  rw [← add_checked]
  exact add.correct (.pair lhs rhs) world

 theorem add_executes (lhs rhs : Checked type) (world : World [] .unit) :
    evaluate (add.steps (.pair lhs rhs) + extraSteps)
      (add.cells (.pair lhs rhs) + extraCells)
      add.code (Environment.empty.cons (.pair lhs rhs)) world =
      .success (encode (value lhs + value rhs)) world extraSteps extraCells :=
  (add_reaches lhs rhs world).execute

 def addDefinition : Module.Definition (PureFunction (.product type type) type) :=
  ⟨⟨"binary-natural.add", 1⟩, add⟩

 def addSpecification : Module.Specification (PureFunction (.product type type) type) :=
  ⟨⟨"binary-natural.add-exact", 1⟩, fun function => ∀ input,
    function.meaning input = encode (value input.parts.1 + value input.parts.2)⟩

 theorem addCertificate : Module.Certificate True addSpecification addDefinition :=
  ⟨fun _ => add_checked_input⟩

 def addClient := Module.importDefinition addDefinition addSpecification
  addCertificate True.intro

 theorem addClient_spec (input : Checked (.product type type)) :
    addClient.val.meaning input = encode (value input.parts.1 + value input.parts.2) :=
  addClient.property.2 input

 theorem addClient_executes (input : Checked (.product type type)) (world : World [] .unit) :
    evaluate (addClient.val.steps input + extraSteps)
      (addClient.val.cells input + extraCells)
      addClient.val.code (Environment.empty.cons input) world =
      .success (encode (value input.parts.1 + value input.parts.2)) world extraSteps extraCells := by
  rw [← addClient_spec]
  exact (addClient.val.correct input world).execute

end Ral.Library.BinaryNaturalAdd
