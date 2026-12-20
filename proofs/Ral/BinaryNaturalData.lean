import Ral.BinaryWordData

namespace Ral.Library.BinaryNatural

/- Canonical, unbounded binary naturals assembled solely from the existing P0
   recursive types. The outer bit is least significant; the positive base is
   one, not zero. These are mathematical models and executable host encoders,
   not implementations or cost claims for P0 arithmetic. -/

def positiveType : Ty :=
  .mu (.sum (.constant .unit) (.product (.constant .boolean) .recursive))

def type : Ty := .sum .unit positiveType

inductive Positive where
  | one
  | bit (digit : Bool) (tail : Positive)
  deriving DecidableEq, Repr

def bitValue (digit : Bool) : Nat := Binary.bitValue digit

def positiveValue : Positive → Nat
  | .one => 1
  | .bit digit tail => 2 * positiveValue tail + bitValue digit

def positiveDepth : Positive → Nat
  | .one => 1
  | .bit _ tail => positiveDepth tail + 1

theorem positiveValue_pos (p : Positive) : 0 < positiveValue p := by
  induction p with
  | one => decide
  | bit digit tail ih => simp only [positiveValue]; omega

theorem positiveValue_injective {p q : Positive}
    (equal : positiveValue p = positiveValue q) : p = q := by
  induction p generalizing q with
  | one =>
    cases q with
    | one => rfl
    | bit digit tail =>
      have positive := positiveValue_pos tail
      simp only [positiveValue] at equal
      omega
  | bit digit tail ih =>
    cases q with
    | one =>
      have positive := positiveValue_pos tail
      simp only [positiveValue] at equal
      omega
    | bit other rest =>
      have digits : digit = other := by
        cases digit <;> cases other <;>
          simp only [positiveValue, bitValue, Binary.bitValue, Bool.false_eq_true,
            ↓reduceIte] at equal ⊢ <;> omega
      cases digits
      have tails : positiveValue tail = positiveValue rest := by
        simp only [positiveValue] at equal
        omega
      exact congrArg (Positive.bit digit) (ih tails)

def positiveOne : Checked positiveType := .roll (.left .unit)

def positiveBit (digit : Bool) (tail : Checked positiveType) : Checked positiveType :=
  .roll (.right (.pair (boolean digit) tail))

@[simp] theorem positiveOne_unroll :
    positiveOne.unroll = Checked.left (b := .product .boolean positiveType) .unit := rfl

@[simp] theorem positiveBit_unroll (digit : Bool) (tail : Checked positiveType) :
    (positiveBit digit tail).unroll = Checked.right (a := .unit) (.pair (boolean digit) tail) := rfl

def encodePositive : Positive → Checked positiveType
  | .one => positiveOne
  | .bit digit tail => positiveBit digit (encodePositive tail)

/-- Structural recursion on raw data; typing excludes every malformed branch. -/
def decodePositiveRaw : (raw : Value) → HasType raw positiveType → Positive
  | .roll (.left .unit), _ => .one
  | .roll (.right (.pair digit tail)), typed =>
    let digitTyped : HasType digit .boolean := by
      cases typed; rename_i h; cases h; rename_i h; cases h; assumption
    let tailTyped : HasType tail positiveType := by
      cases typed; rename_i h; cases h; rename_i h; cases h; assumption
    .bit (Binary.decodeBit ⟨digit, digitTyped⟩) (decodePositiveRaw tail tailTyped)

def decodePositive (p : Checked positiveType) : Positive :=
  decodePositiveRaw p.val p.property

@[simp] theorem decodePositive_positiveOne : decodePositive positiveOne = .one := rfl

@[simp] theorem decodePositive_positiveBit (digit : Bool) (tail : Checked positiveType) :
    decodePositive (positiveBit digit tail) = .bit digit (decodePositive tail) := by
  change Positive.bit (Binary.decodeBit (boolean digit)) (decodePositive tail) = _
  rw [Binary.decodeBit_boolean]

@[simp] theorem decodePositive_encodePositive (p : Positive) :
    decodePositive (encodePositive p) = p := by
  induction p with
  | one => rfl
  | bit digit tail ih =>
    change decodePositive (positiveBit digit (encodePositive tail)) = _
    rw [decodePositive_positiveBit, ih]

theorem encodePositive_decodePositiveRaw (raw : Value) (typed : HasType raw positiveType) :
    encodePositive (decodePositiveRaw raw typed) = (⟨raw, typed⟩ : Checked positiveType) := by
  match raw, typed with
  | .roll (.left .unit), .roll (.left .unit) => rfl
  | .roll (.right (.pair digit tail)), .roll (.right (.pair hd ht)) =>
    have digitValue := congrArg Subtype.val (Binary.boolean_decodeBit ⟨digit, hd⟩)
    have tailValue := congrArg Subtype.val (encodePositive_decodePositiveRaw tail ht)
    apply Subtype.ext
    change Value.roll (.right (.pair (boolean (Binary.decodeBit ⟨digit, hd⟩)).val
      (encodePositive (decodePositiveRaw tail ht)).val)) = _
    rw [digitValue, tailValue]
termination_by sizeOf raw

@[simp] theorem encodePositive_decodePositive (p : Checked positiveType) :
    encodePositive (decodePositive p) = p :=
  encodePositive_decodePositiveRaw p.val p.property

theorem encodePositive_injective {p q : Positive}
    (equal : encodePositive p = encodePositive q) : p = q := by
  simpa only [decodePositive_encodePositive] using congrArg decodePositive equal

/-- Every typed input has exactly the canonical positive constructor shape. -/
theorem positive_cases (p : Checked positiveType) :
    p = positiveOne ∨ ∃ digit tail, p = positiveBit digit tail := by
  have canonical := encodePositive_decodePositive p
  cases decoded : decodePositive p with
  | one =>
    left
    simpa only [decoded, encodePositive] using canonical.symm
  | bit digit tail =>
    right
    exact ⟨digit, encodePositive tail, by
      simpa only [decoded, encodePositive] using canonical.symm⟩

theorem positive_induction {motive : Checked positiveType → Prop}
    (base : motive positiveOne)
    (step : ∀ digit tail, motive tail → motive (positiveBit digit tail))
    (p : Checked positiveType) : motive p := by
  have model : ∀ q, motive (encodePositive q) := by
    intro q
    induction q with
    | one => exact base
    | bit digit tail ih => exact step digit (encodePositive tail) ih
  simpa only [encodePositive_decodePositive] using model (decodePositive p)

/-- Each recursive call halves the magnitude. Zero is sent to one here only to
    make the positive helper total; the natural encoder handles zero separately. -/
def positiveOfNat (n : Nat) : Positive :=
  if n ≤ 1 then .one
  else .bit (decide (n % 2 = 1)) (positiveOfNat (n / 2))
termination_by n
decreasing_by omega

theorem bitValue_parity (n : Nat) : bitValue (decide (n % 2 = 1)) = n % 2 := by
  have bound := Nat.mod_lt n (by decide : 0 < 2)
  by_cases odd : n % 2 = 1
  · simp [odd, bitValue, Binary.bitValue]
  · have even : n % 2 = 0 := by omega
    simp [even, bitValue, Binary.bitValue]

@[simp] theorem positiveOfNat_value (n : Nat) (positive : 0 < n) :
    positiveValue (positiveOfNat n) = n := by
  revert positive
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro positive
    rw [positiveOfNat]
    split
    · simp only [positiveValue]
      omega
    · rename_i large
      have smaller : n / 2 < n := by omega
      have halfPositive : 0 < n / 2 := by omega
      simp only [positiveValue, ih (n / 2) smaller halfPositive, bitValue_parity]
      omega

@[simp] theorem positiveOfNat_positiveValue (p : Positive) :
    positiveOfNat (positiveValue p) = p := by
  apply positiveValue_injective
  exact positiveOfNat_value _ (positiveValue_pos p)

def zero : Checked type := .left .unit

def positive (p : Checked positiveType) : Checked type := .right p

def one : Checked type := positive positiveOne

@[simp] theorem zero_branch : zero.branch = Sum.inl Checked.unit := rfl

@[simp] theorem positive_branch (p : Checked positiveType) :
    (positive p).branch = Sum.inr p := rfl

def value (n : Checked type) : Nat :=
  match n.branch with
  | .inl _ => 0
  | .inr p => positiveValue (decodePositive p)

def depth (n : Checked type) : Nat :=
  match n.branch with
  | .inl _ => 0
  | .inr p => positiveDepth (decodePositive p)

@[simp] theorem value_zero : value zero = 0 := rfl
@[simp] theorem value_one : value one = 1 := rfl
@[simp] theorem value_positive (p : Checked positiveType) :
    value (positive p) = positiveValue (decodePositive p) := rfl

@[simp] theorem depth_zero : depth zero = 0 := rfl
@[simp] theorem depth_one : depth one = 1 := rfl
@[simp] theorem depth_positive (p : Checked positiveType) :
    depth (positive p) = positiveDepth (decodePositive p) := rfl

@[simp] theorem value_positiveBit (digit : Bool) (tail : Checked positiveType) :
    value (positive (positiveBit digit tail)) =
      2 * value (positive tail) + bitValue digit := by
  simp only [value_positive, decodePositive_positiveBit, positiveValue]

@[simp] theorem depth_positiveBit (digit : Bool) (tail : Checked positiveType) :
    depth (positive (positiveBit digit tail)) = depth (positive tail) + 1 := by
  simp only [depth_positive, decodePositive_positiveBit, positiveDepth]

theorem natural_cases (n : Checked type) : n = zero ∨ ∃ p, n = positive p := by
  rcases n with ⟨raw, typed⟩
  cases typed with
  | left h => cases h; exact Or.inl rfl
  | right h => exact Or.inr ⟨⟨_, h⟩, rfl⟩

/-- Exact arbitrary-precision encoding; neither truncation nor wrapping occurs. -/
def encode (n : Nat) : Checked type :=
  if n = 0 then zero else positive (encodePositive (positiveOfNat n))

@[simp] theorem value_encode (n : Nat) : value (encode n) = n := by
  unfold encode
  split
  · rename_i isZero
    subst n
    rfl
  · rename_i nonzero
    simp only [value_positive, decodePositive_encodePositive]
    exact positiveOfNat_value n (by omega)

@[simp] theorem encode_value (n : Checked type) : encode (value n) = n := by
  rcases natural_cases n with isZero | ⟨p, isPositive⟩
  · subst n
    rfl
  · subst n
    have nonzero : positiveValue (decodePositive p) ≠ 0 := by
      have positive := positiveValue_pos (decodePositive p)
      omega
    simp only [value_positive, encode, nonzero, ↓reduceIte,
      positiveOfNat_positiveValue, encodePositive_decodePositive]

theorem value_injective {m n : Checked type} (equal : value m = value n) : m = n := by
  calc
    m = encode (value m) := (encode_value m).symm
    _ = encode (value n) := congrArg encode equal
    _ = n := encode_value n

theorem encode_injective {m n : Nat} (equal : encode m = encode n) : m = n := by
  simpa only [value_encode] using congrArg value equal

@[simp] theorem encode_zero : encode 0 = zero := rfl

@[simp] theorem encode_one : encode 1 = one := by
  apply value_injective
  simp only [value_encode, value_one]

@[simp] theorem value_eq_zero (n : Checked type) : value n = 0 ↔ n = zero := by
  constructor
  · intro h
    exact value_injective h
  · intro h
    subst n
    rfl

/-- Shift left and append a low bit, preserving the unique zero representation. -/
def bit (digit : Bool) (tail : Checked type) : Checked type :=
  match tail.branch with
  | .inl _ => if digit then one else zero
  | .inr p => positive (positiveBit digit p)

@[simp] theorem bit_zero (digit : Bool) : bit digit zero = if digit then one else zero := rfl

@[simp] theorem bit_positive (digit : Bool) (tail : Checked positiveType) :
    bit digit (positive tail) = positive (positiveBit digit tail) := rfl

@[simp] theorem value_bit (digit : Bool) (tail : Checked type) :
    value (bit digit tail) = 2 * value tail + bitValue digit := by
  rcases natural_cases tail with isZero | ⟨p, isPositive⟩
  · subst tail
    cases digit <;> rfl
  · subst tail
    exact value_positiveBit digit p

def shiftLeft (n : Checked type) : Checked type := bit false n

@[simp] theorem value_shiftLeft (n : Checked type) : value (shiftLeft n) = 2 * value n := by
  simp [shiftLeft, value_bit, bitValue, Binary.bitValue]

theorem bit_encode (digit : Bool) (n : Nat) :
    bit digit (encode n) = encode (2 * n + bitValue digit) := by
  apply value_injective
  simp only [value_bit, value_encode]

theorem positiveDepth_pos (p : Positive) : 0 < positiveDepth p := by
  cases p <;> simp only [positiveDepth] <;> omega

theorem positiveDepth_le_value (p : Positive) : positiveDepth p ≤ positiveValue p := by
  induction p with
  | one => decide
  | bit digit tail ih =>
    have positive := positiveValue_pos tail
    simp only [positiveDepth, positiveValue]
    omega

/-- The depth is the exact bit length: the value lies in its power-of-two band. -/
theorem positiveValue_bound (p : Positive) : positiveValue p < 2 ^ positiveDepth p := by
  induction p with
  | one => decide
  | bit digit tail ih =>
    cases digit <;>
      simp only [positiveValue, positiveDepth, Nat.pow_succ, bitValue,
        Binary.bitValue, Bool.false_eq_true, ↓reduceIte] <;> omega

theorem positiveValue_depth_lower (p : Positive) :
    2 ^ positiveDepth p ≤ 2 * positiveValue p := by
  induction p with
  | one => decide
  | bit digit tail ih =>
    simp only [positiveDepth, positiveValue, Nat.pow_succ]
    omega

theorem value_bound (n : Checked type) : value n < 2 ^ depth n := by
  rcases natural_cases n with isZero | ⟨p, isPositive⟩
  · subst n; decide
  · subst n; exact positiveValue_bound (decodePositive p)

theorem value_depth_lower (n : Checked type) (nonzero : n ≠ zero) :
    2 ^ depth n ≤ 2 * value n := by
  rcases natural_cases n with isZero | ⟨p, isPositive⟩
  · exact False.elim (nonzero isZero)
  · subst n; exact positiveValue_depth_lower (decodePositive p)

theorem depth_le_value (n : Checked type) : depth n ≤ value n := by
  rcases natural_cases n with isZero | ⟨p, isPositive⟩
  · subst n; exact Nat.le_refl 0
  · subst n; exact positiveDepth_le_value (decodePositive p)

theorem depth_bit_le (digit : Bool) (tail : Checked type) :
    depth (bit digit tail) ≤ depth tail + 1 := by
  rcases natural_cases tail with isZero | ⟨p, isPositive⟩
  · subst tail; cases digit <;> decide
  · subst tail
    simp only [bit_positive, depth_positiveBit, Nat.le_refl]

theorem depth_bit_of_nonzero (digit : Bool) (tail : Checked type) (nonzero : tail ≠ zero) :
    depth (bit digit tail) = depth tail + 1 := by
  rcases natural_cases tail with isZero | ⟨p, isPositive⟩
  · exact False.elim (nonzero isZero)
  · subst tail; exact depth_positiveBit digit p

end Ral.Library.BinaryNatural
