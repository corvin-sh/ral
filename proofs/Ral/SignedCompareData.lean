import Ral.SignedWordData

namespace Ral.Library.SignedCompare

open Binary SignedWord

/-- Change only the opposite-sign cases of unsigned ordering. -/
def orderSigns : Bool → Bool → Ordering → Ordering
  | true, false, _ => .lt
  | false, true, _ => .gt
  | _, _, result => result

/-- The mathematical meaning of each of the three output constructors. -/
def Orders : Ordering → Int → Int → Prop
  | .lt, lhs, rhs => lhs < rhs
  | .eq, lhs, rhs => lhs = rhs
  | .gt, lhs, rhs => rhs < lhs

theorem sign_negative (bits : List Bool) :
    (sign bits = true ↔ signedValue bits < 0) ∧
    (sign bits = false ↔ 0 ≤ signedValue bits) := by
  cases bits with
  | nil => simp [sign, signedValue]
  | cons bit rest =>
    have bound := Binary.value_bound rest
    have power : ((2 ^ rest.length : Nat) : Int) = (2 : Int) ^ rest.length := by simp
    cases bit <;> simp [sign, signedValue] <;> omega

/-- Equal-width words with equal signs differ by the same modulus. -/
theorem same_sign_order (lhs rhs : List Bool)
    (width : lhs.length = rhs.length) (signs : sign lhs = sign rhs) :
    (signedValue lhs < signedValue rhs ↔ Binary.value lhs < Binary.value rhs) ∧
    (signedValue lhs = signedValue rhs ↔ Binary.value lhs = Binary.value rhs) ∧
    (signedValue rhs < signedValue lhs ↔ Binary.value rhs < Binary.value lhs) := by
  have left := signedValue_twosComplement lhs
  have right := signedValue_twosComplement rhs
  rw [width, signs] at left
  omega

/-- Signed comparison of valid, equal-width words, at every width. -/
theorem orderSigns_spec (lhs rhs : List Bool) (same : lhs.length = rhs.length) :
    (orderSigns (sign lhs) (sign rhs) (compareModel (lhs.zip rhs)) = .lt ↔
      signedValue lhs < signedValue rhs) ∧
    (orderSigns (sign lhs) (sign rhs) (compareModel (lhs.zip rhs)) = .eq ↔
      signedValue lhs = signedValue rhs) ∧
    (orderSigns (sign lhs) (sign rhs) (compareModel (lhs.zip rhs)) = .gt ↔
      signedValue rhs < signedValue lhs) := by
  have projections := zip_projections lhs rhs same
  have unsigned := compareModel_spec (lhs.zip rhs)
  rw [projections.1, projections.2] at unsigned
  have leftSign := sign_negative lhs
  have rightSign := sign_negative rhs
  cases hl : sign lhs <;> cases hr : sign rhs
  · have signed := same_sign_order lhs rhs same (hl.trans hr.symm)
    simpa only [hl, hr, orderSigns] using
      And.intro (unsigned.1.trans signed.1.symm)
        (And.intro (unsigned.2.1.trans signed.2.1.symm)
          (unsigned.2.2.trans signed.2.2.symm))
  · have nonnegative := leftSign.2.mp hl
    have negative := rightSign.1.mp hr
    simp [hl, hr, orderSigns] <;> omega
  · have negative := leftSign.1.mp hl
    have nonnegative := rightSign.2.mp hr
    simp [hl, hr, orderSigns] <;> omega
  · have signed := same_sign_order lhs rhs same (hl.trans hr.symm)
    simpa only [hl, hr, orderSigns] using
      And.intro (unsigned.1.trans signed.1.symm)
        (And.intro (unsigned.2.1.trans signed.2.1.symm)
          (unsigned.2.2.trans signed.2.2.symm))

/-- Both widths are checked before the sign correction can produce a result. -/
def model (magnitudeBits : Nat) (lhs rhs : List Bool) : Option Ordering :=
  (zipModel (magnitudeBits + 1) lhs rhs).map fun bits =>
    orderSigns (sign lhs) (sign rhs) (compareModel bits)

theorem model_valid (m : Nat) (lhs rhs : List Bool)
    (leftWidth : lhs.length = m + 1) (rightWidth : rhs.length = m + 1) :
    model m lhs rhs = some (orderSigns (sign lhs) (sign rhs) (compareModel (lhs.zip rhs))) := by
  simp [model, zipModel_valid _ _ _ leftWidth rightWidth]

theorem model_invalid (m : Nat) (lhs rhs : List Bool)
    (invalid : lhs.length ≠ m + 1 ∨ rhs.length ≠ m + 1) :
    model m lhs rhs = none := by
  simp [model, zipModel_invalid _ _ _ invalid]

theorem model_none_iff (m : Nat) (lhs rhs : List Bool) :
    model m lhs rhs = none ↔ lhs.length ≠ m + 1 ∨ rhs.length ≠ m + 1 := by
  by_cases leftWidth : lhs.length = m + 1
  · by_cases rightWidth : rhs.length = m + 1
    · simp [model_valid _ _ _ leftWidth rightWidth, leftWidth, rightWidth]
    · simp [model_invalid _ _ _ (Or.inr rightWidth), rightWidth]
  · simp [model_invalid _ _ _ (Or.inl leftWidth), leftWidth]

theorem model_some_iff (m : Nat) (lhs rhs : List Bool) (result : Ordering) :
    model m lhs rhs = some result ↔
      lhs.length = m + 1 ∧ rhs.length = m + 1 ∧
        Orders result (signedValue lhs) (signedValue rhs) := by
  by_cases leftWidth : lhs.length = m + 1
  · by_cases rightWidth : rhs.length = m + 1
    · rw [model_valid _ _ _ leftWidth rightWidth]
      have facts := orderSigns_spec lhs rhs (leftWidth.trans rightWidth.symm)
      cases result with
      | lt => simpa [leftWidth, rightWidth, Orders] using facts.1
      | eq => simpa [leftWidth, rightWidth, Orders] using facts.2.1
      | gt => simpa [leftWidth, rightWidth, Orders] using facts.2.2
    · simp [model_invalid _ _ _ (Or.inr rightWidth), rightWidth]
  · simp [model_invalid _ _ _ (Or.inl leftWidth), leftWidth]

end Ral.Library.SignedCompare
