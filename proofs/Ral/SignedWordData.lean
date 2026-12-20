import Ral.BinaryWordData

namespace Ral.Library.SignedWord

open Binary

/-- The first bit is the sign. Empty words have a total interpretation but are
    never valid operands: a signed width is always `magnitudeBits + 1`. -/
def sign : List Bool → Bool
  | [] => false
  | bit :: _ => bit

/-- Two's-complement interpretation, with the sign bit carrying negative weight. -/
def signedValue : List Bool → Int
  | [] => 0
  | bit :: rest => (Binary.value rest : Int) -
      (if bit then (2 ^ rest.length : Nat) else 0)

def InRange (magnitudeBits : Nat) (value : Int) : Prop :=
  -((2 ^ magnitudeBits : Nat) : Int) ≤ value ∧
    value ≤ ((2 ^ magnitudeBits : Nat) : Int) - 1

/-- Overflow is computed from the two operand signs and the actual result sign. -/
def overflowBits (leftSign rightSign resultSign : Bool) : Bool :=
  (leftSign == rightSign) && !(resultSign == leftSign)

def overflow (lhs rhs result : List Bool) : Bool :=
  overflowBits (sign lhs) (sign rhs) (sign result)

theorem signedValue_range (m : Nat) (bits : List Bool) (width : bits.length = m + 1) :
    InRange m (signedValue bits) := by
  cases bits with
  | nil => simp at width
  | cons bit rest =>
    have length : rest.length = m := by simpa using width
    have bound := Binary.value_bound rest
    cases bit <;> simp [signedValue, InRange, length] at *
    all_goals
      have power : ((2 ^ m : Nat) : Int) = (2 : Int) ^ m := by simp
      omega

/-- The signed interpretation is precisely unsigned value minus the modulus
    when the high bit is set. This also fixes the representation convention. -/
theorem signedValue_twosComplement (bits : List Bool) :
    signedValue bits = (Binary.value bits : Int) -
      (if sign bits then ((2 ^ bits.length : Nat) : Int) else 0) := by
  cases bits with
  | nil => simp [signedValue, Binary.value, sign]
  | cons bit rest =>
    cases bit <;>
      simp [signedValue, sign, Binary.value, bitValue, Nat.pow_succ] <;> omega

/-- Carry conservation for the low bits plus the eight full-adder cases proves
    both overflow detection and exact signed arithmetic, at arbitrary width. -/
theorem add_cons_facts (a b : Bool) (as bs : List Bool)
    (same : as.length = bs.length) :
    let result := (Binary.addModel ((a :: as).zip (b :: bs))).2
    (overflow (a :: as) (b :: bs) result = false ↔
      InRange as.length (signedValue (a :: as) + signedValue (b :: bs))) ∧
    (overflow (a :: as) (b :: bs) result = false →
      signedValue result = signedValue (a :: as) + signedValue (b :: bs)) := by
  have projections := zip_projections as bs same
  have zippedLength := zip_length as bs same
  have conservation := addModel_conservation (as.zip bs)
  have outputLength := addModel_length (as.zip bs)
  rw [projections.1, projections.2, zippedLength] at conservation
  rw [zippedLength] at outputLength
  cases result : Binary.addModel (as.zip bs) with
  | mk carry sum =>
    rw [result] at conservation outputLength
    have bound := Binary.value_bound sum
    have leftBound := Binary.value_bound as
    have rightBound := Binary.value_bound bs
    simp only [Prod.fst, Prod.snd] at conservation outputLength
    rw [outputLength] at bound
    cases a <;> cases b <;> cases carry <;>
      simp [Binary.addModel, Binary.addBit, Binary.fullBit, result,
        overflow, overflowBits, sign, signedValue, InRange, bitValue,
        outputLength, ← same] at *
    all_goals
      have power : ((2 ^ as.length : Nat) : Int) = (2 : Int) ^ as.length := by simp
      omega

/-- Width validation precedes sign inspection. `none` distinguishes neither
    invalid width nor arithmetic overflow until valid widths are established. -/
def checkedAddModel (m : Nat) (lhs rhs : List Bool) : Option (List Bool) :=
  (zipModel (m + 1) lhs rhs).bind fun bits =>
    let result := (Binary.addModel bits).2
    if overflow lhs rhs result then none else some result

theorem checkedAddModel_valid (m : Nat) (lhs rhs : List Bool)
    (leftWidth : lhs.length = m + 1) (rightWidth : rhs.length = m + 1) :
    checkedAddModel m lhs rhs =
      if overflow lhs rhs (Binary.addModel (lhs.zip rhs)).2 then none
      else some (Binary.addModel (lhs.zip rhs)).2 := by
  simp [checkedAddModel, zipModel_valid _ _ _ leftWidth rightWidth]

theorem checkedAddModel_invalid (m : Nat) (lhs rhs : List Bool)
    (invalid : lhs.length ≠ m + 1 ∨ rhs.length ≠ m + 1) :
    checkedAddModel m lhs rhs = none := by
  simp [checkedAddModel, zipModel_invalid _ _ _ invalid]

theorem add_facts (m : Nat) (lhs rhs : List Bool)
    (leftWidth : lhs.length = m + 1) (rightWidth : rhs.length = m + 1) :
    (overflow lhs rhs (Binary.addModel (lhs.zip rhs)).2 = false ↔
      InRange m (signedValue lhs + signedValue rhs)) ∧
    (overflow lhs rhs (Binary.addModel (lhs.zip rhs)).2 = false →
      signedValue (Binary.addModel (lhs.zip rhs)).2 = signedValue lhs + signedValue rhs) := by
  cases lhs with
  | nil => simp at leftWidth
  | cons a as =>
    cases rhs with
    | nil => simp at rightWidth
    | cons b bs =>
      have al : as.length = m := by simpa using leftWidth
      have bl : bs.length = m := by simpa using rightWidth
      simpa only [al] using add_cons_facts a b as bs (al.trans bl.symm)

theorem rejection_iff_overflow (m : Nat) (lhs rhs : List Bool)
    (leftWidth : lhs.length = m + 1) (rightWidth : rhs.length = m + 1) :
    checkedAddModel m lhs rhs = none ↔
      overflow lhs rhs (Binary.addModel (lhs.zip rhs)).2 = true := by
  rw [checkedAddModel_valid _ _ _ leftWidth rightWidth]
  cases overflow lhs rhs (Binary.addModel (lhs.zip rhs)).2 <;> simp

theorem rejection_iff_out_of_range (m : Nat) (lhs rhs : List Bool)
    (leftWidth : lhs.length = m + 1) (rightWidth : rhs.length = m + 1) :
    checkedAddModel m lhs rhs = none ↔ ¬ InRange m (signedValue lhs + signedValue rhs) := by
  rw [rejection_iff_overflow _ _ _ leftWidth rightWidth]
  have facts := (add_facts m lhs rhs leftWidth rightWidth).1
  cases h : overflow lhs rhs (Binary.addModel (lhs.zip rhs)).2 <;> simp_all

/-- A successful result cannot be a wrapped substitute for the mathematical sum. -/
theorem success_exact (m : Nat) (lhs rhs result : List Bool)
    (success : checkedAddModel m lhs rhs = some result) :
    lhs.length = m + 1 ∧ rhs.length = m + 1 ∧ result.length = m + 1 ∧
      signedValue result = signedValue lhs + signedValue rhs := by
  have widths : lhs.length = m + 1 ∧ rhs.length = m + 1 := by
    by_cases leftWidth : lhs.length = m + 1
    · by_cases rightWidth : rhs.length = m + 1
      · exact ⟨leftWidth, rightWidth⟩
      · rw [checkedAddModel_invalid _ _ _ (Or.inr rightWidth)] at success
        cases success
    · rw [checkedAddModel_invalid _ _ _ (Or.inl leftWidth)] at success
      cases success
  rw [checkedAddModel_valid _ _ _ widths.1 widths.2] at success
  split at success
  · cases success
  · rename_i safe
    have equal : (Binary.addModel (lhs.zip rhs)).2 = result := Option.some.inj success
    have noOverflow : overflow lhs rhs (Binary.addModel (lhs.zip rhs)).2 = false := by
      cases h : overflow lhs rhs (Binary.addModel (lhs.zip rhs)).2 <;> simp_all
    refine ⟨widths.1, widths.2, ?_, ?_⟩
    · rw [← equal, addModel_length, zip_length _ _ (widths.1.trans widths.2.symm)]
      exact widths.1
    · rw [← equal]
      exact (add_facts _ _ _ widths.1 widths.2).2 noOverflow

theorem success_iff_in_range (m : Nat) (lhs rhs : List Bool)
    (leftWidth : lhs.length = m + 1) (rightWidth : rhs.length = m + 1) :
    (∃ result, checkedAddModel m lhs rhs = some result ∧
      signedValue result = signedValue lhs + signedValue rhs) ↔
      InRange m (signedValue lhs + signedValue rhs) := by
  constructor
  · rintro ⟨result, success, exactSum⟩
    rw [← exactSum]
    exact signedValue_range _ _ (success_exact _ _ _ _ success).2.2.1
  · intro inRange
    have safe := (add_facts _ _ _ leftWidth rightWidth).1.mpr inRange
    refine ⟨(Binary.addModel (lhs.zip rhs)).2, ?_,
      (add_facts _ _ _ leftWidth rightWidth).2 safe⟩
    simp [checkedAddModel_valid _ _ _ leftWidth rightWidth, safe]

end Ral.Library.SignedWord
