import Ral.BinaryWordData

namespace Ral.Library.BinarySubtract

open Binary

/-- Unsigned full subtractor: `(borrowOut, differenceBit)`. TRUE means borrow,
    never carry or signed overflow. This is a constant-size truth table. -/
def fullSubtractBit : Bool → Bool → Bool → Bool × Bool
  | false, false, false => (false, false)
  | false, false, true => (true, true)
  | false, true, false => (true, true)
  | false, true, true => (true, false)
  | true, false, false => (false, true)
  | true, false, true => (false, false)
  | true, true, false => (false, false)
  | true, true, true => (true, true)

theorem fullSubtractBit_conservation (a b borrow : Bool) :
    bitValue (fullSubtractBit a b borrow).2 + bitValue b + bitValue borrow =
      bitValue a + 2 * bitValue (fullSubtractBit a b borrow).1 := by
  cases a <;> cases b <;> cases borrow <;> rfl

def subtractBit (bits : Bool × Bool) (rest : Bool × List Bool) : Bool × List Bool :=
  let next := fullSubtractBit bits.1 bits.2 rest.1
  (next.1, next.2 :: rest.2)

/-- The MSB-first list is folded from the right so the less significant suffix
    supplies the incoming borrow. The empty word has no borrow. -/
def subtractModel : List (Bool × Bool) → Bool × List Bool
  | [] => (false, [])
  | bits :: rest => subtractBit bits (subtractModel rest)

theorem subtractModel_length (bits : List (Bool × Bool)) :
    (subtractModel bits).2.length = bits.length := by
  induction bits with
  | nil => rfl
  | cons bit rest ih => simpa [subtractModel, subtractBit] using congrArg Nat.succ ih

theorem subtractModel_conservation (bits : List (Bool × Bool)) :
    value (subtractModel bits).2 + value (bits.map Prod.snd) =
      value (bits.map Prod.fst) + bitValue (subtractModel bits).1 * 2 ^ bits.length := by
  induction bits with
  | nil => rfl
  | cons bit rest ih =>
    rcases bit with ⟨a, b⟩
    have length := subtractModel_length rest
    cases result : subtractModel rest with
    | mk borrow difference =>
      rw [result] at ih length
      cases a <;> cases b <;> cases borrow <;>
        simp [subtractModel, subtractBit, result, fullSubtractBit, value, bitValue,
          length, List.length_map, Nat.pow_succ] at * <;> omega

/-- Borrow is exactly unsigned strict underflow, including the empty list. -/
theorem subtractModel_borrow_iff (bits : List (Bool × Bool)) :
    (subtractModel bits).1 = true ↔
      value (bits.map Prod.fst) < value (bits.map Prod.snd) := by
  have conservation := subtractModel_conservation bits
  have resultBound := value_bound (subtractModel bits).2
  have rightBound := value_bound (bits.map Prod.snd)
  rw [subtractModel_length] at resultBound
  simp only [List.length_map] at rightBound
  cases borrow : (subtractModel bits).1 <;>
    simp [borrow, bitValue] at conservation ⊢ <;> omega

theorem subtractModel_noBorrow_iff (bits : List (Bool × Bool)) :
    (subtractModel bits).1 = false ↔
      value (bits.map Prod.snd) ≤ value (bits.map Prod.fst) := by
  have underflow := subtractModel_borrow_iff bits
  cases borrow : (subtractModel bits).1 <;> simp [borrow] at underflow ⊢ <;> omega

theorem subtractModel_exact (bits : List (Bool × Bool))
    (noBorrow : (subtractModel bits).1 = false) :
    value (subtractModel bits).2 =
      value (bits.map Prod.fst) - value (bits.map Prod.snd) := by
  have conservation := subtractModel_conservation bits
  simp only [noBorrow, bitValue, Bool.false_eq_true, ↓reduceIte, Nat.zero_mul,
    Nat.add_zero] at conservation
  omega

/-- An unsigned residue law, not a successful checked signed subtraction. -/
theorem subtractModel_modulo (bits : List (Bool × Bool)) :
    value (subtractModel bits).2 =
      (value (bits.map Prod.fst) + 2 ^ bits.length - value (bits.map Prod.snd)) %
        2 ^ bits.length := by
  have conservation := subtractModel_conservation bits
  have bound := value_bound (subtractModel bits).2
  rw [subtractModel_length] at bound
  cases borrow : (subtractModel bits).1
  · simp [borrow, bitValue] at conservation
    have equal : value (bits.map Prod.fst) + 2 ^ bits.length -
        value (bits.map Prod.snd) = value (subtractModel bits).2 + 2 ^ bits.length := by
      omega
    rw [equal, Nat.add_mod]
    simp [Nat.mod_eq_of_lt bound]
  · simp [borrow, bitValue] at conservation
    have equal : value (bits.map Prod.fst) + 2 ^ bits.length -
        value (bits.map Prod.snd) = value (subtractModel bits).2 := by omega
    rw [equal, Nat.mod_eq_of_lt bound]

/-- Exact widths are checked before subtraction; no suffix is truncated. -/
def checkedSubtractModel (width : Nat) (lhs rhs : List Bool) : Option (Bool × List Bool) :=
  (zipModel width lhs rhs).map subtractModel

theorem checkedSubtractModel_valid (width : Nat) (lhs rhs : List Bool)
    (leftWidth : lhs.length = width) (rightWidth : rhs.length = width) :
    checkedSubtractModel width lhs rhs = some (subtractModel (lhs.zip rhs)) := by
  rw [checkedSubtractModel, zipModel_valid width lhs rhs leftWidth rightWidth]
  rfl

theorem checkedSubtractModel_invalid (width : Nat) (lhs rhs : List Bool)
    (invalid : lhs.length ≠ width ∨ rhs.length ≠ width) :
    checkedSubtractModel width lhs rhs = none := by
  rw [checkedSubtractModel, zipModel_invalid width lhs rhs invalid]
  rfl

theorem checkedSubtractModel_success (width : Nat) (lhs rhs : List Bool)
    (result : Bool × List Bool)
    (success : checkedSubtractModel width lhs rhs = some result) :
    lhs.length = width ∧ rhs.length = width ∧ result.2.length = width ∧
      value result.2 + value rhs = value lhs + bitValue result.1 * 2 ^ width ∧
      (result.1 = true ↔ value lhs < value rhs) := by
  by_cases widths : lhs.length = width ∧ rhs.length = width
  · rw [checkedSubtractModel_valid width lhs rhs widths.1 widths.2] at success
    cases success
    have same := widths.1.trans widths.2.symm
    have projections := zip_projections lhs rhs same
    have length := (zip_length lhs rhs same).trans widths.1
    refine ⟨widths.1, widths.2, ?_, ?_, ?_⟩
    · rw [subtractModel_length, length]
    · simpa only [length, projections.1, projections.2] using
        subtractModel_conservation (lhs.zip rhs)
    · simpa only [projections.1, projections.2] using
        subtractModel_borrow_iff (lhs.zip rhs)
  · have invalid : lhs.length ≠ width ∨ rhs.length ≠ width := by omega
    rw [checkedSubtractModel_invalid width lhs rhs invalid] at success
    cases success

/- Scope: unsigned modular difference with an explicit borrow. In particular,
   subtracting from zero produces a two's-complement residue, NOT a certified
   signed negation: the signed minimum maps to itself and is not representably
   negatable. No signed arithmetic success is claimed by this interface. -/

end Ral.Library.BinarySubtract
