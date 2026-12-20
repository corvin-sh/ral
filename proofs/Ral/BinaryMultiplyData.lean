import Ral.BinaryWordData

namespace Ral.Library.BinaryMultiply

open Binary

/-- Zero padding retains its full width, including width zero. -/
def zeros (width : Nat) : List Bool := List.replicate width false

@[simp] theorem zeros_length (width : Nat) : (zeros width).length = width := by
  simp [zeros]

@[simp] theorem zeros_value (width : Nat) : value (zeros width) = 0 := by
  induction width with
  | zero => rfl
  | succ width ih => simpa [zeros, List.replicate_succ, value, bitValue] using ih

/-- Concatenation is positional arithmetic, independently of the multiplier. -/
theorem value_append (lhs rhs : List Bool) :
    value (lhs ++ rhs) = value lhs * 2 ^ rhs.length + value rhs := by
  induction lhs with
  | nil => simp [value]
  | cons bit rest ih =>
    simp only [List.cons_append, value, List.length_append, Nat.pow_add, ih,
      Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]

/-- Keep the carry as a new most-significant bit; no truncation is performed. -/
def wideAdd (lhs rhs : List Bool) : List Bool :=
  let result := addModel (lhs.zip rhs)
  result.1 :: result.2

theorem wideAdd_length (lhs rhs : List Bool) (same : lhs.length = rhs.length) :
    (wideAdd lhs rhs).length = lhs.length + 1 := by
  simp only [wideAdd, List.length_cons, addModel_length, zip_length lhs rhs same]

theorem wideAdd_value (lhs rhs : List Bool) (same : lhs.length = rhs.length) :
    value (wideAdd lhs rhs) = value lhs + value rhs := by
  have projections := zip_projections lhs rhs same
  simpa only [wideAdd, value, addModel_length, projections.1, projections.2] using
    addModel_conservation (lhs.zip rhs)

/-- Schoolbook multiplication, from the least-significant suffix upwards.
    Each row adds a shifted multiplicand and retains the carry. Work is
    structural in the two word lengths, never in their represented values. -/
def multiplyModel : List Bool → List Bool → List Bool
  | [], rhs => zeros rhs.length
  | bit :: rest, rhs =>
    if bit then wideAdd (rhs ++ zeros rest.length) (multiplyModel rest rhs)
    else false :: multiplyModel rest rhs

theorem multiplyModel_length (lhs rhs : List Bool) :
    (multiplyModel lhs rhs).length = lhs.length + rhs.length := by
  induction lhs with
  | nil => simp [multiplyModel]
  | cons bit rest ih =>
    have same : (rhs ++ zeros rest.length).length = (multiplyModel rest rhs).length := by
      simp only [List.length_append, zeros_length, ih]
      omega
    cases bit <;> simp only [multiplyModel, Bool.false_eq_true, ↓reduceIte,
      List.length_cons, wideAdd_length _ _ same, List.length_append, zeros_length, ih] <;>
      omega

/-- Independent arithmetic truth: the structural bit algorithm implements
    ordinary natural-number multiplication, not merely its own evaluator. -/
theorem multiplyModel_value (lhs rhs : List Bool) :
    value (multiplyModel lhs rhs) = value lhs * value rhs := by
  induction lhs with
  | nil => simp [multiplyModel, value]
  | cons bit rest ih =>
    have same : (rhs ++ zeros rest.length).length = (multiplyModel rest rhs).length := by
      simp only [List.length_append, zeros_length, multiplyModel_length]
      omega
    cases bit <;>
      simp [multiplyModel, wideAdd_value _ _ same, value_append, ih, value, bitValue,
        Nat.mul_add, Nat.mul_comm]

/-- Both operands must have the requested width. The successful result has
    twice that width, so every unsigned product is representable. -/
def checkedMultiplyModel (width : Nat) (lhs rhs : List Bool) : Option (List Bool) :=
  (zipModel width lhs rhs).map (fun _ => multiplyModel lhs rhs)

theorem checkedMultiplyModel_valid (width : Nat) (lhs rhs : List Bool)
    (leftWidth : lhs.length = width) (rightWidth : rhs.length = width) :
    checkedMultiplyModel width lhs rhs = some (multiplyModel lhs rhs) := by
  rw [checkedMultiplyModel, zipModel_valid width lhs rhs leftWidth rightWidth]
  rfl

theorem checkedMultiplyModel_invalid (width : Nat) (lhs rhs : List Bool)
    (invalid : lhs.length ≠ width ∨ rhs.length ≠ width) :
    checkedMultiplyModel width lhs rhs = none := by
  rw [checkedMultiplyModel, zipModel_invalid width lhs rhs invalid]
  rfl

theorem checkedMultiplyModel_success (width : Nat) (lhs rhs result : List Bool)
    (success : checkedMultiplyModel width lhs rhs = some result) :
    lhs.length = width ∧ rhs.length = width ∧ result.length = 2 * width ∧
      value result = value lhs * value rhs := by
  by_cases widths : lhs.length = width ∧ rhs.length = width
  · rw [checkedMultiplyModel_valid width lhs rhs widths.1 widths.2] at success
    cases success
    refine ⟨widths.1, widths.2, ?_, multiplyModel_value lhs rhs⟩
    rw [multiplyModel_length, widths.1, widths.2]
    omega
  · rw [checkedMultiplyModel_invalid width lhs rhs (by omega)] at success
    cases success

end Ral.Library.BinaryMultiply
