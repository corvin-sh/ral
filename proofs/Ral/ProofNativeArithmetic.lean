-- Import-free: concatenated after ProofNativeSyntax.lean.
namespace Ral.ProofNative.Source.Arithmetic

/-- The signed i64 interval, including MIN and excluding 2^63. -/
def within (n : Int) : Prop := -(2 ^ 63) ≤ n ∧ n < 2 ^ 63

instance (n : Int) : Decidable (within n) := inferInstanceAs (Decidable (-(2 ^ 63) ≤ n ∧ n < 2 ^ 63))

def checked (n : Int) (message : String) : Except String Int :=
  if within n then .ok n else .error message

private def machineChecked (n : Int) (wrapped : Int64) (message : String) : Except String Int64 :=
  if within n then .ok wrapped else .error message

/-- Mathematical operation, with Rust's truncating quotient/remainder and checked errors. -/
def spec (op : String) (a b : Int) : Except String Int :=
  match op with
  | "+" => checked (a + b) "arithmetic: addition overflow"
  | "-" => checked (a - b) "arithmetic: subtraction overflow"
  | "*" => checked (a * b) "arithmetic: multiplication overflow"
  | "neg" => checked (-a) "arithmetic: negation overflow"
  | "/" =>
      if b = 0 then .error "arithmetic: division by zero or overflow"
      else if a = -(2 ^ 63) ∧ b = -1 then .error "arithmetic: division by zero or overflow"
      else checked (a.tdiv b) "arithmetic: division by zero or overflow"
  | "%" =>
      if b = 0 then .error "arithmetic: remainder by zero or overflow"
      else if a = -(2 ^ 63) ∧ b = -1 then .error "arithmetic: remainder by zero or overflow"
      else .ok (a.tmod b)
  | _ => .error "arithmetic: unknown operation"

/-- The result is a wrapped Int64 operation, admitted only by a wide guard. -/
def machine (op : String) (a b : Int64) : Except String Int64 :=
  match op with
  | "+" => machineChecked (a.toInt + b.toInt) (a + b) "arithmetic: addition overflow"
  | "-" => machineChecked (a.toInt - b.toInt) (a - b) "arithmetic: subtraction overflow"
  | "*" => machineChecked (a.toInt * b.toInt) (a * b) "arithmetic: multiplication overflow"
  | "neg" => machineChecked (-a.toInt) (-a) "arithmetic: negation overflow"
  | "/" =>
      if b.toInt = 0 then .error "arithmetic: division by zero or overflow"
      else if a.toInt = -(2 ^ 63) ∧ b.toInt = -1 then .error "arithmetic: division by zero or overflow"
      else machineChecked (a.toInt.tdiv b.toInt) (a / b) "arithmetic: division by zero or overflow"
  | "%" =>
      if b.toInt = 0 then .error "arithmetic: remainder by zero or overflow"
      else if a.toInt = -(2 ^ 63) ∧ b.toInt = -1 then .error "arithmetic: remainder by zero or overflow"
      else .ok (a % b)
  | _ => .error "arithmetic: unknown operation"

private theorem bmod_within {n : Int} (h : within n) : n.bmod (2 ^ 64) = n := by
  apply Int.bmod_eq_of_le
  · dsimp [within] at h
    omega
  · dsimp [within] at h
    omega

private theorem machineChecked_agreement {n : Int} {r : Int64} {message : String}
    (hr : r.toInt = n.bmod (2 ^ 64)) :
    (machineChecked n r message).map Int64.toInt = checked n message := by
  by_cases h : within n
  · simp [machineChecked, checked, h, Except.map, hr, bmod_within h]
  · simp [machineChecked, checked, h, Except.map]

/-- Exact error boundary for the wide checked operations. -/
theorem checked_success_iff (n : Int) (message : String) :
    (∃ result, checked n message = .ok result) ↔ within n := by
  unfold checked
  split
  · simp_all
  · simp_all

/-- Every nonexceptional i64 quotient fits in the signed interval. -/
theorem quotient_within (a b : Int64) (hb : b.toInt ≠ 0)
    (hover : ¬(a.toInt = -(2 ^ 63) ∧ b.toInt = -1)) :
    within (a.toInt.tdiv b.toInt) := by
  have ha := Int64.le_toInt a
  have ha' := Int64.toInt_lt a
  have hq := Int.natAbs_tdiv_le_natAbs a.toInt b.toInt
  unfold within
  by_cases hmin : a.toInt = -(2 ^ 63)
  · by_cases hone : b.toInt = 1
    · simp [hone, hmin]
    · have hbn : 1 < b.toInt.natAbs := by
        have hbnz : b.toInt.natAbs ≠ 0 := by
          intro h
          exact hb (Int.natAbs_eq_zero.mp h)
        have hbn1 : b.toInt.natAbs ≠ 1 := by
          intro h
          have he := Int.natAbs_eq_iff.mp h
          rcases he with hp | hn
          · exact hone (by omega)
          · exact hover ⟨hmin, by omega⟩
        omega
      have hstrict : a.toInt.natAbs / b.toInt.natAbs < a.toInt.natAbs :=
        Nat.div_lt_self (by simp [hmin]) hbn
      have hmina : a.toInt.natAbs = (2 ^ 63 : Nat) := by simp [hmin]
      have hqabs : (a.toInt.tdiv b.toInt).natAbs < 2 ^ 63 := by
        rw [Int.natAbs_tdiv, hmina]
        rw [hmina] at hstrict
        exact hstrict
      have hupper := Int.le_natAbs (a := a.toInt.tdiv b.toInt)
      have hlower := Int.le_natAbs (a := -(a.toInt.tdiv b.toInt))
      rw [Int.natAbs_neg] at hlower
      omega
  · have haabs : a.toInt.natAbs < 2 ^ 63 := by
      rcases Int.natAbs_eq a.toInt with hpos | hneg
      · omega
      · omega
    have hupper := Int.le_natAbs (a := a.toInt.tdiv b.toInt)
    have hlower := Int.le_natAbs (a := -(a.toInt.tdiv b.toInt))
    rw [Int.natAbs_neg] at hlower
    omega

/-- Success is exactly the checked bound (or the checked divisor condition).
On i64 operands the quotient bound is automatic by `quotient_within`. -/
def admissible (op : String) (a b : Int) : Prop :=
  match op with
  | "+" => within (a + b)
  | "-" => within (a - b)
  | "*" => within (a * b)
  | "neg" => within (-a)
  | "/" => b ≠ 0 ∧ ¬(a = -(2 ^ 63) ∧ b = -1) ∧ within (a.tdiv b)
  | "%" => b ≠ 0 ∧ ¬(a = -(2 ^ 63) ∧ b = -1)
  | _ => False

theorem spec_success_iff (op : String) (a b : Int) :
    (∃ result, spec op a b = .ok result) ↔ admissible op a b := by
  unfold spec admissible
  split
  · exact checked_success_iff _ _
  · exact checked_success_iff _ _
  · exact checked_success_iff _ _
  · exact checked_success_iff _ _
  · by_cases hb : b = 0
    · simp [hb]
    · by_cases ho : a = -(2 ^ 63) ∧ b = -1
      · simp [ho]
      · simp only [ite_eq_right hb, ite_eq_right ho]
        constructor
        · intro h
          exact ⟨hb, ho, (checked_success_iff _ _).mp h⟩
        · rintro ⟨_, _, h⟩
          exact (checked_success_iff _ _).mpr h
  · by_cases hb : b = 0
    · simp [hb]
    · by_cases ho : a = -(2 ^ 63) ∧ b = -1
      · simp [ho]
      · simp only [ite_eq_right hb, ite_eq_right ho]
        constructor
        · intro _
          exact ⟨hb, ho⟩
        · intro _
          exact ⟨a.tmod b, rfl⟩
  · simp

theorem i64_division_success_iff (a b : Int64) :
    (∃ result, spec "/" a.toInt b.toInt = .ok result) ↔
      b.toInt ≠ 0 ∧ ¬(a.toInt = -(2 ^ 63) ∧ b.toInt = -1) := by
  rw [spec_success_iff]
  change (b.toInt ≠ 0 ∧ ¬(a.toInt = -(2 ^ 63) ∧ b.toInt = -1) ∧
    within (a.toInt.tdiv b.toInt)) ↔ _
  constructor
  · intro h
    exact ⟨h.1, h.2.1⟩
  · rintro ⟨hb, ho⟩
    exact ⟨hb, ho, quotient_within a b hb ho⟩

theorem i64_remainder_success_iff (a b : Int64) :
    (∃ result, spec "%" a.toInt b.toInt = .ok result) ↔
      b.toInt ≠ 0 ∧ ¬(a.toInt = -(2 ^ 63) ∧ b.toInt = -1) := by
  exact spec_success_iff "%" a.toInt b.toInt

/-- The wrapped fixed-width operations agree with the unbounded specification
only after the guard rules out a wrap. Remainder uses truncation, not `%` on Int. -/
theorem agreement (op : String) (a b : Int64) :
    (machine op a b).map Int64.toInt = spec op a.toInt b.toInt := by
  unfold machine spec
  split
  · exact machineChecked_agreement (Int64.toInt_add a b)
  · exact machineChecked_agreement (Int64.toInt_sub a b)
  · exact machineChecked_agreement (Int64.toInt_mul a b)
  · exact machineChecked_agreement (Int64.toInt_neg a)
  · by_cases hb : b.toInt = 0
    · simp only [ite_eq_left hb]
      rfl
    · by_cases ho : a.toInt = -(2 ^ 63) ∧ b.toInt = -1
      · simp only [ite_eq_right hb, ite_eq_left ho]
        rfl
      · simp only [ite_eq_right hb, ite_eq_right ho]
        exact machineChecked_agreement (Int64.toInt_div a b)
  · by_cases hb : b.toInt = 0
    · simp only [ite_eq_left hb]
      rfl
    · by_cases ho : a.toInt = -(2 ^ 63) ∧ b.toInt = -1
      · simp only [ite_eq_right hb, ite_eq_left ho]
        rfl
      · simp only [ite_eq_right hb, ite_eq_right ho]
        exact congrArg Except.ok (Int64.toInt_mod a b)
  · rfl

/-- Machine success is the same mathematical bound, including divisor errors. -/
theorem machine_success_iff (op : String) (a b : Int64) :
    (∃ result, machine op a b = .ok result) ↔ admissible op a.toInt b.toInt := by
  rw [← spec_success_iff, ← agreement]
  constructor
  · rintro ⟨result, h⟩
    refine ⟨result.toInt, ?_⟩
    change (machine op a b).map Int64.toInt = .ok result.toInt
    rw [h]
    rfl
  · intro h
    cases hm : machine op a b with
    | error err =>
        rw [hm] at h
        change ∃ result, Except.error err = Except.ok result at h
        rcases h with ⟨_, impossible⟩
        cases impossible
    | ok result =>
        exact ⟨result, rfl⟩

end Ral.ProofNative.Source.Arithmetic
