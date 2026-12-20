import Ral.PureNatFold

namespace Ral.Library

open PureTerm

def boolean (value : Bool) : Checked .boolean :=
  if value then .left .unit else .right .unit

@[simp] theorem boolean_true : boolean true = Checked.left (b := .unit) .unit := rfl
@[simp] theorem boolean_false : boolean false = Checked.right (a := .unit) .unit := rfl

/-- Repeated successor: no native addition primitive is inserted into P0. -/
def add : PureFunction (.product .nat .nat) .nat :=
  (natFold (first (ref .zero)) (second (ref .zero))
    (successor (ref (.successor .zero)))).toFunction

theorem add_loop (env : Environment context) (n index m : Nat) :
    natLoopRun (successor (ref (.successor .zero))) env n index (.nat m) =
      ⟨.nat (m + n), 5 * n + 1, 6 * n⟩ := by
  induction n generalizing index m with
  | zero => rfl
  | succ n ih =>
    change (let last := natLoopRun (successor (ref (.successor .zero))) env n (index + 1) (.nat (m + 1))
            ({ value := last.value, steps := 3 + last.steps + 2, cells := 2 + last.cells + 4 } : PureResult .nat)) = _
    rw [ih]
    dsimp only
    congr 1
    · congr 1; omega
    · omega
    · omega

theorem add_spec (n m : Nat) : add.meaning (.pair (.nat n) (.nat m)) = .nat (n + m) := by
  change (natLoopRun (successor (ref (.successor .zero)))
    (Environment.empty.cons (.pair (.nat n) (.nat m))) n 0 (.nat m)).value = _
  rw [add_loop]
  simp [Nat.add_comm]

theorem add_steps (n m : Nat) : add.steps (.pair (.nat n) (.nat m)) = 5 * n + 10 := by
  change 3 + 3 + (natLoopRun (successor (ref (.successor .zero)))
    (Environment.empty.cons (.pair (.nat n) (.nat m))) n 0 (.nat m)).steps + 3 = _
  rw [add_loop]
  dsimp only
  omega

theorem add_cells (n m : Nat) : add.cells (.pair (.nat n) (.nat m)) = 6 * n + 4 := by
  change 1 + 1 + (natLoopRun (successor (ref (.successor .zero)))
    (Environment.empty.cons (.pair (.nat n) (.nat m))) n 0 (.nat m)).cells + 2 = _
  rw [add_loop]
  dsimp only
  omega

def predecessor : PureFunction .nat .nat :=
  (natFold (ref .zero) (literal (.nat 0)) (ref .zero)).toFunction

theorem predecessor_loop (env : Environment context) (n index : Nat) (value : Checked .nat) :
    natLoopRun (ref .zero) env (n + 1) index value =
      ⟨.nat (index + n), 3 * (n + 1) + 1, 4 * (n + 1)⟩ := by
  induction n generalizing index value with
  | zero => rfl
  | succ n ih =>
    change (let last := natLoopRun (ref .zero) env (n + 1) (index + 1) (.nat index)
            ({ value := last.value, steps := 1 + last.steps + 2, cells := 0 + last.cells + 4 } : PureResult .nat)) = _
    rw [ih]
    dsimp only
    congr 1
    · congr 1; omega
    · omega
    · omega

theorem predecessor_spec (n : Nat) : predecessor.meaning (.nat n) = .nat (n - 1) := by
  cases n with
  | zero => rfl
  | succ n =>
    change (natLoopRun (ref .zero) (Environment.empty.cons (.nat (n + 1))) (n + 1) 0 (.nat 0)).value = _
    rw [predecessor_loop]
    simp

theorem predecessor_steps (n : Nat) : predecessor.steps (.nat n) = 3 * n + 6 := by
  cases n with
  | zero => rfl
  | succ n =>
    change 1 + 1 + (natLoopRun (ref .zero) (Environment.empty.cons (.nat (n + 1))) (n + 1) 0 (.nat 0)).steps + 3 = _
    rw [predecessor_loop]
    dsimp only
    omega

theorem predecessor_cells (n : Nat) : predecessor.cells (.nat n) = 4 * n + 3 := by
  cases n with
  | zero => rfl
  | succ n =>
    change 0 + 1 + (natLoopRun (ref .zero) (Environment.empty.cons (.nat (n + 1))) (n + 1) 0 (.nat 0)).cells + 2 = _
    rw [predecessor_loop]
    dsimp only
    omega

/-- Saturating subtraction; underflow is represented by zero, not machine wrap. -/
def subtract : PureFunction (.product .nat .nat) .nat :=
  (natFold (second (ref .zero)) (first (ref .zero))
    (call predecessor (ref (.successor .zero)))).toFunction

theorem subtract_loop (env : Environment context) (n index m : Nat) :
    (natLoopRun (call predecessor (ref (.successor .zero))) env n index (.nat m)).value =
      .nat (m - n) := by
  induction n generalizing index m with
  | zero => rfl
  | succ n ih =>
    change (natLoopRun (call predecessor (ref (.successor .zero))) env n (index + 1)
      (predecessor.meaning (.nat m))).value = _
    rw [predecessor_spec]
    rw [ih]
    congr 1
    omega

theorem subtract_spec (n m : Nat) : subtract.meaning (.pair (.nat n) (.nat m)) = .nat (n - m) := by
  change (natLoopRun (call predecessor (ref (.successor .zero)))
    (Environment.empty.cons (.pair (.nat n) (.nat m))) m 0 (.nat n)).value = _
  exact subtract_loop _ _ _ _

def isZero : PureFunction .nat .boolean :=
  (natFold (ref .zero) (literal (boolean true)) (literal (boolean false))).toFunction

theorem zero_loop (env : Environment context) (n index : Nat) (value : Checked .boolean) :
    (natLoopRun (literal (boolean false)) env (n + 1) index value).value = boolean false := by
  induction n generalizing index value with
  | zero => rfl
  | succ n ih => exact ih (index + 1) (boolean false)

theorem isZero_spec (n : Nat) : isZero.meaning (.nat n) = boolean (n == 0) := by
  cases n with
  | zero => rfl
  | succ n =>
    exact zero_loop (Environment.empty.cons (.nat (n + 1))) n 0 (boolean true)

def lessEqual : PureFunction (.product .nat .nat) .boolean := subtract.compose isZero

theorem lessEqual_spec (n m : Nat) :
    lessEqual.meaning (.pair (.nat n) (.nat m)) = boolean (decide (n ≤ m)) := by
  simp only [lessEqual, PureFunction.compose_meaning, subtract_spec, isZero_spec]
  have comparison : (n - m == 0) = decide (n ≤ m) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, decide_eq_true_eq, Nat.sub_eq_zero_iff_le]
  rw [comparison]

def equal : PureFunction (.product .nat .nat) .boolean :=
  (cases (call lessEqual (ref .zero))
    (call lessEqual (pair (second (ref (.successor .zero))) (first (ref (.successor .zero)))))
    (literal (boolean false))).toFunction

set_option backward.isDefEq.respectTransparency.types false in
theorem equal_spec (n m : Nat) : equal.meaning (.pair (.nat n) (.nat m)) = boolean (n == m) := by
  simp only [equal, toFunction_meaning, cases_value, call_value, ref_value, Environment.cons]
  rw [lessEqual_spec]
  by_cases forward : n ≤ m
  · rw [show decide (n ≤ m) = true from decide_eq_true forward]
    change lessEqual.meaning (.pair (.nat m) (.nat n)) = _
    rw [lessEqual_spec]
    have same : decide (m ≤ n) = (n == m) := by
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, beq_iff_eq]
      omega
    rw [same]
  · rw [show decide (n ≤ m) = false from decide_eq_false forward]
    change boolean false = boolean (n == m)
    have different : (n == m) = false := beq_eq_false_iff_ne.mpr (by omega)
    rw [different]

end Ral.Library
