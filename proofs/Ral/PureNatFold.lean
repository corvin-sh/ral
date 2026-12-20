import Ral.PureTerm

namespace Ral.PureTerm

/-- Structural iteration computes a value and the exact cost of the real natLoop. -/
def natLoopRun (body : PureTerm (.nat :: a :: context) a) (env : Environment context) :
    Nat → Nat → Checked a → PureResult a
  | 0, _, value => ⟨value, 1, 0⟩
  | remaining + 1, index, value =>
    let current := body.run (Environment.cons (.nat index) (env.cons value))
    let last := natLoopRun body env remaining (index + 1) current.value
    ⟨last.value, current.steps + last.steps + 2, current.cells + last.cells + 4⟩

/-- Runtime iteration accumulates charges instead of retaining one interpreter
    stack frame per natural-number step. The structural specification stays above. -/
private def natLoopRunAcc (body : PureTerm (.nat :: a :: context) a) (env : Environment context) :
    Nat → Nat → Checked a → Nat → Nat → PureResult a
  | 0, _, value, steps, cells => ⟨value, steps + 1, cells⟩
  | remaining + 1, index, value, steps, cells =>
    let current := body.run (Environment.cons (.nat index) (env.cons value))
    natLoopRunAcc body env remaining (index + 1) current.value
      (steps + current.steps + 2) (cells + current.cells + 4)

private theorem natLoopRunAcc_eq (body : PureTerm (.nat :: a :: context) a)
    (env : Environment context) (remaining index : Nat) (value : Checked a) (steps cells : Nat) :
    natLoopRunAcc body env remaining index value steps cells =
      let last := natLoopRun body env remaining index value
      ⟨last.value, steps + last.steps, cells + last.cells⟩ := by
  induction remaining generalizing index value steps cells with
  | zero => simp only [natLoopRunAcc, natLoopRun, Nat.add_zero]
  | succ remaining ih =>
    simp only [natLoopRunAcc, natLoopRun, ih]
    congr 1 <;> omega

private def natLoopRunFast (body : PureTerm (.nat :: a :: context) a) (env : Environment context)
    (remaining index : Nat) (value : Checked a) : PureResult a :=
  natLoopRunAcc body env remaining index value 0 0

@[csimp] theorem natLoopRun_accumulator_refines : @natLoopRun = @natLoopRunFast := by
  funext a context body env remaining index value
  simpa only [natLoopRunFast, Nat.zero_add] using
    (natLoopRunAcc_eq body env remaining index value 0 0).symm

theorem natLoop_correct (body : PureTerm (.nat :: a :: context) a)
    (env : Environment context) (remaining index : Nat) (value : Checked a) (world : World [] .unit) :
    Reaches (.natLoop remaining index value env body.code .done) world
      (.returning (natLoopRun body env remaining index value).value .done) world
      (natLoopRun body env remaining index value).steps (natLoopRun body env remaining index value).cells := by
  induction remaining generalizing index value with
  | zero => exact Reaches.one rfl
  | succ remaining ih =>
    have current := (body.correct (Environment.cons (.nat index) (env.cons value)) world).append
      (.natNext remaining (index + 1) env body.code .done)
    have last := ih (index + 1) (body.run (Environment.cons (.nat index) (env.cons value))).value
    have joined := current.trans (Reaches.next (cost := 0) (by rfl) last)
    simpa only [natLoopRun, Control.append, Continuation.append, Nat.add_zero, Nat.add_assoc]
      using Reaches.next (state := .natLoop (remaining + 1) index value env body.code .done)
        (cost := 4) (by rfl) joined

def natFold (count : PureTerm context .nat) (initial : PureTerm context a)
    (body : PureTerm (.nat :: a :: context) a) : PureTerm context a where
  code := .natFold count.code initial.code body.code
  run env :=
    let n := count.run env
    let v := initial.run env
    let last := natLoopRun body env n.value.asNat 0 v.value
    ⟨last.value, n.steps + v.steps + last.steps + 3, n.cells + v.cells + last.cells + 2⟩
  correct := by
    intro env world
    have n := (count.correct env world).append (.natCount env initial.code body.code .done)
    have v := (initial.correct env world).append (.natInitial (count.run env).value.asNat env body.code .done)
    have last := natLoop_correct body env (count.run env).value.asNat 0 (initial.run env).value world
    have withInitial := v.trans (Reaches.next (cost := 0) (by rfl) last)
    have withCount := n.trans (Reaches.next (cost := 1) (by rfl) withInitial)
    simpa only [Control.append, Continuation.append, Nat.add_zero, Nat.add_assoc]
      using Reaches.next (state := .evaluate (.natFold count.code initial.code body.code) env .done)
        (cost := 1) (by rfl) withCount

theorem natFold_value (count : PureTerm context .nat) (initial : PureTerm context a)
    (body : PureTerm (.nat :: a :: context) a) (env : Environment context) :
    ((natFold count initial body).run env).value =
      (natLoopRun body env (count.run env).value.asNat 0 (initial.run env).value).value := rfl

def repeatValue (function : Checked a → Checked a) : Nat → Checked a → Checked a
  | 0, value => value
  | count + 1, value => repeatValue function count (function value)

theorem natLoop_call_value (function : PureFunction a a) (env : Environment context)
    (count index : Nat) (value : Checked a) :
    (natLoopRun (call function (ref (.successor .zero))) env count index value).value =
      repeatValue function.meaning count value := by
  induction count generalizing index value with
  | zero => rfl
  | succ count ih =>
    change (natLoopRun (call function (ref (.successor .zero))) env count (index + 1)
      (function.meaning value)).value = _
    exact ih (index + 1) (function.meaning value)

end Ral.PureTerm
