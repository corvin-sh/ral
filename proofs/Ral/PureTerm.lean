import Ral.Function

namespace Ral

/-- Construction combinators carry proofs about the existing P0 machine.
    This is not another evaluator or a new primitive in Term. -/
structure PureTerm (context : List Ty) (type : Ty) where
  code : Term [] .unit context type
  run : Environment context → PureResult type
  correct : ∀ env world, Reaches (.evaluate code env .done) world
    (.returning (run env).value .done) world (run env).steps (run env).cells

theorem Reaches.one {start target : Control store event type}
    (transition : step start world = .next target final cost) :
    Reaches start world target final 1 cost := by
  simpa only [Nat.zero_add] using Reaches.next transition .refl

theorem Reaches.frame {term : Term store event context a}
    {output : Checked b} {rest : Continuation store event a b}
    {wrapper : Term store event context b}
    (path : Reaches (.evaluate term env .done) world (.returning value .done) final steps cells)
    (enter : step (.evaluate wrapper env .done) world = .next (.evaluate term env rest) world before)
    (leave : step (.returning value rest) final = .next (.returning output .done) final after) :
    Reaches (.evaluate wrapper env .done) world (.returning output .done) final
      (steps + 2) (cells + before + after) := by
  have lifted := path.append rest
  have finish : Reaches (.returning value rest) final (.returning output .done) final 1 after :=
    Reaches.one leave
  have joined := lifted.trans finish
  simpa [Control.append, Continuation.append, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    using Reaches.next enter joined

theorem Checked.parts_pair (first : Checked a) (second : Checked b) :
    (Checked.pair first second).parts = (first, second) := rfl

theorem Checked.branch_left (value : Checked a) :
    (Checked.left (b := b) value).branch = Sum.inl value := rfl

theorem Checked.branch_right (value : Checked b) :
    (Checked.right (a := a) value).branch = Sum.inr value := rfl

theorem Checked.asNat_nat (value : Nat) : (Checked.nat value).asNat = value := rfl

namespace PureTerm

theorem executes (program : PureTerm context type) (env : Environment context) (world : World [] .unit) :
    evaluate ((program.run env).steps + extraSteps) ((program.run env).cells + extraCells)
      program.code env world = .success (program.run env).value world extraSteps extraCells :=
  (program.correct env world).execute

def ref (address : Var context type) : PureTerm context type where
  code := .variable address
  run env := ⟨env address, 1, 0⟩
  correct := by intro env world; exact Reaches.one rfl

def literal (value : Checked type) : PureTerm context type where
  code := .literal value
  run _ := ⟨value, 1, value.val.cells⟩
  correct := by intro env world; exact Reaches.one rfl

def bind (value : PureTerm context a) (body : PureTerm (a :: context) b) : PureTerm context b where
  code := .bind value.code body.code
  run env :=
    let first := value.run env
    let last := body.run (env.cons first.value)
    ⟨last.value, first.steps + last.steps + 2, first.cells + last.cells + 2⟩
  correct := by
    intro env world
    exact (value.correct env world).bind (body.correct _ world)

def call (function : PureFunction a b) (argument : PureTerm context a) : PureTerm context b where
  code := .call function.code argument.code
  run env :=
    let arg := argument.run env
    let result := function.run arg.value
    ⟨result.value, arg.steps + result.steps + 2, arg.cells + result.cells + 2⟩
  correct := by
    intro env world
    exact (argument.correct env world).call (function.correct _ world)

def toFunction (body : PureTerm [a] b) : PureFunction a b where
  code := body.code
  run value := body.run (Environment.empty.cons value)
  correct value world := body.correct (Environment.empty.cons value) world

theorem toFunction_meaning (body : PureTerm [a] b) (value : Checked a) :
    body.toFunction.meaning value = (body.run (Environment.empty.cons value)).value := rfl

def successor (value : PureTerm context .nat) : PureTerm context .nat where
  code := .successor value.code
  run env := let x := value.run env; ⟨.nat (x.value.asNat + 1), x.steps + 2, x.cells + 2⟩
  correct := by
    intro env world
    apply (value.correct env world).frame (rest := .successor .done) (before := 1) (after := 1) <;> rfl

def first (value : PureTerm context (.product a b)) : PureTerm context a where
  code := .first value.code
  run env := let x := value.run env; ⟨x.value.parts.1, x.steps + 2, x.cells + 1⟩
  correct := by
    intro env world
    apply (value.correct env world).frame (rest := .first .done) (before := 1) (after := 0) <;> rfl

def second (value : PureTerm context (.product a b)) : PureTerm context b where
  code := .second value.code
  run env := let x := value.run env; ⟨x.value.parts.2, x.steps + 2, x.cells + 1⟩
  correct := by
    intro env world
    apply (value.correct env world).frame (rest := .second .done) (before := 1) (after := 0) <;> rfl

def left (value : PureTerm context a) : PureTerm context (.sum a b) where
  code := .left value.code
  run env := let x := value.run env; ⟨x.value.left, x.steps + 2, x.cells + 2⟩
  correct := by
    intro env world
    apply (value.correct env world).frame (rest := .left .done) (before := 1) (after := 1) <;> rfl

def right (value : PureTerm context b) : PureTerm context (.sum a b) where
  code := .right value.code
  run env := let x := value.run env; ⟨x.value.right, x.steps + 2, x.cells + 2⟩
  correct := by
    intro env world
    apply (value.correct env world).frame (rest := .right .done) (before := 1) (after := 1) <;> rfl

def roll (value : PureTerm context (d.instantiate (.mu d))) : PureTerm context (.mu d) where
  code := .roll value.code
  run env := let x := value.run env; ⟨x.value.roll, x.steps + 2, x.cells + 2⟩
  correct := by
    intro env world
    apply (value.correct env world).frame (rest := .roll .done) (before := 1) (after := 1) <;> rfl

def unroll (value : PureTerm context (.mu d)) : PureTerm context (d.instantiate (.mu d)) where
  code := .unroll value.code
  run env := let x := value.run env; ⟨x.value.unroll, x.steps + 2, x.cells + 1⟩
  correct := by
    intro env world
    apply (value.correct env world).frame (rest := .unroll .done) (before := 1) (after := 0) <;> rfl

def pair (lhs : PureTerm context a) (rhs : PureTerm context b) : PureTerm context (.product a b) where
  code := .pair lhs.code rhs.code
  run env := let x := lhs.run env; let y := rhs.run env
             ⟨.pair x.value y.value, x.steps + y.steps + 3, x.cells + y.cells + 3⟩
  correct := by
    intro env world
    have x := (lhs.correct env world).append (.pairFirst env rhs.code .done)
    have y := (rhs.correct env world).append (.pairSecond (lhs.run env).value .done)
    have finish : Reaches (.returning (rhs.run env).value (.pairSecond (lhs.run env).value .done))
        world (.returning (.pair (lhs.run env).value (rhs.run env).value) .done) world 1 1 :=
      Reaches.one rfl
    have joined := x.trans (Reaches.next (by rfl) (y.trans finish))
    simpa only [Control.append, Continuation.append, Nat.add_assoc]
      using Reaches.next (state := .evaluate (.pair lhs.code rhs.code) env .done) (cost := 1) (by rfl) joined

def cases (value : PureTerm context (.sum a b)) (lhs : PureTerm (a :: context) c)
    (rhs : PureTerm (b :: context) c) : PureTerm context c where
  code := .cases value.code lhs.code rhs.code
  run env :=
    let x := value.run env
    let y := match x.value.branch with
      | .inl v => lhs.run (env.cons v)
      | .inr v => rhs.run (env.cons v)
    ⟨y.value, x.steps + y.steps + 2, x.cells + y.cells + 2⟩
  correct := by
    intro env world
    have x := (value.correct env world).append (.cases env lhs.code rhs.code .done)
    cases h : (value.run env).value.branch with
    | inl v =>
      have transition : step (.returning (value.run env).value (.cases env lhs.code rhs.code .done)) world =
          .next (.evaluate lhs.code (env.cons v) .done) world 1 := by simp [step, h]
      have joined := x.trans (Reaches.next transition (lhs.correct _ world))
      simpa only [h, Control.append, Continuation.append, Nat.add_assoc]
        using Reaches.next (state := .evaluate (.cases value.code lhs.code rhs.code) env .done) (cost := 1) (by rfl) joined
    | inr v =>
      have transition : step (.returning (value.run env).value (.cases env lhs.code rhs.code .done)) world =
          .next (.evaluate rhs.code (env.cons v) .done) world 1 := by simp [step, h]
      have joined := x.trans (Reaches.next transition (rhs.correct _ world))
      simpa only [h, Control.append, Continuation.append, Nat.add_assoc]
        using Reaches.next (state := .evaluate (.cases value.code lhs.code rhs.code) env .done) (cost := 1) (by rfl) joined

theorem cases_value (value : PureTerm context (.sum a b)) (lhs : PureTerm (a :: context) c)
    (rhs : PureTerm (b :: context) c) (env : Environment context) :
    ((cases value lhs rhs).run env).value =
      match (value.run env).value.branch with
      | .inl v => (lhs.run (env.cons v)).value
      | .inr v => (rhs.run (env.cons v)).value := by
  cases h : (value.run env).value.branch <;> simp only [cases, h]

theorem ref_value (address : Var context type) (env : Environment context) :
    ((ref address).run env).value = env address := rfl

theorem literal_value (value : Checked type) (env : Environment context) :
    ((literal value).run env).value = value := rfl

theorem call_value (function : PureFunction a b) (argument : PureTerm context a) (env : Environment context) :
    ((call function argument).run env).value = function.meaning (argument.run env).value := rfl

theorem pair_value (lhs : PureTerm context a) (rhs : PureTerm context b) (env : Environment context) :
    ((pair lhs rhs).run env).value = Checked.pair (lhs.run env).value (rhs.run env).value := rfl

theorem first_value (value : PureTerm context (.product a b)) (env : Environment context) :
    ((first value).run env).value = (value.run env).value.parts.1 := rfl

theorem second_value (value : PureTerm context (.product a b)) (env : Environment context) :
    ((second value).run env).value = (value.run env).value.parts.2 := rfl

theorem left_value (value : PureTerm context a) (env : Environment context) :
    ((left (b := b) value).run env).value = (value.run env).value.left := rfl

theorem right_value (value : PureTerm context b) (env : Environment context) :
    ((right (a := a) value).run env).value = (value.run env).value.right := rfl

theorem bind_value (value : PureTerm context a) (body : PureTerm (a :: context) b) (env : Environment context) :
    ((bind value body).run env).value = (body.run (env.cons (value.run env).value)).value := rfl

theorem successor_value (value : PureTerm context .nat) (env : Environment context) :
    ((successor value).run env).value = Checked.nat ((value.run env).value.asNat + 1) := rfl

theorem unroll_value (value : PureTerm context (.mu d)) (env : Environment context) :
    ((unroll value).run env).value = (value.run env).value.unroll := rfl

end PureTerm
end Ral
