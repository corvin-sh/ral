import Ral.Composition

namespace Ral

/-- Result and exact cumulative CEK costs; these are not native allocation counts. -/
structure PureResult (type : Ty) where
  value : Checked type
  steps : Nat
  cells : Nat

/-- A closed core function, its total meaning, and a proof of its actual machine path.
    Purity is proved for every initial world, not assumed from an empty trace test. -/
structure PureFunction (input output : Ty) where
  code : Term [] .unit [input] output
  run : Checked input → PureResult output
  correct : ∀ value world, Reaches (.evaluate code (Environment.cons value Environment.empty) .done)
    world (.returning (run value).value .done) world (run value).steps (run value).cells

abbrev PureFunction.meaning (function : PureFunction input output) (value : Checked input) :
    Checked output := (function.run value).value

abbrev PureFunction.steps (function : PureFunction input output) (value : Checked input) : Nat :=
  (function.run value).steps

abbrev PureFunction.cells (function : PureFunction input output) (value : Checked input) : Nat :=
  (function.run value).cells

theorem PureFunction.executes (function : PureFunction input output) (value : Checked input)
    (world : World [] .unit) :
    evaluate (function.steps value + extraSteps) (function.cells value + extraCells)
      function.code (Environment.cons value Environment.empty) world =
      .success (function.meaning value) world extraSteps extraCells :=
  (function.correct value world).execute

theorem PureFunction.call_reaches (function : PureFunction input output)
    (env : Environment context) (address : Var context input) (world : World [] .unit) :
    Reaches (.evaluate (.call function.code (.variable address)) env .done) world
      (.returning (function.meaning (env address)) .done) world
      (function.steps (env address) + 3) (function.cells (env address) + 2) := by
  have argument : Reaches (.evaluate (.variable address) env .done) world
      (.returning (env address) .done) world 1 0 := by
    refine Reaches.next (cost := 0) ?_ .refl
    rfl
  have count : 1 + (function.run (env address)).steps + 2 =
      (function.run (env address)).steps + 3 := by omega
  simpa only [meaning, steps, cells, count, Nat.zero_add] using
    Reaches.call argument (function.correct (env address) world)

def PureFunction.compose (first : PureFunction a b) (last : PureFunction b c) : PureFunction a c where
  code := .bind (.call first.code (.variable .zero)) (.call last.code (.variable .zero))
  run value :=
    let lhs := first.run value
    let rhs := last.run lhs.value
    ⟨rhs.value, lhs.steps + rhs.steps + 8, lhs.cells + rhs.cells + 6⟩
  correct := by
    intro value world
    let env : Environment [a] := Environment.cons value Environment.empty
    have lhs := first.call_reaches env .zero world
    have rhs := last.call_reaches (Environment.cons (first.meaning value) env) .zero world
    have stepCount : (first.steps value + 3) + (last.steps (first.meaning value) + 3) + 2 =
        first.steps value + last.steps (first.meaning value) + 8 := by omega
    have cellCount : (first.cells value + 2) + (last.cells (first.meaning value) + 2) + 2 =
        first.cells value + last.cells (first.meaning value) + 6 := by omega
    simpa only [env, Environment.cons, stepCount, cellCount, meaning, steps, cells] using lhs.bind rhs

theorem PureFunction.compose_meaning (first : PureFunction a b) (last : PureFunction b c)
    (value : Checked a) : (first.compose last).meaning value = last.meaning (first.meaning value) := rfl

def PureFunction.identity (type : Ty) : PureFunction type type where
  code := .variable .zero
  run value := ⟨value, 1, 0⟩
  correct := by
    intro value world
    refine Reaches.next (cost := 0) ?_ .refl
    rfl

def PureFunction.successor : PureFunction .nat .nat where
  code := .successor (.variable .zero)
  run value := ⟨.nat (value.asNat + 1), 3, 2⟩
  correct := by
    intro value world
    apply Reaches.next (steps := 2) (cells := 1) (cost := 1)
    · rfl
    apply Reaches.next (steps := 1) (cells := 1) (cost := 0)
    · rfl
    refine Reaches.next (steps := 0) (cells := 0) (cost := 1) ?_ .refl
    rfl

def PureFunction.incrementPair : PureFunction (.product .nat .nat) (.product .nat .nat) where
  code := .pair (.successor (.first (.variable .zero))) (.second (.variable .zero))
  run value := ⟨.pair (.nat (value.parts.1.asNat + 1)) value.parts.2, 11, 7⟩
  correct := by
    intro value world
    apply Reaches.next (steps := 10) (cells := 6) (cost := 1)
    · rfl
    apply Reaches.next (steps := 9) (cells := 5) (cost := 1)
    · rfl
    apply Reaches.next (steps := 8) (cells := 4) (cost := 1)
    · rfl
    apply Reaches.next (steps := 7) (cells := 4) (cost := 0)
    · rfl
    apply Reaches.next (steps := 6) (cells := 4) (cost := 0)
    · rfl
    apply Reaches.next (steps := 5) (cells := 3) (cost := 1)
    · rfl
    apply Reaches.next (steps := 4) (cells := 2) (cost := 1)
    · rfl
    apply Reaches.next (steps := 3) (cells := 1) (cost := 1)
    · rfl
    apply Reaches.next (steps := 2) (cells := 1) (cost := 0)
    · rfl
    apply Reaches.next (steps := 1) (cells := 1) (cost := 0)
    · rfl
    refine Reaches.next (steps := 0) (cells := 0) (cost := 1) ?_ .refl
    rfl

theorem PureFunction.composition_associative (first : PureFunction a b) (middle : PureFunction b c)
    (last : PureFunction c d) (value : Checked a) :
    ((first.compose middle).compose last).meaning value = (first.compose (middle.compose last)).meaning value := rfl

theorem PureFunction.identity_left (function : PureFunction a b) (value : Checked a) :
    ((identity a).compose function).meaning value = function.meaning value := rfl

theorem PureFunction.identity_right (function : PureFunction a b) (value : Checked a) :
    (function.compose (identity b)).meaning value = function.meaning value := rfl

end Ral
