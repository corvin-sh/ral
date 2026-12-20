import Ral.SequenceData

namespace Ral.PureTerm

open Library

def sequenceFoldRun (body : PureTerm (.sum .unit (.product item result) :: context) result)
    (env : Environment context) : List (Checked item) → PureResult result
  | [] =>
    let final := body.run (env.cons (.left .unit))
    ⟨final.value, final.steps + 5, final.cells + 4⟩
  | head :: tail =>
    let previous := sequenceFoldRun body env tail
    let final := body.run (env.cons (.right (.pair head previous.value)))
    ⟨final.value, previous.steps + final.steps + 9, previous.cells + final.cells + 8⟩

theorem sequenceFold_value (body : PureTerm (.sum .unit (.product item result) :: context) result)
    (env : Environment context) (initial : Checked result)
    (combine : Checked item → Checked result → Checked result)
    (empty : (body.run (env.cons (.left .unit))).value = initial)
    (cons : ∀ head acc, (body.run (env.cons (.right (.pair head acc)))).value = combine head acc)
    (values : List (Checked item)) :
    (sequenceFoldRun body env values).value = values.foldr combine initial := by
  induction values with
  | nil => exact empty
  | cons head tail ih =>
    change (body.run (env.cons (.right (.pair head (sequenceFoldRun body env tail).value)))).value = _
    rw [ih]
    exact cons head _

theorem sequenceFold_value_correct (body : PureTerm (.sum .unit (.product item result) :: context) result)
    (env : Environment context) (values : List (Checked item)) (world : World [] .unit) :
    Reaches (.returning (sequence values) (.fold env body.code .done)) world
      (.returning (sequenceFoldRun body env values).value .done) world
      (sequenceFoldRun body env values).steps (sequenceFoldRun body env values).cells := by
  induction values with
  | nil =>
    have enter : Reaches (.returning (sequence ([] : List (Checked item))) (.fold env body.code .done)) world
        (.evaluate body.code (env.cons (.left .unit)) .done) world 5 4 := by
      apply Reaches.next (steps := 4) (cells := 3) (cost := 1)
      · rfl
      apply Reaches.next (steps := 3) (cells := 2) (cost := 1)
      · rfl
      apply Reaches.next (steps := 2) (cells := 2) (cost := 0)
      · rfl
      apply Reaches.next (steps := 1) (cells := 1) (cost := 1)
      · rfl
      apply Reaches.next (steps := 0) (cells := 0) (cost := 1)
      · rfl
      exact Reaches.refl
    simpa only [sequenceFoldRun, Nat.add_comm] using enter.trans (body.correct _ world)
  | cons head tail ih =>
    let previous := sequenceFoldRun body env tail
    let nextEnv : Environment (.sum .unit (.product item result) :: context) :=
      env.cons (Checked.right (a := .unit) (.pair head previous.value))
    let rest : Continuation [] .unit result result :=
      .pairSecond head (.right (.foldApply
        (d := .sum (.constant .unit) (.product (.constant item) .recursive)) env body.code .done))
    have enter : Reaches (.returning (sequence (head :: tail)) (.fold env body.code .done)) world
        (.returning (sequence tail) (.fold env body.code rest))
        world 6 5 := by
      apply Reaches.next (steps := 5) (cells := 4) (cost := 1)
      · rfl
      apply Reaches.next (steps := 4) (cells := 3) (cost := 1)
      · rfl
      apply Reaches.next (steps := 3) (cells := 2) (cost := 1)
      · rfl
      apply Reaches.next (steps := 2) (cells := 2) (cost := 0)
      · rfl
      apply Reaches.next (steps := 1) (cells := 1) (cost := 1)
      · rfl
      apply Reaches.next (steps := 0) (cells := 0) (cost := 1)
      · rfl
      exact Reaches.refl
    have recursivePath := ih.append rest
    have leave : Reaches (.returning previous.value rest)
        world (.evaluate body.code nextEnv .done) world 3 3 := by
      apply Reaches.next (steps := 2) (cells := 2) (cost := 1)
      · rfl
      apply Reaches.next (steps := 1) (cells := 1) (cost := 1)
      · rfl
      apply Reaches.next (steps := 0) (cells := 0) (cost := 1)
      · rfl
      exact Reaches.refl
    have joined := ((enter.trans recursivePath).trans leave).trans (body.correct nextEnv world)
    have stepsEqual : 6 + previous.steps + 3 + (body.run nextEnv).steps =
        previous.steps + (body.run nextEnv).steps + 9 := by omega
    have cellsEqual : 5 + previous.cells + 3 + (body.run nextEnv).cells =
        previous.cells + (body.run nextEnv).cells + 8 := by omega
    simpa only [sequenceFoldRun, previous, nextEnv, stepsEqual, cellsEqual] using joined

def sequenceFold (value : PureTerm context (.list item))
    (body : PureTerm (.sum .unit (.product item result) :: context) result) : PureTerm context result where
  code := .fold value.code body.code
  run env :=
    let input := value.run env
    let output := sequenceFoldRun body env (sequenceValues input.value)
    ⟨output.value, input.steps + output.steps + 1, input.cells + output.cells + 1⟩
  correct := by
    intro env world
    have input := (value.correct env world).append (.fold env body.code .done)
    have output := sequenceFold_value_correct body env (sequenceValues (value.run env).value) world
    rw [sequence_sequenceValues] at output
    have joined := input.trans output
    exact Reaches.next (cost := 1) (by rfl) joined

end Ral.PureTerm
