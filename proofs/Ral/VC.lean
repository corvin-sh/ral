import Ral.PureTerm
import Ral.Budget
import Std.WP

namespace Ral.VC

open Lean.Order
open Std.WP

/-- Failures preserve the world and remaining abstract budgets in their postcondition. -/
inductive Fault where
  | failure (code : Nat)
  | resource (kind : Ral.Resource)

/-- Assertions observe the actual machine world and remaining abstract credits. -/
abbrev Pred (store : List Ty) (event : Ty) := World store event → Nat → Nat → Prop

variable {store : List Ty} {event result : Ty}

/-- All three outcomes are obligations; neither kind of failure implies success. -/
def satisfies (post : Checked result → Pred store event) (errors : Fault → Pred store event)
    (outcome : Outcome store event result) : Prop :=
  match outcome with
  | .success value world steps cells => post value world steps cells
  | .failure code world steps cells => errors (.failure code) world steps cells
  | .resource kind world steps cells => errors (.resource kind) world steps cells

instance controlWP : Std.WP.WP (Control store event result) (Checked result)
    (Pred store event) (Fault → Pred store event) where
  trans control := ⟨fun post errors world steps cells =>
    satisfies post errors (execute steps cells control world)⟩
  trans_monotone control := by
    intro post post' errors errors' he hp world steps cells h
    change satisfies post errors (execute steps cells control world) at h
    change satisfies post' errors' (execute steps cells control world)
    cases outcome : execute steps cells control world with
    | success value final stepsLeft cellsLeft =>
      simp only [outcome, satisfies] at h ⊢
      exact hp value final stepsLeft cellsLeft h
    | failure code final stepsLeft cellsLeft =>
      simp only [outcome, satisfies] at h ⊢
      exact he (.failure code) final stepsLeft cellsLeft h
    | resource kind final stepsLeft cellsLeft =>
      simp only [outcome, satisfies] at h ⊢
      exact he (.resource kind) final stepsLeft cellsLeft h

variable {control next : Control store event result} {world final : World store event}
variable {steps cells cost : Nat}
variable {pre : Pred store event} {post : Checked result → Pred store event}
variable {errors : Fault → Pred store event}

theorem wp_eq (control : Control store event result) (post : Checked result → Pred store event)
    (errors : Fault → Pred store event) (world : World store event) (steps cells : Nat) :
    wp control post errors world steps cells =
      satisfies post errors (execute steps cells control world) := rfl

theorem wp_sound (h : wp control post errors world steps cells) :
    satisfies post errors (execute steps cells control world) := h

theorem triple_sound (spec : Triple control pre post errors) (h : pre world steps cells) :
    satisfies post errors (execute steps cells control world) :=
  spec.le_wp world steps cells h

theorem evaluate_sound {context : List Ty} {term : Term store event context result}
    {env : Environment context}
    (spec : Triple (Control.evaluate term env .done) pre post errors) (h : pre world steps cells) :
    satisfies post errors (evaluate steps cells term env world) :=
  triple_sound spec h

/-- Admission uses exactly the source and outcome returned by the existing entry point. -/
theorem runRaw_sound {source : Raw} (execution : AdmittedExecution store event source)
    (ran : runRaw store event source steps cells world = .ok execution)
    {post : Checked execution.admitted.fst → Pred store event}
    (spec : Triple (Control.evaluate execution.admitted.snd.val Environment.empty .done) pre post errors)
    (h : pre world steps cells) :
    execution.admitted.snd.val.erase = source ∧
      satisfies post errors execution.outcome := by
  refine ⟨runRaw_source_exact execution, ?_⟩
  rw [runRaw_executes_checked execution ran]
  exact evaluate_sound spec h

/-- A completed computation consumes no credit, even when both budgets are zero. -/
theorem wp_done (value : Checked result) (post : Checked result → Pred store event)
    (errors : Fault → Pred store event) (world : World store event) (steps cells : Nat) :
    wp (Control.returning value .done) post errors world steps cells = post value world steps cells := by
  cases steps <;> rfl

/-- Only a genuinely nonterminal control refuses a zero step budget. -/
theorem wp_zero (nonterminal : ∀ value : Checked result, control ≠ .returning value .done) :
    wp control post errors world 0 cells = errors (.resource .steps) world 0 cells := by
  cases control with
  | evaluate term env rest => rfl
  | returning value rest =>
    cases rest <;> try rfl
    exact (nonterminal value rfl).elim
  | natLoop count index value env body rest => rfl
  | map root description value env body rest => rfl

theorem wp_evaluate_zero {context : List Ty} {type : Ty}
    (term : Term store event context type) (env : Environment context)
    (rest : Continuation store event type result) :
    wp (Control.evaluate term env rest) post errors world 0 cells =
      errors (.resource .steps) world 0 cells := rfl

/-- Complete one-step rule for any nonterminal machine control, including effects and folds. -/
theorem wp_step (nonterminal : ∀ value : Checked result, control ≠ .returning value .done) :
    wp control post errors world (steps + 1) cells =
      match step control world with
      | .success value reached => post value reached steps cells
      | .failure code reached => errors (.failure code) reached steps cells
      | .next next reached cost =>
        if cost ≤ cells then wp next post errors reached steps (cells - cost)
        else errors (.resource .cells) world steps cells := by
  cases control with
  | evaluate term env rest =>
    simp only [wp_eq, execute]
    split <;> simp_all [apply_ite, satisfies]
  | returning value rest =>
    cases rest <;> try (exact (nonterminal value rfl).elim)
    all_goals
      simp only [wp_eq, execute]
      split <;> simp_all [apply_ite, satisfies]
  | natLoop count index value env body rest =>
    simp only [wp_eq, execute]
    split <;> simp_all [apply_ite, satisfies]
  | map root description value env body rest =>
    simp only [wp_eq, execute]
    split <;> simp_all [apply_ite, satisfies]

/-- A successful transition consumes one step and its exact abstract cell charge. -/
theorem wp_next (transition : step control world = .next next final cost) :
    wp control post errors world (steps + 1) (cells + cost) =
      wp next post errors final steps cells := by
  simp only [wp_eq, execute_next transition]

/-- The failed transition does not commit its proposed world; the step was still consumed. -/
theorem wp_insufficient_cells (transition : step control world = .next next final cost)
    (short : cells < cost) :
    wp control post errors world (steps + 1) cells =
      errors (.resource .cells) world steps cells := by
  cases control with
  | evaluate term env rest => simp [wp_eq, execute, transition, Nat.not_le.mpr short, satisfies]
  | returning value rest =>
    cases rest <;> try simp [wp_eq, execute, transition, Nat.not_le.mpr short, satisfies]
    simp [step] at transition
  | natLoop count index value env body rest =>
    simp [wp_eq, execute, transition, Nat.not_le.mpr short, satisfies]
  | map root description value env body rest =>
    simp [wp_eq, execute, transition, Nat.not_le.mpr short, satisfies]

/-- Explicit failure keeps its reached world, not a rollback to an earlier one. -/
theorem wp_failure {code : Nat} (transition : step control world = .failure code final) :
    wp control post errors world (steps + 1) cells = errors (.failure code) final steps cells := by
  cases control with
  | evaluate term env rest => simp [wp_eq, execute, transition, satisfies]
  | returning value rest =>
    cases rest <;> try simp [wp_eq, execute, transition, satisfies]
    simp [step] at transition
  | natLoop count index value env body rest => simp [wp_eq, execute, transition, satisfies]
  | map root description value env body rest => simp [wp_eq, execute, transition, satisfies]

theorem wp_fail {context : List Ty} {type : Ty} (code : Nat) (env : Environment context)
    (rest : Continuation store event type result) :
    wp (Control.evaluate (.fail code) env rest) post errors world (steps + 1) cells =
      errors (.failure code) world steps cells := rfl

/-- Prefix composition also preserves later failure/resource observations exactly. -/
theorem wp_reaches (path : Reaches control world next final steps cells)
    (extraSteps extraCells : Nat) :
    wp control post errors world (steps + extraSteps) (cells + extraCells) =
      wp next post errors final extraSteps extraCells := by
  simp only [wp_eq, path.execute_prefix]

theorem wp_reaches_success {value : Checked result}
    (path : Reaches control world (.returning value .done) final steps cells)
    (extraSteps extraCells : Nat) :
    wp control post errors world (steps + extraSteps) (cells + extraCells) =
      post value final extraSteps extraCells := by
  rw [wp_reaches path, wp_done]

theorem wp_reaches_exact {value : Checked result}
    (path : Reaches control world (.returning value .done) final steps cells) :
    wp control post errors world steps cells = post value final 0 0 := by
  simpa only [Nat.add_zero] using wp_reaches_success (post := post) (errors := errors) path 0 0

/-- Uses the certified function's actual code and input-dependent abstract costs. -/
theorem wp_pureFunction {input output : Ty} (function : PureFunction input output)
    (value : Checked input) (post : Checked output → Pred [] .unit)
    (errors : Fault → Pred [] .unit) (world : World [] .unit) (extraSteps extraCells : Nat) :
    wp (Control.evaluate function.code (Environment.cons value Environment.empty) .done) post errors
      world (function.steps value + extraSteps) (function.cells value + extraCells) =
      post (function.meaning value) world extraSteps extraCells :=
  wp_reaches_success (function.correct value world) extraSteps extraCells

theorem wp_pureFunction_exact {input output : Ty} (function : PureFunction input output)
    (value : Checked input) (post : Checked output → Pred [] .unit)
    (errors : Fault → Pred [] .unit) (world : World [] .unit) :
    wp (Control.evaluate function.code (Environment.cons value Environment.empty) .done) post errors
      world (function.steps value) (function.cells value) = post (function.meaning value) world 0 0 :=
  wp_reaches_exact (function.correct value world)

theorem wp_pureTerm {context : List Ty} {type : Ty} (program : PureTerm context type)
    (env : Environment context) (post : Checked type → Pred [] .unit)
    (errors : Fault → Pred [] .unit) (world : World [] .unit) (extraSteps extraCells : Nat) :
    wp (Control.evaluate program.code env .done) post errors world
      ((program.run env).steps + extraSteps) ((program.run env).cells + extraCells) =
      post (program.run env).value world extraSteps extraCells :=
  wp_reaches_success (program.correct env world) extraSteps extraCells

/-- Native vcgen can use a certified summary without unfolding or trusting the
function implementation. Both surplus budgets remain observable. -/
theorem pureFunction_spec {input output : Ty} (function : PureFunction input output)
    (value : Checked input) (post : Checked output → Pred [] .unit)
    (errors : Fault → Pred [] .unit) :
    Triple (Control.evaluate function.code (Environment.cons value Environment.empty) .done)
      (fun world steps cells => ∃ extraSteps extraCells,
        steps = function.steps value + extraSteps ∧ cells = function.cells value + extraCells ∧
        post (function.meaning value) world extraSteps extraCells)
      post errors := by
  constructor
  intro world steps cells h
  obtain ⟨extraSteps, extraCells, rfl, rfl, established⟩ := h
  rw [wp_pureFunction]
  exact established

end Ral.VC
