import Ral.EffectPermissions
import Ral.Function

namespace Ral.PureWorld
open Native.Effects

/-- Syntactic silence is checked on the actual compiled code, not inferred from a name. -/
def permissions : Permissions := ⟨[], [], false⟩

private theorem andTrue {left right : Bool} (h : (left && right) = true) :
    left = true ∧ right = true := by
  simpa only [Bool.and_eq_true] using h

/-- Rebase only syntax whose actual target footprint is empty. No event coercion,
new primitive, optimization or normalization is performed. Semantic purity alone
need not imply this conservative syntactic condition (a dead emit may remain). -/
def embed (term : Term [] .unit context result)
    (allowed : codeAllowed permissions (Native.compile term) = true) :
    Term store event context result :=
  match term with
  | .variable address => .variable address
  | .literal value => .literal value
  | .bind value body => .bind
      (embed value (andTrue allowed).1)
      (embed body (andTrue allowed).2)
  | .successor value => .successor (embed value allowed)
  | .pair left right => .pair
      (embed left (andTrue allowed).1)
      (embed right (andTrue allowed).2)
  | .first value => .first (embed value allowed)
  | .second value => .second (embed value allowed)
  | .left value => .left (embed value allowed)
  | .right value => .right (embed value allowed)
  | .cases value left right => .cases
      (embed value (andTrue (andTrue allowed).1).1)
      (embed left (andTrue (andTrue allowed).1).2)
      (embed right (andTrue allowed).2)
  | .natFold count initial body => .natFold
      (embed count (andTrue (andTrue allowed).1).1)
      (embed initial (andTrue (andTrue allowed).1).2)
      (embed body (andTrue allowed).2)
  | .roll value => .roll (embed value allowed)
  | .unroll value => .unroll (embed value allowed)
  | .fold value body => .fold
      (embed value (andTrue allowed).1)
      (embed body (andTrue allowed).2)
  | .call function argument => .call
      (embed function (andTrue allowed).1)
      (embed argument (andTrue allowed).2)
  | .get address => nomatch address
  | .put address _ => nomatch address
  | .emit _ => False.elim (by simp [Native.compile, codeAllowed, permissions] at allowed)
  | .fail code => .fail code
termination_by structural term

theorem compile_embed (term : Term [] .unit context result)
    (allowed : codeAllowed permissions (Native.compile term) = true) :
    Native.compile (embed (store := store) (event := event) term allowed) = Native.compile term := by
  induction term <;> simp only [embed, Native.compile]
  case get address => exact nomatch address
  case put address value ih => exact nomatch address
  case emit value ih => simp [Native.compile, codeAllowed, permissions] at allowed
  all_goals simp_all
  all_goals rename_i value ih; exact ih allowed

def stepWithWorld (world : Native.World) : Native.StepResult → Native.StepResult
  | .next control _ cells => .next control world cells
  | .success value _ => .success value world
  | .failure code _ => .failure code world
  | .stuck _ => .stuck world

def outcomeWithWorld (world : Native.World) : Native.Outcome → Native.Outcome
  | .success value _ steps cells => .success value world steps cells
  | .failure code _ steps cells => .failure code world steps cells
  | .resource kind _ steps cells => .resource kind world steps cells
  | .stuck _ steps cells => .stuck world steps cells

/-- Actual transition bisimulation, including malformed effect-free targets. -/
theorem step_world (control : Native.Control) (first second : Native.World)
    (allowed : controlAllowed permissions control = true) :
    Native.step control second = stepWithWorld second (Native.step control first) := by
  cases control with
  | evaluate code env rest =>
    cases code with
    | load index =>
      cases h : Native.lookupValue env index <;> simp [Native.step, h, stepWithWorld]
    | get index => simp [controlAllowed, codeAllowed, readAllowed, permissions] at allowed
    | put index value => simp [controlAllowed, codeAllowed, writeAllowed, permissions] at allowed
    | emit value => simp [controlAllowed, codeAllowed, permissions] at allowed
    | _ => rfl
  | returning value rest =>
    cases rest with
    | put index next => simp [controlAllowed, continuationAllowed, writeAllowed, permissions] at allowed
    | emit next => simp [controlAllowed, continuationAllowed, permissions] at allowed
    | _ => cases value <;> rfl
  | natLoop remaining index value env body rest => cases remaining <;> rfl
  | map root description value env body rest => cases description <;> cases value <;> rfl

/-- Finite fuel induction preserves every outcome and both remaining budgets.
This theorem requires no unbudgeted normalization or uniform termination bound. -/
theorem execute_world (steps cells : Nat) (control : Native.Control)
    (first second : Native.World) (allowed : controlAllowed permissions control = true) :
    Native.execute steps cells control second =
      outcomeWithWorld second (Native.execute steps cells control first) := by
  induction steps generalizing cells control first second with
  | zero =>
    simp only [Native.execute_zero]
    cases Native.terminal control <;> simp [outcomeWithWorld]
  | succ steps ih =>
    simp only [Native.execute_succ]
    cases ht : Native.terminal control with
    | some value => rfl
    | none =>
      have safe := step_safe permissions control first allowed
      rw [step_world control first second allowed]
      cases hs : Native.step control first with
      | success => rfl
      | failure => rfl
      | stuck => rfl
      | next next final cost =>
        rw [hs] at safe
        simp only [stepWithWorld]
        by_cases admitted : cost ≤ cells
        · simp only [admitted, ite_true]
          exact ih (cells - cost) next final second safe.allowed
        · simp [admitted, outcomeWithWorld]

/-- Erasing proof fields does not identify distinct typed environments. -/
theorem environment_injective {left right : Environment context}
    (same : Native.eraseEnvironment left = Native.eraseEnvironment right) : @left = @right := by
  induction context with
  | nil => funext type address; exact nomatch address
  | cons head rest ih =>
    change (left .zero).val :: Native.eraseEnvironment (fun v => left (.successor v)) =
      (right .zero).val :: Native.eraseEnvironment (fun v => right (.successor v)) at same
    have parts := List.cons.inj same
    have tails := ih parts.2
    funext type address
    cases address with
    | zero => exact Subtype.ext parts.1
    | successor address => exact congrFun (congrFun tails _) address

theorem checkedList_injective {left right : List (Checked type)}
    (same : left.map Subtype.val = right.map Subtype.val) : left = right := by
  induction left generalizing right with
  | nil => cases right <;> simp_all
  | cons first rest ih =>
    cases right with
    | nil => cases same
    | cons second tail =>
      simp only [List.map_cons, List.cons.injEq] at same
      have heads : first = second := Subtype.ext same.1
      cases heads
      exact congrArg (List.cons first) (ih same.2)

theorem world_injective {left right : World store event}
    (same : Native.eraseWorld left = Native.eraseWorld right) : left = right := by
  have memory := congrArg Native.World.memory same
  have events := congrArg Native.World.eventsRev same
  have memoryEq := environment_injective memory
  have eventsEq := checkedList_injective events
  cases left
  cases right
  cases memoryEq
  cases eventsEq
  rfl

theorem outcome_injective {left right : Outcome store event result}
    (same : Native.eraseOutcome left = Native.eraseOutcome right) : left = right := by
  cases left with
  | success value world steps cells =>
    cases right with
    | success value' world' steps' cells' =>
      have ⟨hv, hw, hs, hc⟩ := Native.Outcome.success.inj same
      have values : value = value' := Subtype.ext hv
      have worlds := world_injective hw
      cases values; cases worlds; cases hs; cases hc
      rfl
    | failure => cases same
    | resource => cases same
  | failure code world steps cells =>
    cases right with
    | success => cases same
    | failure code' world' steps' cells' =>
      have ⟨he, hw, hs, hc⟩ := Native.Outcome.failure.inj same
      have worlds := world_injective hw
      cases he; cases worlds; cases hs; cases hc
      rfl
    | resource => cases same
  | resource kind world steps cells =>
    cases right with
    | success => cases same
    | failure => cases same
    | resource kind' world' steps' cells' =>
      have ⟨hk, hw, hs, hc⟩ := Native.Outcome.resource.inj same
      have worlds := world_injective hw
      cases hk; cases worlds; cases hs; cases hc
      rfl

/-- Transport the existing finite certificate, rather than assuming a new one. -/
theorem function_executes (function : PureFunction input output)
    (allowed : codeAllowed permissions (Native.compile function.code) = true)
    (value : Checked input) (world : World store event) (extraSteps extraCells : Nat) :
    evaluate (function.steps value + extraSteps) (function.cells value + extraCells)
      (embed function.code allowed) (Environment.empty.cons value) world =
      .success (function.meaning value) world extraSteps extraCells := by
  let initial : World [] .unit := ⟨Environment.empty, []⟩
  have original := Native.evaluate_preservation
    (function.steps value + extraSteps) (function.cells value + extraCells)
    function.code (Environment.empty.cons value) initial
  rw [function.executes] at original
  apply outcome_injective
  rw [← Native.evaluate_preservation, compile_embed]
  change Native.execute _ _ (.evaluate (Native.compile function.code)
    (Native.eraseEnvironment (Environment.empty.cons value)) .done) (Native.eraseWorld world) = _
  rw [execute_world _ _ _ (Native.eraseWorld initial) (Native.eraseWorld world)
    (by simpa [controlAllowed, continuationAllowed] using allowed)]
  change outcomeWithWorld (Native.eraseWorld world)
    (Native.evaluate _ _ (Native.compile function.code)
      (Native.eraseEnvironment (Environment.empty.cons value)) (Native.eraseWorld initial)) = _
  rw [original]
  rfl

end Ral.PureWorld
