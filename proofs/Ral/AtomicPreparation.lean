import Ral.PureWorld
import Ral.ExecutionPath

namespace Ral.PureWorld

theorem function_reaches (function : PureFunction input output)
    (allowed : Native.Effects.codeAllowed permissions (Native.compile function.code) = true)
    (value : Checked input) (world : World store event) :
    Reaches (.evaluate (embed function.code allowed) (Environment.empty.cons value) .done) world
      (.returning (function.meaning value) .done) world (function.steps value) (function.cells value) := by
  have observed := function_executes function allowed value world 0 0
  simp only [Nat.add_zero] at observed
  obtain ⟨steps, cells, path, stepCount, cellCount⟩ := execute_success_path
    (function.steps value) (function.cells value) _ world (function.meaning value) world 0 0 observed
  simp only [Nat.add_zero] at stepCount cellCount
  subst steps
  subst cells
  exact path

end Ral.PureWorld

namespace Ral.AtomicPreparation

/-- One packed immutable state slot and a separate read-only request slot.
This is sequential local publication, not a DB transaction or external rollback. -/
def input (world : World [state, request] event) : Checked (.product state request) :=
  .pair (world.memory .zero) (world.memory (.successor .zero))

def commit (world : World [state, request] event) (next : Checked state) : World [state, request] event :=
  { world with memory := Environment.update world.memory .zero next }

def argument (state request : Ty) : Term [state, request] event [] (.product state request) :=
  .pair (.get .zero) (.get (.successor .zero))

def finish (state request result : Ty) :
    Term [state, request] event [.unit, .product state result] result :=
  .second (.variable (.successor .zero))

def body (state request result : Ty) : Term [state, request] event [.product state result] result :=
  .bind (.put .zero (.first (.variable .zero))) (finish state request result)

def code (function : PureFunction (.product state request) (.product state result))
    (allowed : Native.Effects.codeAllowed PureWorld.permissions (Native.compile function.code) = true) :
    Term [state, request] event [] result :=
  .bind (.call (PureWorld.embed function.code allowed) (argument state request)) (body state request result)

def beforePut (value : Checked (.product state result)) : Control [state, request] event result :=
  .returning value.parts.1
    (.put .zero (.bind (Environment.empty.cons value) (finish state request result) .done))

def afterPut (value : Checked (.product state result)) : Control [state, request] event result :=
  .returning .unit (.bind (Environment.empty.cons value) (finish state request result) .done)

theorem argument_path (world : World [state, request] event) :
    Reaches (.evaluate (argument state request) Environment.empty .done) world
      (.returning (input world) .done) world 5 3 := by
  refine .next (cost := 1) (by rfl) ?_
  refine .next (cost := 0) (by rfl) ?_
  refine .next (cost := 1) (by rfl) ?_
  refine .next (cost := 0) (by rfl) ?_
  exact .next (cost := 1) (by rfl) .refl

theorem body_prefix (value : Checked (.product state result)) (world : World [state, request] event) :
    Reaches (.evaluate (body state request result) (Environment.empty.cons value) .done) world
      (beforePut value) world 5 3 := by
  refine .next (cost := 1) (by rfl) ?_
  refine .next (cost := 1) (by rfl) ?_
  refine .next (cost := 1) (by rfl) ?_
  refine .next (cost := 0) (by rfl) ?_
  exact .next (cost := 0) (by rfl) .refl

theorem publication_step (value : Checked (.product state result)) (world : World [state, request] event) :
    step (beforePut value) world = .next (afterPut value) (commit world value.parts.1) 2 := rfl

theorem finish_path (value : Checked (.product state result)) (world : World [state, request] event) :
    Reaches (afterPut value) world (.returning value.parts.2 .done) world 4 2 := by
  refine .next (cost := 1) (by rfl) ?_
  refine .next (cost := 1) (by rfl) ?_
  refine .next (cost := 0) (by rfl) ?_
  exact .next (cost := 0) (by rfl) .refl

theorem body_path (value : Checked (.product state result)) (world : World [state, request] event) :
    Reaches (.evaluate (body state request result) (Environment.empty.cons value) .done) world
      (.returning value.parts.2 .done) (commit world value.parts.1) 10 7 := by
  exact (body_prefix value world).trans
    (.next (publication_step value world) (finish_path value (commit world value.parts.1)))

theorem call_path (function : PureFunction (.product state request) (.product state result))
    (allowed : Native.Effects.codeAllowed PureWorld.permissions (Native.compile function.code) = true)
    (world : World [state, request] event) :
    Reaches (.evaluate (.call (PureWorld.embed function.code allowed) (argument state request)) Environment.empty .done)
      world (.returning (function.meaning (input world)) .done) world
      (function.steps (input world) + 7) (function.cells (input world) + 5) := by
  have stepCount : 5 + function.steps (input world) + 2 = function.steps (input world) + 7 := by omega
  have cellCount : 3 + function.cells (input world) + 2 = function.cells (input world) + 5 := by omega
  simpa only [stepCount, cellCount] using
    (argument_path world).call (PureWorld.function_reaches function allowed (input world) world)

theorem publication_prefix (function : PureFunction (.product state request) (.product state result))
    (allowed : Native.Effects.codeAllowed PureWorld.permissions (Native.compile function.code) = true)
    (world : World [state, request] event) :
    Reaches (.evaluate (code function allowed) Environment.empty .done) world
      (beforePut (function.meaning (input world))) world
      (function.steps (input world) + 14) (function.cells (input world) + 10) := by
  have initial := (call_path function allowed world).append
    (.bind Environment.empty (body state request result) .done)
  have rest := Reaches.next
    (state := .returning (function.meaning (input world))
      (.bind Environment.empty (body state request result) .done))
    (world := world) (cost := 1) (by rfl)
    (body_prefix (function.meaning (input world)) world)
  have joined := initial.trans rest
  simpa [Control.append, Continuation.append, Nat.add_assoc] using
    (Reaches.next (state := .evaluate (code function allowed) Environment.empty .done)
      (cost := 1) (by rfl) joined)

theorem committed_prefix (function : PureFunction (.product state request) (.product state result))
    (allowed : Native.Effects.codeAllowed PureWorld.permissions (Native.compile function.code) = true)
    (world : World [state, request] event) :
    Reaches (.evaluate (code function allowed) Environment.empty .done) world
      (afterPut (function.meaning (input world))) (commit world (function.meaning (input world)).parts.1)
      (function.steps (input world) + 15) (function.cells (input world) + 12) := by
  simpa only [Nat.add_assoc] using (publication_prefix function allowed world).trans
    (Reaches.next (publication_step (function.meaning (input world)) world) .refl)

theorem path (function : PureFunction (.product state request) (.product state result))
    (allowed : Native.Effects.codeAllowed PureWorld.permissions (Native.compile function.code) = true)
    (world : World [state, request] event) :
    Reaches (.evaluate (code function allowed) Environment.empty .done) world
      (.returning (function.meaning (input world)).parts.2 .done)
      (commit world (function.meaning (input world)).parts.1)
      (function.steps (input world) + 19) (function.cells (input world) + 14) := by
  simpa [code, Nat.add_assoc] using
    (call_path function allowed world).bind (body_path (function.meaning (input world)) world)

theorem executes (function : PureFunction (.product state request) (.product state result))
    (allowed : Native.Effects.codeAllowed PureWorld.permissions (Native.compile function.code) = true)
    (world : World [state, request] event) (extraSteps extraCells : Nat) :
    evaluate (function.steps (input world) + 19 + extraSteps) (function.cells (input world) + 14 + extraCells)
      (code function allowed) Environment.empty world =
      .success (function.meaning (input world)).parts.2
        (commit world (function.meaning (input world)).parts.1) extraSteps extraCells :=
  (path function allowed world).execute

/-- Zero steps just before publication leaves the entire old packed value. -/
theorem before_put_exhaustion (function : PureFunction (.product state request) (.product state result))
    (allowed : Native.Effects.codeAllowed PureWorld.permissions (Native.compile function.code) = true)
    (world : World [state, request] event) :
    evaluate (function.steps (input world) + 14) (function.cells (input world) + 14)
      (code function allowed) Environment.empty world = .resource .steps world 0 4 := by
  simpa [evaluate, execute, beforePut, Nat.add_assoc] using
    (publication_prefix function allowed world).execute_prefix (extraSteps := 0) (extraCells := 4)

/-- A resource error after publication does not roll back the packed successor. -/
theorem after_put_exhaustion (function : PureFunction (.product state request) (.product state result))
    (allowed : Native.Effects.codeAllowed PureWorld.permissions (Native.compile function.code) = true)
    (world : World [state, request] event) :
    evaluate (function.steps (input world) + 15) (function.cells (input world) + 14)
      (code function allowed) Environment.empty world =
      .resource .steps (commit world (function.meaning (input world)).parts.1) 0 2 := by
  simpa [evaluate, execute, afterPut, Nat.add_assoc] using
    (committed_prefix function allowed world).execute_prefix (extraSteps := 0) (extraCells := 2)

/-- The two-cell publication is refused wholly; one remaining cell cannot publish
part of an immutable packed value. This is not a claim about external file writes. -/
theorem publication_credit_refusal (function : PureFunction (.product state request) (.product state result))
    (allowed : Native.Effects.codeAllowed PureWorld.permissions (Native.compile function.code) = true)
    (world : World [state, request] event) :
    evaluate (function.steps (input world) + 19) (function.cells (input world) + 11)
      (code function allowed) Environment.empty world = .resource .cells world 4 1 := by
  simpa [evaluate, execute, beforePut, step, Nat.add_assoc] using
    (publication_prefix function allowed world).execute_prefix (extraSteps := 5) (extraCells := 1)

theorem commit_events (world : World [state, request] event) (next : Checked state) :
    (commit world next).eventsRev = world.eventsRev := rfl

theorem commit_state (world : World [state, request] event) (next : Checked state) :
    (commit world next).memory .zero = next := by simp [commit, Environment.update, Environment.cons]

theorem commit_request (world : World [state, request] event) (next : Checked state) :
    (commit world next).memory (.successor .zero) = world.memory (.successor .zero) := by
  simp [commit, Environment.update, Environment.cons]

end Ral.AtomicPreparation
