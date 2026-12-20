import Ral.Safety

namespace Ral

/-- Append a continuation without changing any already-bound lexical environment. -/
def Continuation.append (first : Continuation store event a b) (last : Continuation store event b c) :
    Continuation store event a c :=
  match first with
  | .done => last
  | .bind env body next => .bind env body (next.append last)
  | .successor next => .successor (next.append last)
  | .pairFirst env body next => .pairFirst env body (next.append last)
  | .pairSecond value next => .pairSecond value (next.append last)
  | .first next => .first (next.append last)
  | .second next => .second (next.append last)
  | .left next => .left (next.append last)
  | .right next => .right (next.append last)
  | .cases env lhs rhs next => .cases env lhs rhs (next.append last)
  | .natCount env initial body next => .natCount env initial body (next.append last)
  | .natInitial count env body next => .natInitial count env body (next.append last)
  | .natNext count index env body next => .natNext count index env body (next.append last)
  | .roll next => .roll (next.append last)
  | .unroll next => .unroll (next.append last)
  | .fold env body next => .fold env body (next.append last)
  | .foldApply env body next => .foldApply env body (next.append last)
  | .mapPair root rhs value env body next => .mapPair root rhs value env body (next.append last)
  | .call body next => .call body (next.append last)
  | .put address next => .put address (next.append last)
  | .emit next => .emit (next.append last)

def Control.append (control : Control store event a) (last : Continuation store event a b) :
    Control store event b :=
  match control with
  | .evaluate term env next => .evaluate term env (next.append last)
  | .returning value next => .returning value (next.append last)
  | .natLoop count index value env body next => .natLoop count index value env body (next.append last)
  | .map root description value env body next => .map root description value env body (next.append last)

theorem step_append (control : Control store event a) (last : Continuation store event a b)
    (transition : step control world = .next next final cost) :
    step (control.append last) world = .next (next.append last) final cost := by
  cases control with
  | evaluate term env rest =>
    cases term <;> simp only [step] at transition <;> cases transition <;> rfl
  | returning value rest =>
    cases rest <;> simp only [step] at transition <;> try (split at transition)
    all_goals cases transition <;> simp_all [step, Control.append, Continuation.append]
  | natLoop count index value env body rest =>
    cases count <;> simp only [step] at transition <;> cases transition <;> rfl
  | map root description value env body rest =>
    cases description <;> simp only [step] at transition <;> try (split at transition)
    all_goals cases transition <;> simp_all [step, Control.append, Continuation.append] <;> rfl

/-- Finite successful transition prefixes of the actual machine, with additive costs. -/
inductive Reaches {store : List Ty} {event result : Ty} : Control store event result → World store event →
    Control store event result → World store event → Nat → Nat → Prop where
  | refl {state : Control store event result} {world : World store event} :
      Reaches state world state world 0 0
  | next {state next target : Control store event result} {world final targetWorld : World store event}
      {cost steps cells : Nat} (transition : step state world = .next next final cost)
      (rest : Reaches next final target targetWorld steps cells) :
      Reaches state world target targetWorld (steps + 1) (cells + cost)

theorem Reaches.trans (first : Reaches start world middle middleWorld steps₁ cells₁)
    (last : Reaches middle middleWorld target final steps₂ cells₂) :
    Reaches start world target final (steps₁ + steps₂) (cells₁ + cells₂) := by
  induction first with
  | refl => simpa using last
  | next transition rest ih =>
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using Reaches.next transition (ih last)

theorem Reaches.append {start target : Control store event result}
    (path : Reaches start world target final steps cells)
    (last : Continuation store event result output) :
    Reaches (start.append last) world (target.append last) final steps cells := by
  induction path with
  | refl => exact .refl
  | next transition rest ih => exact .next (step_append _ last transition) ih

theorem execute_next {state : Control store event result} (transition : step state world = .next next final cost) :
    execute (steps + 1) (cells + cost) state world = execute steps cells next final := by
  cases state with
  | evaluate term env rest => simp [execute, transition]
  | returning value rest =>
    cases rest <;> try simp [execute, transition]
    simp [step] at transition
  | natLoop count index value env body rest => simp [execute, transition]
  | map root description value env body rest => simp [execute, transition]

theorem Reaches.execute_prefix (path : Reaches start world target final steps cells) :
    execute (steps + extraSteps) (cells + extraCells) start world =
      execute extraSteps extraCells target final := by
  induction path with
  | refl => simp
  | next transition rest ih =>
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using (execute_next transition).trans ih

theorem Reaches.execute (path : Reaches start world (.returning value .done) final steps cells) :
    execute (steps + extraSteps) (cells + extraCells) start world =
      .success value final extraSteps extraCells := by
  simpa [Ral.execute] using path.execute_prefix (extraSteps := extraSteps) (extraCells := extraCells)

theorem Reaches.bind {term : Term store event context a} {body : Term store event (a :: context) b}
    {env : Environment context}
    (first : Reaches (.evaluate term env .done) world (.returning value .done) middle steps₁ cells₁)
    (last : Reaches (.evaluate body (Environment.cons value env) .done) middle (.returning output .done) final steps₂ cells₂) :
    Reaches (.evaluate (.bind term body) env .done) world (.returning output .done) final
      (steps₁ + steps₂ + 2) (cells₁ + cells₂ + 2) := by
  have first' := first.append (.bind env body .done)
  have joined := first'.trans (Reaches.next (by rfl) last)
  simpa [Control.append, Continuation.append, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    using Reaches.next (by rfl) joined

theorem Reaches.call {arg : Term store event context a} {body : Term store event [a] b}
    {env : Environment context}
    (argument : Reaches (.evaluate arg env .done) world (.returning value .done) middle steps₁ cells₁)
    (function : Reaches (.evaluate body (Environment.cons value Environment.empty) .done) middle
      (.returning output .done) final steps₂ cells₂) :
    Reaches (.evaluate (.call body arg) env .done) world (.returning output .done) final
      (steps₁ + steps₂ + 2) (cells₁ + cells₂ + 2) := by
  have argument' := argument.append (.call body .done)
  have joined := argument'.trans (Reaches.next (by rfl) function)
  simpa [Control.append, Continuation.append, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    using Reaches.next (by rfl) joined

end Ral
