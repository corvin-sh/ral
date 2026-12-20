namespace Ral.ProofNative.Source.Invocation

/-- The state includes the shared world; a failed action returns the world it reached. -/
abbrev Action (V W : Type) := W → Except String V × W
abbrev Frame (V : Type) := List (String × V)

/-- Source evaluation: left-to-right, with no later argument after an error. -/
def evalArgs {V W : Type} : List (Action V W) → W → Except String (List V) × W
  | [], w => (.ok [], w)
  | arg :: rest, w =>
    match arg w with
    | (.error e, w') => (.error e, w')
    | (.ok v, w') =>
      match evalArgs rest w' with
      | (.error e, w'') => (.error e, w'')
      | (.ok vs, w'') => (.ok (v :: vs), w'')

/-- Arity is checked before any argument effects. The body receives a fresh,
ordered parameter frame, while all reference handles remain values referring
into the same shared world. There is no copy-out of the activation frame. -/
def invoke {V W : Type} (params : List String) (args : List (Action V W))
    (body : List (String × V) → Action V W) : Action V W := fun w =>
  if params.length != args.length then (.error "call: arity mismatch", w)
  else
    match evalArgs args w with
    | (.error e, w') => (.error e, w')
    | (.ok vs, w') => body (List.zip params vs) w'

/-- A separate abstract machine keeps pending arguments, reversed evaluated
values, the current locals and a stack of saved caller frames. -/
inductive Phase (V : Type) where
  | arguments
  | execute
  | returning (result : Except String V)
  | halted (result : Except String V)

structure Machine (V W : Type) where
  locals : Frame V
  stack : List (Frame V)
  world : W
  pending : List (Action V W)
  valuesRev : List V
  phase : Phase V

/-- This step does not infer a body from a declaration: the caller supplies it.
The first argument failure skips activation, and a body failure still pops the
saved caller frame without rolling back the shared world. -/
inductive Step {V W : Type} (params : List String)
    (body : Frame V → Action V W) : Machine V W → Machine V W → Prop where
  | argOk (locals : Frame V) (stack : List (Frame V)) (w w' : W) (arg : Action V W)
      (rest : List (Action V W)) (rev : List V) (v : V)
      (h : arg w = (.ok v, w')) :
      Step params body ⟨locals, stack, w, arg :: rest, rev, .arguments⟩
        ⟨locals, stack, w', rest, v :: rev, .arguments⟩
  | argError (locals : Frame V) (stack : List (Frame V)) (w w' : W) (arg : Action V W)
      (rest : List (Action V W)) (rev : List V) (e : String)
      (h : arg w = (.error e, w')) :
      Step params body ⟨locals, stack, w, arg :: rest, rev, .arguments⟩
        ⟨locals, stack, w', [], rev, .returning (.error e)⟩
  | activate (locals : Frame V) (stack : List (Frame V)) (w : W) (rev : List V) :
      Step params body ⟨locals, stack, w, [], rev, .arguments⟩
        ⟨List.zip params rev.reverse, locals :: stack, w, [], rev, .execute⟩
  | execute (locals : Frame V) (stack : List (Frame V)) (w w' : W) (rev : List V)
      (result : Except String V) (h : body locals w = (result, w')) :
      Step params body ⟨locals, stack, w, [], rev, .execute⟩
        ⟨locals, stack, w', [], rev, .returning result⟩
  | restore (locals saved : Frame V) (stack : List (Frame V)) (w : W)
      (rev : List V) (result : Except String V) :
      Step params body ⟨locals, saved :: stack, w, [], rev, .returning result⟩
        ⟨saved, stack, w, [], rev, .halted result⟩
  | abort (locals : Frame V) (w : W) (rev : List V) (e : String) :
      Step params body ⟨locals, [], w, [], rev, .returning (.error e)⟩
        ⟨locals, [], w, [], rev, .halted (.error e)⟩

inductive Steps {V W : Type} (params : List String)
    (body : Frame V → Action V W) : Machine V W → Machine V W → Prop where
  | refl : Steps params body state state
  | cons : Step params body a b → Steps params body b c → Steps params body a c

/-- Deterministic evaluator of the machine's argument transitions, independent
of the source evaluator's forward-list recursion. -/
def collect {V W : Type} : List (Action V W) → List V → W → Except String (List V) × W
  | [], rev, w => (.ok rev.reverse, w)
  | arg :: rest, rev, w =>
    match arg w with
    | (.error e, w') => (.error e, w')
    | (.ok v, w') => collect rest (v :: rev) w'

/-- Full operational call: save the caller, evaluate, activate, execute, pop.
An arity mismatch does not enter the machine or evaluate any argument. -/
def operational {V W : Type} (params : List String) (args : List (Action V W))
    (body : Frame V → Action V W) (caller : Frame V) (w : W) :
    Except String V × Frame V × W :=
  if params.length != args.length then (.error "call: arity mismatch", caller, w)
  else
    match collect args [] w with
    | (.error e, w') => (.error e, caller, w')
    | (.ok values, w') =>
      let saved := caller :: ([] : List (Frame V))
      let active := List.zip params values
      let (result, w'') := body active w'
      match saved with
      | callerFrame :: _ => (result, callerFrame, w'')
      | [] => (result, caller, w'')

private theorem collect_eq_eval {V W : Type} (args : List (Action V W))
    (rev : List V) (w : W) :
    collect args rev w =
      match evalArgs args w with
      | (.ok values, w') => (.ok (rev.reverse ++ values), w')
      | (.error e, w') => (.error e, w') := by
  induction args generalizing rev w with
  | nil => simp [collect, evalArgs]
  | cons arg rest ih =>
    cases h : arg w with
    | mk answer w' =>
      cases answer with
      | error e => simp [collect, evalArgs, h]
      | ok v =>
        simp only [collect, evalArgs, h]
        rw [ih]
        cases hrest : evalArgs rest w' with
        | mk outcome w'' =>
          cases outcome with
          | error e => simp
          | ok values => simp [List.reverse_cons, List.append_assoc]

/-- Every evaluated argument contributes exactly one transition; the first
failure ends the argument phase without touching any later action. -/
theorem collect_run {V W : Type} (params : List String)
    (body : Frame V → Action V W) (args : List (Action V W))
    (rev : List V) (w : W) (locals : Frame V) (stack : List (Frame V)) :
    ∃ t, Steps params body ⟨locals, stack, w, args, rev, .arguments⟩ t ∧
      match collect args rev w with
      | (.ok values, w') =>
          t = ⟨locals, stack, w', [], values.reverse, .arguments⟩
      | (.error e, w') =>
          ∃ seen, t = ⟨locals, stack, w', [], seen, .returning (.error e)⟩ := by
  induction args generalizing rev w with
  | nil =>
      refine ⟨_, .refl, ?_⟩
      simp [collect]
  | cons arg rest ih =>
      cases h : arg w with
      | mk answer w' =>
        cases answer with
        | error e =>
            refine ⟨_, .cons (.argError _ _ _ _ _ _ _ _ h) .refl, ?_⟩
            simp [collect, h]
        | ok value =>
            obtain ⟨t, run, post⟩ := ih (value :: rev) w'
            refine ⟨t, .cons (.argOk _ _ _ _ _ _ _ _ h) run, ?_⟩
            simpa only [collect, h] using post

private theorem appendSteps {V W : Type} {params : List String}
    {body : Frame V → Action V W} {a b c : Machine V W}
    (first : Steps params body a b) (second : Steps params body b c) :
    Steps params body a c := by
  induction first with
  | refl => exact second
  | cons step _ ih => exact .cons step (ih second)

/-- The alternate machine and source call agree for every supplied executable
body, both on errors and on the entire retained shared world. -/
theorem operational_eq_invoke {V W : Type} (params : List String)
    (args : List (Action V W)) (body : Frame V → Action V W)
    (caller : Frame V) (w : W) :
    operational params args body caller w =
      ((invoke params args body w).1, caller, (invoke params args body w).2) := by
  by_cases arity : params.length != args.length
  · simp [operational, invoke, arity]
  · simp only [operational, invoke, arity]
    rw [collect_eq_eval args [] w]
    cases h : evalArgs args w with
    | mk result world =>
      cases result with
      | error e => simp
      | ok values => simp

/-- A mismatch fails without running an operand or modifying shared state. -/
theorem arity_failure {V W : Type} (params : List String)
    (args : List (Action V W)) (body : Frame V → Action V W) (w : W)
    (h : params.length ≠ args.length) :
    invoke params args body w = (.error "call: arity mismatch", w) := by
  simp [invoke, h]

/-- A first failed operand retains precisely its reached world. -/
theorem first_argument_error {V W : Type} (params : List String)
    (arg : Action V W) (rest : List (Action V W)) (body : Frame V → Action V W)
    (w w' : W) (e : String) (arity : params.length = (arg :: rest).length)
    (failed : arg w = (.error e, w')) :
    invoke params (arg :: rest) body w = (.error e, w') := by
  simp [invoke, arity, evalArgs, failed]

/-- No call-frame rollback of effects or error when the body fails. -/
theorem body_error {V W : Type} (params : List String)
    (args : List (Action V W)) (body : Frame V → Action V W)
    (w w' w'' : W) (values : List V) (e : String)
    (arity : params.length = args.length)
    (arguments : evalArgs args w = (.ok values, w'))
    (failed : body (List.zip params values) w' = (.error e, w'')) :
    invoke params args body w = (.error e, w'') := by
  simp [invoke, arity, arguments, failed]

/-- Project the machine's result after popping its saved caller frame. -/
def machine {V W : Type} (params : List String) (args : List (Action V W))
    (body : List (String × V) → Action V W) : Action V W := fun w =>
  let (result, _, shared) := operational params args body [] w
  (result, shared)

/-- The operational machine agrees with source calls for every executable
body, including nested calls and failed prefixes. -/
theorem agreement {V W : Type} (params : List String)
    (args : List (Action V W)) (body : List (String × V) → Action V W) :
    machine params args body = invoke params args body := by
  funext w
  have h := operational_eq_invoke params args body [] w
  simp [machine, h]

/-- For every well-arity call the explicit machine reaches a halted state
with the original caller frame and exactly the source result and shared world.
In the failed-argument case it never takes `activate` or `execute`. -/
theorem machine_steps {V W : Type} (params : List String)
    (args : List (Action V W)) (body : Frame V → Action V W)
    (caller : Frame V) (w : W) (arity : params.length = args.length) :
    ∃ rev, Steps params body
      ⟨caller, [], w, args, [], .arguments⟩
      ⟨caller, [], (invoke params args body w).2, [], rev,
        .halted (invoke params args body w).1⟩ := by
  obtain ⟨t, run, post⟩ := collect_run params body args [] w caller []
  cases h : collect args [] w with
  | mk outcome state =>
    cases outcome with
    | error e =>
        simp only [h] at post
        obtain ⟨seen, rfl⟩ := post
        have result : invoke params args body w = (.error e, state) := by
          rw [← agreement]
          simp [machine, operational, arity, h]
        refine ⟨seen, ?_⟩
        simpa [result] using appendSteps run
          (.cons (.abort caller state seen e) .refl)
    | ok values =>
        simp only [h] at post
        subst t
        cases hb : body (List.zip params values) state with
        | mk result reached =>
            have returned : invoke params args body w = (result, reached) := by
              rw [← agreement]
              simp [machine, operational, arity, h, hb]
            refine ⟨values.reverse, ?_⟩
            simpa [returned] using appendSteps run
              (.cons (.activate caller [] state values.reverse)
                (.cons (.execute (List.zip params values.reverse.reverse) [caller] state reached
                  values.reverse result (by simpa using hb))
                  (.cons (.restore (List.zip params values.reverse.reverse) caller [] reached
                    values.reverse result) .refl)))

/-- A nested inner call retains its reached shared world when the outer
activation restores its own caller locals, including on failure. -/
theorem nested_calls {V W : Type} (outer inner : List String)
    (outerArgs innerArgs : List (Action V W))
    (outerBody : Frame V → Frame V → Action V W) :
    machine outer outerArgs (fun frame =>
      machine inner innerArgs (outerBody frame)) =
    invoke outer outerArgs (fun frame =>
      invoke inner innerArgs (outerBody frame)) := by
  rw [agreement]
  congr 1
  funext frame
  exact agreement inner innerArgs (outerBody frame)

/-- Lookup of activation locals uses the first matching binding. -/
def lookup {V : Type} (key : String) : Frame V → Option V
  | [] => none
  | (name, value) :: rest => if name == key then some value else lookup key rest

/-- If formal names are distinct, each value is found under exactly its
parameter name: no earlier parameter can shadow this binding. -/
theorem lookup_parameter {V : Type} (params : List String) (values : List V)
    (unique : params.Nodup) (same : params.length = values.length)
    (i : Fin params.length) :
    lookup params[i] (List.zip params values) = some (values.get ⟨i.val, by omega⟩) := by
  induction params generalizing values with
  | nil => exact i.elim0
  | cons name tail ih =>
    cases values with
    | nil => simp at same
    | cons value others =>
      simp only [List.length_cons, Nat.succ.injEq] at same
      have fresh : name ∉ tail := (List.nodup_cons.mp unique).1
      have nodup : tail.Nodup := (List.nodup_cons.mp unique).2
      cases i with
      | mk index bound =>
        cases index with
        | zero => simp [lookup]
        | succ k =>
          have hk : k < tail.length := Nat.lt_of_succ_lt_succ bound
          have ne : name ≠ tail[k] := by
            intro eq
            apply fresh
            rw [eq]
            exact List.getElem_mem hk
          simpa [lookup, ne, List.zip] using ih others nodup same ⟨k, hk⟩

end Ral.ProofNative.Source.Invocation
