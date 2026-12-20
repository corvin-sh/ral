import Ral.NativeCode

namespace Ral.Native

/-- Untyped storage uses checked lookup, never a default semantic value. -/
def lookupValue : List Value → Nat → Option Value
  | [], _ => none
  | value :: _, 0 => some value
  | _ :: rest, n + 1 => lookupValue rest n

def updateValue : List Value → Nat → Value → Option (List Value)
  | [], _, _ => none
  | _ :: rest, 0, value => some (value :: rest)
  | first :: rest, n + 1, value => (updateValue rest n value).map (first :: ·)

def asNat : Value → Option Nat
  | .nat n => some n
  | _ => none

def parts : Value → Option (Value × Value)
  | .pair first second => some (first, second)
  | _ => none

def branch : Value → Option (Sum Value Value)
  | .left value => some (.inl value)
  | .right value => some (.inr value)
  | _ => none

def unroll : Value → Option Value
  | .roll value => some value
  | _ => none

structure World where
  memory : List Value
  eventsRev : List Value := []
  deriving Repr, DecidableEq

inductive Continuation where
  | done
  | bind (env : List Value) (body : Code) (next : Continuation)
  | successor (next : Continuation)
  | pairFirst (env : List Value) (rhs : Code) (next : Continuation)
  | pairSecond (lhs : Value) (next : Continuation)
  | first (next : Continuation)
  | second (next : Continuation)
  | left (next : Continuation)
  | right (next : Continuation)
  | cases (env : List Value) (lhs rhs : Code) (next : Continuation)
  | natCount (env : List Value) (initial body : Code) (next : Continuation)
  | natInitial (count : Nat) (env : List Value) (body : Code) (next : Continuation)
  | natNext (remaining index : Nat) (env : List Value) (body : Code) (next : Continuation)
  | roll (next : Continuation)
  | unroll (next : Continuation)
  | fold (root : Shape) (env : List Value) (body : Code) (next : Continuation)
  | foldApply (env : List Value) (body : Code) (next : Continuation)
  | mapPair (root rhs : Shape) (rightValue : Value) (env : List Value) (body : Code)
      (next : Continuation)
  | call (function : Code) (next : Continuation)
  | put (address : Nat) (next : Continuation)
  | emit (next : Continuation)
  deriving Repr, DecidableEq

inductive Control where
  | evaluate (code : Code) (env : List Value) (rest : Continuation)
  | returning (value : Value) (rest : Continuation)
  | natLoop (remaining index : Nat) (value : Value) (env : List Value) (body : Code)
      (rest : Continuation)
  | map (root description : Shape) (value : Value) (env : List Value) (body : Code)
      (rest : Continuation)
  deriving Repr, DecidableEq

inductive StepResult where
  | next (control : Control) (world : World) (cells : Nat)
  | success (value : Value) (world : World)
  | failure (code : Nat) (world : World)
  | stuck (world : World)
  deriving Repr, DecidableEq

/-- The target executes lowered blocks, without reconstructing a typed source term. -/
def step (control : Control) (world : World) : StepResult :=
  match control with
  | .evaluate code env rest =>
    match code with
    | .load index =>
      match lookupValue env index with
      | some value => .next (.returning value rest) world 0
      | none => .stuck world
    | .literal value => .next (.returning value rest) world value.cells
    | .bind value body => .next (.evaluate value env (.bind env body rest)) world 1
    | .successor value => .next (.evaluate value env (.successor rest)) world 1
    | .pair first second => .next (.evaluate first env (.pairFirst env second rest)) world 1
    | .first value => .next (.evaluate value env (.first rest)) world 1
    | .second value => .next (.evaluate value env (.second rest)) world 1
    | .left value => .next (.evaluate value env (.left rest)) world 1
    | .right value => .next (.evaluate value env (.right rest)) world 1
    | .cases value lhs rhs => .next (.evaluate value env (.cases env lhs rhs rest)) world 1
    | .natFold count initial body => .next (.evaluate count env (.natCount env initial body rest)) world 1
    | .roll value => .next (.evaluate value env (.roll rest)) world 1
    | .unroll value => .next (.evaluate value env (.unroll rest)) world 1
    | .fold root value body => .next (.evaluate value env (.fold root env body rest)) world 1
    | .call function argument => .next (.evaluate argument env (.call function rest)) world 1
    | .get index =>
      match lookupValue world.memory index with
      | some value => .next (.returning value rest) world 0
      | none => .stuck world
    | .put index value => .next (.evaluate value env (.put index rest)) world 1
    | .emit value => .next (.evaluate value env (.emit rest)) world 1
    | .fail code => .failure code world
  | .returning value rest =>
    match rest with
    | .done => .success value world
    | .bind env body next => .next (.evaluate body (value :: env) next) world 1
    | .successor next =>
      match asNat value with
      | some n => .next (.returning (.nat (n + 1)) next) world 1
      | none => .stuck world
    | .pairFirst env rhs next => .next (.evaluate rhs env (.pairSecond value next)) world 1
    | .pairSecond lhs next => .next (.returning (.pair lhs value) next) world 1
    | .first next =>
      match parts value with
      | some values => .next (.returning values.1 next) world 0
      | none => .stuck world
    | .second next =>
      match parts value with
      | some values => .next (.returning values.2 next) world 0
      | none => .stuck world
    | .left next => .next (.returning (.left value) next) world 1
    | .right next => .next (.returning (.right value) next) world 1
    | .cases env lhs rhs next =>
      match branch value with
      | some (.inl x) => .next (.evaluate lhs (x :: env) next) world 1
      | some (.inr y) => .next (.evaluate rhs (y :: env) next) world 1
      | none => .stuck world
    | .natCount env initial body next =>
      match asNat value with
      | some n => .next (.evaluate initial env (.natInitial n env body next)) world 1
      | none => .stuck world
    | .natInitial count env body next => .next (.natLoop count 0 value env body next) world 0
    | .natNext remaining index env body next => .next (.natLoop remaining index value env body next) world 0
    | .roll next => .next (.returning (.roll value) next) world 1
    | .unroll next =>
      match unroll value with
      | some inner => .next (.returning inner next) world 0
      | none => .stuck world
    | .fold root env body next =>
      match unroll value with
      | some inner => .next (.map root root inner env body (.foldApply env body next)) world 1
      | none => .stuck world
    | .foldApply env body next => .next (.evaluate body (value :: env) next) world 1
    | .mapPair root rhs rightValue env body next =>
      .next (.map root rhs rightValue env body (.pairSecond value next)) world 1
    | .call function next => .next (.evaluate function [value] next) world 1
    | .put index next =>
      match updateValue world.memory index value with
      | some memory => .next (.returning .unit next) { world with memory } (index + 2)
      | none => .stuck world
    | .emit next => .next (.returning .unit next) { world with eventsRev := value :: world.eventsRev } 2
  | .natLoop remaining index value env body rest =>
    match remaining with
    | 0 => .next (.returning value rest) world 0
    | n + 1 =>
      .next (.evaluate body (.nat index :: value :: env) (.natNext n (index + 1) env body rest)) world 4
  | .map root description value env body rest =>
    match description with
    | .constant => .next (.returning value rest) world 0
    | .recursive => .next (.returning value (.fold root env body rest)) world 1
    | .sum lhs rhs =>
      match branch value with
      | some (.inl x) => .next (.map root lhs x env body (.left rest)) world 1
      | some (.inr y) => .next (.map root rhs y env body (.right rest)) world 1
      | none => .stuck world
    | .product lhs rhs =>
      match parts value with
      | some values =>
        .next (.map root lhs values.1 env body (.mapPair root rhs values.2 env body rest)) world 1
      | none => .stuck world

inductive Outcome where
  | success (value : Value) (world : World) (stepsLeft cellsLeft : Nat)
  | failure (code : Nat) (world : World) (stepsLeft cellsLeft : Nat)
  | resource (kind : Ral.Resource) (world : World) (stepsLeft cellsLeft : Nat)
  | stuck (world : World) (stepsLeft cellsLeft : Nat)
  deriving Repr, DecidableEq

def execute (steps cells : Nat) (control : Control) (world : World) : Outcome :=
  match control with
  | .returning value .done => .success value world steps cells
  | _ =>
    match steps with
    | 0 => .resource .steps world 0 cells
    | remaining + 1 =>
      match step control world with
      | .success value final => .success value final remaining cells
      | .failure code final => .failure code final remaining cells
      | .stuck final => .stuck final remaining cells
      | .next next final cost =>
        if cost ≤ cells then execute remaining (cells - cost) next final
        else .resource .cells world remaining cells

def evaluate (steps cells : Nat) (code : Code) (env : List Value) (world : World) : Outcome :=
  execute steps cells (.evaluate code env .done) world

/-- Enumerate a typed environment in its de Bruijn address order. -/
def eraseEnvironment : {context : List Ty} → Environment context → List Value
  | [], _ => []
  | _ :: _, env => (env .zero).val :: eraseEnvironment (fun v => env (.successor v))

@[simp] theorem eraseEnvironment_empty : eraseEnvironment Environment.empty = [] := rfl

@[simp] theorem eraseEnvironment_cons (value : Checked a) (env : Environment context) :
    eraseEnvironment (Environment.cons value env) = value.val :: eraseEnvironment env := rfl

@[simp] theorem lookupValue_erase (env : Environment context) (address : Var context type) :
    lookupValue (eraseEnvironment env) address.index = some (env address).val := by
  induction address with
  | zero => rfl
  | successor address ih =>
    exact ih (fun v => env (.successor v))

@[simp] theorem updateValue_erase (env : Environment context) (address : Var context type)
    (value : Checked type) :
    updateValue (eraseEnvironment env) address.index value.val =
      some (eraseEnvironment (Environment.update env address value)) := by
  induction address with
  | zero => rfl
  | successor address ih =>
    simp only [Var.index, eraseEnvironment, updateValue, Environment.update]
    rw [ih]
    rfl

@[simp] theorem asNat_erase (value : Checked .nat) : asNat value.val = some value.asNat := by
  rcases value with ⟨value, typed⟩
  cases typed
  rfl

@[simp] theorem parts_erase (value : Checked (.product a b)) :
    parts value.val = some (value.parts.1.val, value.parts.2.val) := by
  rcases value with ⟨value, typed⟩
  cases typed
  rfl

@[simp] theorem branch_erase (value : Checked (.sum a b)) :
    branch value.val = some (match value.branch with
      | .inl x => .inl x.val
      | .inr y => .inr y.val) := by
  rcases value with ⟨value, typed⟩
  cases typed <;> rfl

@[simp] theorem unroll_erase (value : Checked (.mu d)) :
    unroll value.val = some value.unroll.val := by
  rcases value with ⟨value, typed⟩
  cases typed
  rfl

def eraseWorld (world : Ral.World store event) : World :=
  ⟨eraseEnvironment world.memory, world.eventsRev.map Subtype.val⟩

def eraseContinuation : Ral.Continuation store event type result → Continuation
  | .done => .done
  | .bind env body next => .bind (eraseEnvironment env) (compile body) (eraseContinuation next)
  | .successor next => .successor (eraseContinuation next)
  | .pairFirst env rhs next => .pairFirst (eraseEnvironment env) (compile rhs) (eraseContinuation next)
  | .pairSecond lhs next => .pairSecond lhs.val (eraseContinuation next)
  | .first next => .first (eraseContinuation next)
  | .second next => .second (eraseContinuation next)
  | .left next => .left (eraseContinuation next)
  | .right next => .right (eraseContinuation next)
  | .cases env lhs rhs next => .cases (eraseEnvironment env) (compile lhs) (compile rhs) (eraseContinuation next)
  | .natCount env initial body next =>
    .natCount (eraseEnvironment env) (compile initial) (compile body) (eraseContinuation next)
  | .natInitial count env body next => .natInitial count (eraseEnvironment env) (compile body) (eraseContinuation next)
  | .natNext remaining index env body next =>
    .natNext remaining index (eraseEnvironment env) (compile body) (eraseContinuation next)
  | .roll next => .roll (eraseContinuation next)
  | .unroll next => .unroll (eraseContinuation next)
  | @Ral.Continuation.fold _ _ _ _ _ d env body next =>
    .fold (shape d) (eraseEnvironment env) (compile body) (eraseContinuation next)
  | .foldApply env body next => .foldApply (eraseEnvironment env) (compile body) (eraseContinuation next)
  | .mapPair root rhs rightValue env body next =>
    .mapPair (shape root) (shape rhs) rightValue.val (eraseEnvironment env) (compile body) (eraseContinuation next)
  | .call function next => .call (compile function) (eraseContinuation next)
  | .put address next => .put address.index (eraseContinuation next)
  | .emit next => .emit (eraseContinuation next)

def eraseControl : Ral.Control store event result → Control
  | .evaluate term env rest => .evaluate (compile term) (eraseEnvironment env) (eraseContinuation rest)
  | .returning value rest => .returning value.val (eraseContinuation rest)
  | .natLoop remaining index value env body rest =>
    .natLoop remaining index value.val (eraseEnvironment env) (compile body) (eraseContinuation rest)
  | .map root description value env body rest =>
    .map (shape root) (shape description) value.val (eraseEnvironment env) (compile body) (eraseContinuation rest)

def eraseStepResult : Ral.StepResult store event result → StepResult
  | .next control world cells => .next (eraseControl control) (eraseWorld world) cells
  | .success value world => .success value.val (eraseWorld world)
  | .failure code world => .failure code (eraseWorld world)

def eraseOutcome : Ral.Outcome store event result → Outcome
  | .success value world steps cells => .success value.val (eraseWorld world) steps cells
  | .failure code world steps cells => .failure code (eraseWorld world) steps cells
  | .resource kind world steps cells => .resource kind (eraseWorld world) steps cells

/-- Every source transition is one target transition, including its exact allocation charge. -/
theorem step_preservation (control : Ral.Control store event result) (world : Ral.World store event) :
    step (eraseControl control) (eraseWorld world) = eraseStepResult (Ral.step control world) := by
  cases control with
  | evaluate term env rest =>
    cases term <;>
      simp [Ral.step, step, compile, eraseControl, eraseContinuation, eraseStepResult, eraseWorld]
  | returning value rest =>
    cases rest <;>
      simp [Ral.step, step, eraseControl, eraseContinuation, eraseStepResult, eraseWorld,
        Checked.nat, Checked.pair, Checked.left, Checked.right, Checked.roll, Checked.unit]
    all_goals
      rcases value with ⟨value, typed⟩
      cases typed <;> rfl
  | natLoop remaining index value env body rest =>
    cases remaining <;>
      simp [Ral.step, step, eraseControl, eraseContinuation, eraseStepResult, Checked.nat]
  | map root description value env body rest =>
    cases description with
    | constant _ => rfl
    | recursive => rfl
    | sum lhs rhs =>
      rcases value with ⟨value, typed⟩
      cases typed <;> rfl
    | product lhs rhs =>
      rcases value with ⟨value, typed⟩
      cases typed <;> rfl

/-- Terminal controls are recognized before either abstract budget is charged. -/
def terminal : Control → Option Value
  | .returning value .done => some value
  | _ => none

def sourceTerminal : Ral.Control store event result → Option (Checked result)
  | .returning value .done => some value
  | _ => none

theorem terminal_erase (control : Ral.Control store event result) :
    terminal (eraseControl control) = (sourceTerminal control).map Subtype.val := by
  cases control with
  | returning value rest => cases rest <;> rfl
  | evaluate => rfl
  | natLoop => rfl
  | map => rfl

theorem execute_zero (control : Control) (world : World) (cells : Nat) :
    execute 0 cells control world =
      match terminal control with
      | some value => .success value world 0 cells
      | none => .resource .steps world 0 cells := by
  cases control with
  | returning value rest => cases rest <;> rfl
  | evaluate => rfl
  | natLoop => rfl
  | map => rfl

theorem source_execute_zero (control : Ral.Control store event result)
    (world : Ral.World store event) (cells : Nat) :
    Ral.execute 0 cells control world =
      match sourceTerminal control with
      | some value => .success value world 0 cells
      | none => .resource .steps world 0 cells := by
  cases control with
  | returning value rest => cases rest <;> rfl
  | evaluate => rfl
  | natLoop => rfl
  | map => rfl

theorem execute_succ (control : Control) (world : World) (steps cells : Nat) :
    execute (steps + 1) cells control world =
      match terminal control with
      | some value => .success value world (steps + 1) cells
      | none =>
        match step control world with
        | .success value final => .success value final steps cells
        | .failure code final => .failure code final steps cells
        | .stuck final => .stuck final steps cells
        | .next next final cost =>
          if cost ≤ cells then execute steps (cells - cost) next final
          else .resource .cells world steps cells := by
  cases control with
  | returning value rest => cases rest <;> rfl
  | evaluate => rfl
  | natLoop => rfl
  | map => rfl

theorem source_execute_succ (control : Ral.Control store event result)
    (world : Ral.World store event) (steps cells : Nat) :
    Ral.execute (steps + 1) cells control world =
      match sourceTerminal control with
      | some value => .success value world (steps + 1) cells
      | none =>
        match Ral.step control world with
        | .success value final => .success value final steps cells
        | .failure code final => .failure code final steps cells
        | .next next final cost =>
          if cost ≤ cells then Ral.execute steps (cells - cost) next final
          else .resource .cells world steps cells := by
  cases control with
  | returning value rest => cases rest <;> rfl
  | evaluate => rfl
  | natLoop => rfl
  | map => rfl

/-- Universal bounded preservation, not a certificate for selected programs. -/
theorem execute_preservation (steps cells : Nat) (control : Ral.Control store event result)
    (world : Ral.World store event) :
    execute steps cells (eraseControl control) (eraseWorld world) =
      eraseOutcome (Ral.execute steps cells control world) := by
  induction steps generalizing cells control world with
  | zero =>
    rw [execute_zero, source_execute_zero, terminal_erase]
    cases sourceTerminal control <;> rfl
  | succ steps ih =>
    rw [execute_succ, source_execute_succ, terminal_erase]
    cases ht : sourceTerminal control with
    | some value => rfl
    | none =>
      simp only [Option.map_none]
      rw [step_preservation]
      cases hs : Ral.step control world with
      | success value final => rfl
      | failure code final => rfl
      | next next final cost =>
        simp only [eraseStepResult]
        split <;> simp_all only [eraseOutcome]

theorem evaluate_preservation (steps cells : Nat) (term : Term store event context result)
    (env : Environment context) (world : Ral.World store event) :
    evaluate steps cells (compile term) (eraseEnvironment env) (eraseWorld world) =
      eraseOutcome (Ral.evaluate steps cells term env world) :=
  execute_preservation steps cells (.evaluate term env .done) world

/-- Untyped faults are impossible on the image of an admitted, typed computation. -/
theorem compiled_not_stuck (steps cells : Nat) (term : Term store event context result)
    (env : Environment context) (world : Ral.World store event)
    (reached : World) (stepsLeft cellsLeft : Nat) :
    evaluate steps cells (compile term) (eraseEnvironment env) (eraseWorld world) ≠
      .stuck reached stepsLeft cellsLeft := by
  rw [evaluate_preservation]
  cases Ral.evaluate steps cells term env world <;> simp [eraseOutcome]

/-- Transfer any proved observation of the actual erased outcome (including checker posts).
This adds no assumption about an arbitrary runtime or about unbounded normalization. -/
theorem outcome_transfer (steps cells : Nat) (term : Term store event context result)
    (env : Environment context) (world : Ral.World store event) (post : Outcome → Prop)
    (proved : post (eraseOutcome (Ral.evaluate steps cells term env world))) :
    post (evaluate steps cells (compile term) (eraseEnvironment env) (eraseWorld world)) := by
  rw [evaluate_preservation]
  exact proved

end Ral.Native
