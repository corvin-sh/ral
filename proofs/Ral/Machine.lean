import Ral.Check

namespace Ral

namespace Checked

def unit : Checked .unit := ⟨.unit, .unit⟩
def nat (n : Nat) : Checked .nat := ⟨.nat n, .nat⟩
def pair (x : Checked a) (y : Checked b) : Checked (.product a b) :=
  ⟨.pair x.val y.val, .pair x.property y.property⟩
def left (x : Checked a) : Checked (.sum a b) := ⟨.left x.val, .left x.property⟩
def right (y : Checked b) : Checked (.sum a b) := ⟨.right y.val, .right y.property⟩
def roll (x : Checked (d.instantiate (.mu d))) : Checked (.mu d) := ⟨.roll x.val, .roll x.property⟩

def asNat : Checked .nat → Nat
  | ⟨.nat n, _⟩ => n

def parts : Checked (.product a b) → Checked a × Checked b
  | ⟨.pair x y, h⟩ => (⟨x, by cases h; assumption⟩, ⟨y, by cases h; assumption⟩)

def branch : Checked (.sum a b) → Sum (Checked a) (Checked b)
  | ⟨.left x, h⟩ => .inl ⟨x, by cases h; assumption⟩
  | ⟨.right y, h⟩ => .inr ⟨y, by cases h; assumption⟩

def unroll : Checked (.mu d) → Checked (d.instantiate (.mu d))
  | ⟨.roll x, h⟩ => ⟨x, by cases h; assumption⟩

end Checked

def Environment.update (env : Environment context) (address : Var context type)
    (value : Checked type) : Environment context :=
  match address with
  | .zero => Environment.cons value (fun v => env (.successor v))
  | .successor parent =>
    Environment.cons (env .zero) (Environment.update (fun v => env (.successor v)) parent value)

structure World (store : List Ty) (event : Ty) where
  memory : Environment store
  eventsRev : List (Checked event) := []

def Value.cells : Value → Nat
  | .unit => 1
  | .nat _ => 1
  | .left x | .right x | .roll x => x.cells + 1
  | .pair x y => x.cells + y.cells + 1

/- Cell credits count abstract value/environment/continuation/trace nodes,
   not native bytes. A Nat atom costs one node independently of its bit length.
   Credits are cumulative (no GC credit), hence not a claim about peak RSS. -/
inductive Continuation (store : List Ty) (event : Ty) : Ty → Ty → Type where
  | done : Continuation store event type type
  | bind : Environment context → Term store event (a :: context) b →
      Continuation store event b result → Continuation store event a result
  | successor : Continuation store event .nat result → Continuation store event .nat result
  | pairFirst : Environment context → Term store event context b →
      Continuation store event (.product a b) result → Continuation store event a result
  | pairSecond : Checked a → Continuation store event (.product a b) result → Continuation store event b result
  | first : Continuation store event a result → Continuation store event (.product a b) result
  | second : Continuation store event b result → Continuation store event (.product a b) result
  | left : Continuation store event (.sum a b) result → Continuation store event a result
  | right : Continuation store event (.sum a b) result → Continuation store event b result
  | cases : Environment context → Term store event (a :: context) c → Term store event (b :: context) c →
      Continuation store event c result → Continuation store event (.sum a b) result
  | natCount : Environment context → Term store event context a → Term store event (.nat :: a :: context) a →
      Continuation store event a result → Continuation store event .nat result
  | natInitial (count : Nat) : Environment context → Term store event (.nat :: a :: context) a →
      Continuation store event a result → Continuation store event a result
  | natNext (remaining index : Nat) : Environment context → Term store event (.nat :: a :: context) a →
      Continuation store event a result → Continuation store event a result
  | roll : Continuation store event (.mu d) result → Continuation store event (d.instantiate (.mu d)) result
  | unroll : Continuation store event (d.instantiate (.mu d)) result → Continuation store event (.mu d) result
  | fold : Environment context → Term store event (d.instantiate a :: context) a →
      Continuation store event a result → Continuation store event (.mu d) result
  | foldApply {d : Desc} : Environment context → Term store event (d.instantiate a :: context) a →
      Continuation store event a result → Continuation store event (d.instantiate a) result
  | mapPair (root rhs : Desc) : Checked (rhs.instantiate (.mu root)) → Environment context →
      Term store event (root.instantiate a :: context) a →
      Continuation store event (.product lhs (rhs.instantiate a)) result → Continuation store event lhs result
  | call : Term store event [a] b → Continuation store event b result → Continuation store event a result
  | put : Var store type → Continuation store event .unit result → Continuation store event type result
  | emit : Continuation store event .unit result → Continuation store event event result

inductive Control (store : List Ty) (event result : Ty) where
  | evaluate : Term store event context type → Environment context →
      Continuation store event type result → Control store event result
  | returning : Checked type → Continuation store event type result → Control store event result
  | natLoop (remaining index : Nat) : Checked a → Environment context → Term store event (.nat :: a :: context) a →
      Continuation store event a result → Control store event result
  | map (root description : Desc) : Checked (description.instantiate (.mu root)) → Environment context →
      Term store event (root.instantiate a :: context) a →
      Continuation store event (description.instantiate a) result → Control store event result

inductive StepResult (store : List Ty) (event result : Ty) where
  | next (control : Control store event result) (world : World store event) (cells : Nat)
  | success (value : Checked result) (world : World store event)
  | failure (code : Nat) (world : World store event)

def step (control : Control store event result) (world : World store event) : StepResult store event result :=
  match control with
  | .evaluate term env rest =>
    match term with
    | .variable v => .next (.returning (env v) rest) world 0
    | .literal value => .next (.returning value rest) world value.val.cells
    | .bind value body => .next (.evaluate value env (.bind env body rest)) world 1
    | .successor value => .next (.evaluate value env (.successor rest)) world 1
    | .pair x y => .next (.evaluate x env (.pairFirst env y rest)) world 1
    | .first value => .next (.evaluate value env (.first rest)) world 1
    | .second value => .next (.evaluate value env (.second rest)) world 1
    | .left value => .next (.evaluate value env (.left rest)) world 1
    | .right value => .next (.evaluate value env (.right rest)) world 1
    | .cases value lhs rhs => .next (.evaluate value env (.cases env lhs rhs rest)) world 1
    | .natFold count initial body => .next (.evaluate count env (.natCount env initial body rest)) world 1
    | .roll value => .next (.evaluate value env (.roll rest)) world 1
    | .unroll value => .next (.evaluate value env (.unroll rest)) world 1
    | .fold value body => .next (.evaluate value env (.fold env body rest)) world 1
    | .call function argument => .next (.evaluate argument env (.call function rest)) world 1
    | .get address => .next (.returning (world.memory address) rest) world 0
    | .put address value => .next (.evaluate value env (.put address rest)) world 1
    | .emit value => .next (.evaluate value env (.emit rest)) world 1
    | .fail code => .failure code world
  | .returning value rest =>
    match rest with
    | .done => .success value world
    | .bind env body next => .next (.evaluate body (env.cons value) next) world 1
    | .successor next => .next (.returning (Checked.nat (value.asNat + 1)) next) world 1
    | .pairFirst env rhs next => .next (.evaluate rhs env (.pairSecond value next)) world 1
    | .pairSecond lhs next => .next (.returning (Checked.pair lhs value) next) world 1
    | .first next => .next (.returning value.parts.1 next) world 0
    | .second next => .next (.returning value.parts.2 next) world 0
    | .left next => .next (.returning value.left next) world 1
    | .right next => .next (.returning value.right next) world 1
    | .cases env lhs rhs next =>
      match value.branch with
      | .inl x => .next (.evaluate lhs (env.cons x) next) world 1
      | .inr y => .next (.evaluate rhs (env.cons y) next) world 1
    | .natCount env initial body next =>
      .next (.evaluate initial env (.natInitial value.asNat env body next)) world 1
    | .natInitial count env body next => .next (.natLoop count 0 value env body next) world 0
    | .natNext remaining index env body next => .next (.natLoop remaining index value env body next) world 0
    | .roll next => .next (.returning value.roll next) world 1
    | .unroll next => .next (.returning value.unroll next) world 0
    | @Continuation.fold _ _ _ _ _ d env body next =>
      .next (.map d d value.unroll env body (.foldApply env body next)) world 1
    | .foldApply env body next => .next (.evaluate body (env.cons value) next) world 1
    | .mapPair root rhs rightValue env body next =>
      .next (.map root rhs rightValue env body (.pairSecond value next)) world 1
    | .call function next => .next (.evaluate function (Environment.empty.cons value) next) world 1
    | .put address next =>
      .next (.returning Checked.unit next) { world with memory := Environment.update world.memory address value } (address.index + 2)
    | .emit next => .next (.returning Checked.unit next) { world with eventsRev := value :: world.eventsRev } 2
  | .natLoop remaining index value env body rest =>
    match remaining with
    | 0 => .next (.returning value rest) world 0
    | n + 1 =>
      .next (.evaluate body (Environment.cons (Checked.nat index) (Environment.cons value env)) (.natNext n (index + 1) env body rest)) world 4
  | .map root description value env body rest =>
    match description with
    | .constant _ => .next (.returning value rest) world 0
    | .recursive => .next (.returning value (.fold env body rest)) world 1
    | .sum lhs rhs =>
      match value.branch with
      | .inl x => .next (.map root lhs x env body (.left rest)) world 1
      | .inr y => .next (.map root rhs y env body (.right rest)) world 1
    | .product lhs rhs =>
      let values := value.parts
      .next (.map root lhs values.1 env body (.mapPair root rhs values.2 env body rest)) world 1

inductive Resource where
  | steps
  | cells
  deriving Repr, DecidableEq

inductive Outcome (store : List Ty) (event result : Ty) where
  | success (value : Checked result) (world : World store event) (stepsLeft cellsLeft : Nat)
  | failure (code : Nat) (world : World store event) (stepsLeft cellsLeft : Nat)
  | resource (kind : Resource) (world : World store event) (stepsLeft cellsLeft : Nat)

def execute (steps cells : Nat) (control : Control store event result) (world : World store event) :
    Outcome store event result :=
  match control with
  | .returning value .done => .success value world steps cells
  | _ =>
    match steps with
    | 0 => .resource .steps world 0 cells
    | remaining + 1 =>
      match step control world with
      | .success value final => .success value final remaining cells
      | .failure code final => .failure code final remaining cells
      | .next next final cost =>
        if cost ≤ cells then execute remaining (cells - cost) next final
        else .resource .cells world remaining cells

def evaluate (steps cells : Nat) (term : Term store event context type)
    (env : Environment context) (world : World store event) : Outcome store event type :=
  execute steps cells (.evaluate term env .done) world

end Ral
