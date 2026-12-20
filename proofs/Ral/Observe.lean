import Ral.Safety

namespace Ral

def Environment.values : {context : List Ty} → Environment context → List Value
  | [], _ => []
  | _ :: _, env => (env .zero).val :: Environment.values (fun v => env (.successor v))

inductive Observation where
  | rejected (error : CheckError)
  | success (type : Ty) (value : Value) (memory events : List Value)
  | failure (code : Nat) (memory events : List Value)
  | resource (kind : Resource) (memory events : List Value)
  deriving DecidableEq, Repr

def observe (outcome : Outcome store event result) : Observation :=
  let world := outcome.world
  let memory := Environment.values world.memory
  let events := world.eventsRev.reverse.map Subtype.val
  match outcome with
  | .success value .. => .success result value.val memory events
  | .failure code .. => .failure code memory events
  | .resource kind .. => .resource kind memory events

end Ral
