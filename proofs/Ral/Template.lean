import Ral.Forms

namespace Ral.Surface.Named

abbrev Names := List (Option String)

inductive Scope where
  | inherit (bound : Names)
  | closed (bound : Names)
  deriving DecidableEq

def Scope.apply : Scope → Names → Names
  | .inherit bound, outer => bound ++ outer
  | .closed bound, _ => bound

def Scope.bound : Scope → Names
  | .inherit bound | .closed bound => bound

def Scope.push (name : Option String) : Scope → Scope
  | .inherit bound => .inherit (name :: bound)
  | .closed bound => .closed (name :: bound)

def Scope.depth (outer : Nat) : Scope → Nat
  | .inherit bound => bound.length + outer
  | .closed bound => bound.length

@[simp] theorem Scope.apply_length (scope : Scope) (names : Names) :
    (scope.apply names).length = scope.depth names.length := by
  cases scope <;> simp [Scope.apply, Scope.depth]

@[simp] theorem Scope.push_depth (scope : Scope) (name : Option String) (outer : Nat) :
    (scope.push name).depth outer = scope.depth outer + 1 := by
  cases scope <;> simp [Scope.push, Scope.depth, Nat.add_assoc, Nat.add_comm]

theorem Scope.bound_le_depth (scope : Scope) (outer : Nat) : scope.bound.length ≤ scope.depth outer := by
  cases scope <;> simp [Scope.bound, Scope.depth]

/- A hole can only occur in its declared lexical scope. Closed and inherited
   scopes are different even when their current lengths/types happen to agree.
   Synthetic variables can only name binders created inside this template;
   references to the caller must arrive through a checked source hole. There
   is deliberately no arbitrary Raw or unchecked variable constructor. -/
inductive Template (scopes : Fin arity → Scope) : Scope → Type where
  | hole (index : Fin arity) (same : scopes index = scope) : Template scopes scope
  | bound (index : Fin scope.bound.length) : Template scopes scope
  | literal (type : Ty) (value : Value) : Template scopes scope
  | bind (name : Option String) : Template scopes scope → Template scopes (scope.push name) → Template scopes scope
  | successor : Template scopes scope → Template scopes scope
  | pair : Template scopes scope → Template scopes scope → Template scopes scope
  | first : Template scopes scope → Template scopes scope
  | second : Template scopes scope → Template scopes scope
  | left (other : Ty) : Template scopes scope → Template scopes scope
  | right (other : Ty) : Template scopes scope → Template scopes scope
  | cases (leftName rightName : Option String) : Template scopes scope →
      Template scopes (scope.push leftName) → Template scopes (scope.push rightName) → Template scopes scope
  | natFold (indexName stateName : Option String) : Template scopes scope → Template scopes scope →
      Template scopes ((scope.push stateName).push indexName) → Template scopes scope
  | roll (description : Desc) : Template scopes scope → Template scopes scope
  | unroll : Template scopes scope → Template scopes scope
  | fold (result : Ty) (name : Option String) : Template scopes scope →
      Template scopes (scope.push name) → Template scopes scope
  | call (parameter : Ty) (name : Option String) : Template scopes (.closed [name]) →
      Template scopes scope → Template scopes scope
  | get (address : Nat) : Template scopes scope
  | put (address : Nat) : Template scopes scope → Template scopes scope
  | emit : Template scopes scope → Template scopes scope
  | fail (type : Ty) (code : Nat) : Template scopes scope

def Template.fill {scopes : Fin arity → Scope} (arguments : Fin arity → Raw) : Template scopes scope → Raw
  | .hole index _ => arguments index
  | .bound index => .variable index.val
  | .literal type value => .literal type value
  | .bind _ value body => .bind (value.fill arguments) (body.fill arguments)
  | .successor value => .successor (value.fill arguments)
  | .pair lhs rhs => .pair (lhs.fill arguments) (rhs.fill arguments)
  | .first value => .first (value.fill arguments)
  | .second value => .second (value.fill arguments)
  | .left other value => .left other (value.fill arguments)
  | .right other value => .right other (value.fill arguments)
  | .cases _ _ value lhs rhs => .cases (value.fill arguments) (lhs.fill arguments) (rhs.fill arguments)
  | .natFold _ _ count initial body => .natFold (count.fill arguments) (initial.fill arguments) (body.fill arguments)
  | .roll description value => .roll description (value.fill arguments)
  | .unroll value => .unroll (value.fill arguments)
  | .fold result _ value body => .fold result (value.fill arguments) (body.fill arguments)
  | .call parameter _ function argument => .call parameter (function.fill arguments) (argument.fill arguments)
  | .get address => .get address
  | .put address value => .put address (value.fill arguments)
  | .emit value => .emit (value.fill arguments)
  | .fail type code => .fail type code

def Scoped (limit : Nat) : Raw → Prop
  | .variable index => index < limit
  | .literal .. | .get .. | .fail .. => True
  | .bind value body => Scoped limit value ∧ Scoped (limit + 1) body
  | .successor value | .first value | .second value | .left _ value | .right _ value |
      .roll _ value | .unroll value | .put _ value | .emit value => Scoped limit value
  | .pair lhs rhs => Scoped limit lhs ∧ Scoped limit rhs
  | .cases value lhs rhs => Scoped limit value ∧ Scoped (limit + 1) lhs ∧ Scoped (limit + 1) rhs
  | .natFold count initial body => Scoped limit count ∧ Scoped limit initial ∧ Scoped (limit + 2) body
  | .fold _ value body => Scoped limit value ∧ Scoped (limit + 1) body
  | .call _ function argument => Scoped 1 function ∧ Scoped limit argument

theorem Template.fill_scoped {scopes : Fin arity → Scope} (template : Template scopes scope) (outer : Nat) (arguments : Fin arity → Raw)
    (wellScoped : ∀ i, Scoped ((scopes i).depth outer) (arguments i)) :
    Scoped (scope.depth outer) (template.fill arguments) := by
  induction template <;> simp_all [Template.fill, Scoped, Nat.add_assoc]
  case hole scope index same => simpa [← same] using wellScoped index
  case bound scope index => exact Nat.lt_of_lt_of_le index.isLt (scope.bound_le_depth outer)
  all_goals simp_all [Scope.depth]

end Ral.Surface.Named
