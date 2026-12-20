import Ral.Machine

namespace Ral.Native

/-- Type-erased positive layout: constant fields are not recursively traversed. -/
inductive Shape where
  | constant
  | recursive
  | sum (left right : Shape)
  | product (left right : Shape)
  deriving DecidableEq, Repr

def shape : Desc → Shape
  | .constant _ => .constant
  | .recursive => .recursive
  | .sum a b => .sum (shape a) (shape b)
  | .product a b => .product (shape a) (shape b)

/-- Static entry blocks. Children become native function pointers, not runtime AST nodes.
The executable semantics and preservation proof live in Native; Rust rendering
must preserve these blocks and their child links. -/
inductive Code where
  | load (index : Nat)
  | literal (value : Value)
  | bind (value body : Code)
  | successor (value : Code)
  | pair (first second : Code)
  | first (value : Code)
  | second (value : Code)
  | left (value : Code)
  | right (value : Code)
  | cases (value left right : Code)
  | natFold (count initial body : Code)
  | roll (value : Code)
  | unroll (value : Code)
  | fold (layout : Shape) (value body : Code)
  | call (function argument : Code)
  | get (index : Nat)
  | put (index : Nat) (value : Code)
  | emit (value : Code)
  | fail (code : Nat)
  deriving DecidableEq, Repr

/-- The actual lowering pass; all P0 constructors are handled without a whitelist. -/
def compile : Term store event context type → Code
  | .variable v => .load v.index
  | .literal value => .literal value.val
  | .bind value body => .bind (compile value) (compile body)
  | .successor value => .successor (compile value)
  | .pair first second => .pair (compile first) (compile second)
  | .first value => .first (compile value)
  | .second value => .second (compile value)
  | .left value => .left (compile value)
  | .right value => .right (compile value)
  | .cases value left right => .cases (compile value) (compile left) (compile right)
  | .natFold count initial body => .natFold (compile count) (compile initial) (compile body)
  | .roll value => .roll (compile value)
  | .unroll value => .unroll (compile value)
  | @Term.fold _ _ _ d _ value body => .fold (shape d) (compile value) (compile body)
  | .call function argument => .call (compile function) (compile argument)
  | .get address => .get address.index
  | .put address value => .put address.index (compile value)
  | .emit value => .emit (compile value)
  | .fail code => .fail code

end Ral.Native
