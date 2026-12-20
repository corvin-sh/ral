import Ral.Surface

namespace Ral.Surface

/- These constructors install ordinary definitional rules. A custom expander
   may replace `expand` only by supplying Rule.correct for all arguments. -/
def Rule.atom (name : String) (term : Term store event context result) : Rule store event context result where
  identity := ⟨name, 1⟩
  arity := 0
  contexts := Fin.elim0
  inputs := Fin.elim0
  meaning := fun _ => term
  expand := fun _ => term
  correct := fun _ => rfl

def Rule.unary (name : String) (meaning : Term store event child input → Term store event context result) :
    Rule store event context result where
  identity := ⟨name, 1⟩
  arity := 1
  contexts := fun _ => child
  inputs := fun _ => input
  meaning := fun arguments => meaning (arguments 0)
  expand := fun arguments => meaning (arguments 0)
  correct := fun _ => rfl

def Rule.binary (name : String)
    (meaning : Term store event first a → Term store event second b → Term store event context result) :
    Rule store event context result where
  identity := ⟨name, 1⟩
  arity := 2
  contexts := Fin.cases (motive := fun _ => List Ty) first (fun _ => second)
  inputs := Fin.cases (motive := fun _ => Ty) a (fun _ => b)
  meaning := fun arguments => meaning (arguments 0) (arguments 1)
  expand := fun arguments => meaning (arguments 0) (arguments 1)
  correct := fun _ => rfl

def Rule.ternary (name : String)
    (meaning : Term store event first a → Term store event second b → Term store event third c →
      Term store event context result) : Rule store event context result where
  identity := ⟨name, 1⟩
  arity := 3
  contexts := Fin.cases (motive := fun _ => List Ty) first (Fin.cases (motive := fun _ => List Ty) second (fun _ => third))
  inputs := Fin.cases (motive := fun _ => Ty) a (Fin.cases (motive := fun _ => Ty) b (fun _ => c))
  meaning := fun arguments => meaning (arguments 0) (arguments 1) (arguments 2)
  expand := fun arguments => meaning (arguments 0) (arguments 1) (arguments 2)
  correct := fun _ => rfl

def Expr.atom (name : String) (term : Term store event context result) : Expr store event context result :=
  .application (Rule.atom name term) (fun i => Fin.elim0 i)

def Expr.unary (name : String) (meaning : Term store event child input → Term store event context result)
    (argument : Expr store event child input) : Expr store event context result :=
  .application (Rule.unary name meaning) (fun _ => argument)

def Expr.binary (name : String)
    (meaning : Term store event first a → Term store event second b → Term store event context result)
    (lhs : Expr store event first a) (rhs : Expr store event second b) : Expr store event context result :=
  .application (Rule.binary name meaning) (Fin.cases lhs (fun _ => rhs))

def Expr.ternary (name : String)
    (meaning : Term store event first a → Term store event second b → Term store event third c →
      Term store event context result)
    (x : Expr store event first a) (y : Expr store event second b) (z : Expr store event third c) :
    Expr store event context result :=
  .application (Rule.ternary name meaning) (Fin.cases x (Fin.cases y (fun _ => z)))

@[simp] theorem Expr.atom_meaning (name : String) (term : Term store event context result) :
    (Expr.atom name term).meaning = term := rfl

@[simp] theorem Expr.unary_meaning (name : String)
    (meaning : Term store event child input → Term store event context result)
    (argument : Expr store event child input) :
    (Expr.unary name meaning argument).meaning = meaning argument.meaning := rfl

@[simp] theorem Expr.binary_meaning (name : String)
    (meaning : Term store event first a → Term store event second b → Term store event context result)
    (lhs : Expr store event first a) (rhs : Expr store event second b) :
    (Expr.binary name meaning lhs rhs).meaning = meaning lhs.meaning rhs.meaning := rfl

@[simp] theorem Expr.ternary_meaning (name : String)
    (meaning : Term store event first a → Term store event second b → Term store event third c →
      Term store event context result)
    (x : Expr store event first a) (y : Expr store event second b) (z : Expr store event third c) :
    (Expr.ternary name meaning x y z).meaning = meaning x.meaning y.meaning z.meaning := rfl

/- Total coverage of P0. The absence of a fallback case is intentional: adding
   a kernel constructor would require revisiting the coverage proof. -/
def quote : Term store event context result → Expr store event context result
  | .variable v => .atom "variable" (.variable v)
  | .literal v => .atom "literal" (.literal v)
  | .bind value body => .binary "let" Term.bind (quote value) (quote body)
  | .successor value => .unary "successor" Term.successor (quote value)
  | .pair lhs rhs => .binary "pair" Term.pair (quote lhs) (quote rhs)
  | .first value => .unary "first" Term.first (quote value)
  | .second value => .unary "second" Term.second (quote value)
  | .left value => .unary "left" Term.left (quote value)
  | .right value => .unary "right" Term.right (quote value)
  | .cases value lhs rhs => .ternary "match" Term.cases (quote value) (quote lhs) (quote rhs)
  | .natFold count initial body => .ternary "nat-fold" Term.natFold (quote count) (quote initial) (quote body)
  | .roll value => .unary "roll" Term.roll (quote value)
  | .unroll value => .unary "unroll" Term.unroll (quote value)
  | .fold value body => .binary "fold" Term.fold (quote value) (quote body)
  | .call function argument => .binary "call" Term.call (quote function) (quote argument)
  | .get address => .atom "get" (.get address)
  | .put address value => .unary "put" (Term.put address) (quote value)
  | .emit value => .unary "emit" Term.emit (quote value)
  | .fail code => .atom "fail" (.fail code)

theorem quote_meaning (term : Term store event context result) : (quote term).meaning = term := by
  induction term <;>
    simp_all only [quote, Expr.atom_meaning, Expr.unary_meaning, Expr.binary_meaning, Expr.ternary_meaning]

theorem quote_lower (term : Term store event context result) : (quote term).lower = term := by
  rw [Expr.lower_correct, quote_meaning]

theorem quote_execution (term : Term store event context result) (env : Environment context)
    (world : World store event) (steps cells : Nat) :
    (elaborate (quote term)).execute steps cells env world = evaluate steps cells term env world := by
  rw [Expanded.execution_preserved, quote_meaning]

end Ral.Surface
