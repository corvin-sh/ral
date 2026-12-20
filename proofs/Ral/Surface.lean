import Ral.Module
import Ral.Substitution

namespace Ral.Surface

/- A language form declares the contexts of all its children, its interpretation
   in P0, and an implementation proved equal to that interpretation. In
   particular a static function body need not inherit the caller's context.
   The interpretation is a definition of the form, not the lowering function. -/
structure Rule (store : List Ty) (event : Ty) (context : List Ty) (result : Ty) where
  identity : Module.Identity
  arity : Nat
  contexts : Fin arity → List Ty
  inputs : Fin arity → Ty
  meaning : (∀ i, Term store event (contexts i) (inputs i)) → Term store event context result
  expand : (∀ i, Term store event (contexts i) (inputs i)) → Term store event context result
  correct : ∀ arguments, expand arguments = meaning arguments

/- This is an open algebra, not a trusted enumeration of surface constructs.
   New rules are ordinary values. Every child is checked in its declared scope. -/
inductive Expr (store : List Ty) (event : Ty) : List Ty → Ty → Type where
  | application (rule : Rule store event context result)
      (children : ∀ i, Expr store event (rule.contexts i) (rule.inputs i)) :
      Expr store event context result

def Expr.meaning : Expr store event context result → Term store event context result
  | .application rule children => rule.meaning (fun i => (children i).meaning)

def Expr.lower : Expr store event context result → Term store event context result
  | .application rule children => rule.expand (fun i => (children i).lower)

theorem Expr.lower_correct (source : Expr store event context result) :
    source.lower = source.meaning := by
  induction source with
  | application rule children ih =>
    simp only [Expr.lower, Expr.meaning, rule.correct]
    exact congrArg rule.meaning (funext ih)

/- The equality covers the full costed outcome: result/error, reached memory,
   published trace and remaining budgets. It is not a prefix-only simulation. -/
theorem Expr.execution_preserved (source : Expr store event context result)
    (env : Environment context) (world : World store event) (steps cells : Nat) :
    evaluate steps cells source.lower env world = evaluate steps cells source.meaning env world := by
  rw [source.lower_correct]

structure Expanded (source : Expr store event context result) where
  code : Term store event context result
  correct : code = source.meaning

def elaborate (source : Expr store event context result) : Expanded source :=
  ⟨source.lower, source.lower_correct⟩

theorem elaborate_correct (source : Expr store event context result) :
    (elaborate source).code = source.meaning := (elaborate source).correct

def Expanded.execute {source : Expr store event context result} (compiled : Expanded source)
    (steps cells : Nat) (env : Environment context) (world : World store event) : Outcome store event result :=
  evaluate steps cells compiled.code env world

theorem Expanded.execution_preserved {source : Expr store event context result} (compiled : Expanded source)
    (steps cells : Nat) (env : Environment context) (world : World store event) :
    compiled.execute steps cells env world = evaluate steps cells source.meaning env world := by
  unfold Expanded.execute
  rw [compiled.correct]

/- An expansion remains capture-avoiding under every well-typed renaming and
   substitution, including insertion under binders. These use the primitive calculus's general
   binder laws rather than a fresh-name convention. -/
theorem Expanded.renaming {source : Expr store event context result} (compiled : Expanded source)
    (rename : Renaming context target) :
    compiled.code.rename rename = source.meaning.rename rename := congrArg (Term.rename rename) compiled.correct

theorem Expanded.substitution {source : Expr store event context result} (compiled : Expanded source)
    (subst : Substitution store event context target) :
    compiled.code.substitute subst = source.meaning.substitute subst := congrArg (Term.substitute subst) compiled.correct

end Ral.Surface
