import Ral.Function

namespace Ral.Module

structure Identity where
  name : String
  version : Nat
  deriving Repr, DecidableEq

/-- The proof index contains the actual definition, not a caller-supplied digest. -/
structure Definition (Implementation : Type) where
  identity : Identity
  implementation : Implementation

structure Specification (Implementation : Type) where
  identity : Identity
  law : Implementation → Prop

/-- Premises remain explicit even when a proof is imported transitively. -/
structure Certificate (Premises : Prop) (specification : Specification Implementation)
    (definition : Definition Implementation) : Prop where
  proves : Premises → specification.law definition.implementation

/-- Eliminating a definition package leaves exactly the original law and premises.
    This is the module-level definitional extension rule, not a proof of Lean's
    own metatheoretic consistency or of arbitrary new inductive declarations. -/
theorem definition_eliminates (identity : Identity) (body : Implementation)
    (specification : Specification Implementation) :
    Certificate Premises specification ⟨identity, body⟩ ↔ (Premises → specification.law body) :=
  ⟨Certificate.proves, fun proof => ⟨proof⟩⟩

def importDefinition (definition : Definition Implementation) (specification : Specification Implementation)
    (certificate : Certificate Premises specification definition) (premises : Premises) :
    { implementation : Implementation // implementation = definition.implementation ∧ specification.law implementation } :=
  ⟨definition.implementation, rfl, certificate.proves premises⟩

theorem import_exact (definition : Definition Implementation) (specification : Specification Implementation)
    (certificate : Certificate Premises specification definition) (premises : Premises) :
    (importDefinition definition specification certificate premises).val = definition.implementation := rfl

theorem import_sound (definition : Definition Implementation) (specification : Specification Implementation)
    (certificate : Certificate Premises specification definition) (premises : Premises) :
    specification.law (importDefinition definition specification certificate premises).val :=
  certificate.proves premises

theorem Certificate.strengthen (certificate : Certificate Original specification definition)
    (sufficient : Stronger → Original) : Certificate Stronger specification definition :=
  ⟨fun premises => certificate.proves (sufficient premises)⟩

/-- Full dependency objects are retained in the proof index, including their implementations.
    A dependency with the same name/version but a different body is not this artifact. -/
structure Linked (Left Right Output : Type) where
  left : Definition Left
  right : Definition Right
  implementation : Output

def link (identity : Identity) (combine : Left → Right → Output)
    (left : Definition Left) (right : Definition Right) : Definition (Linked Left Right Output) :=
  ⟨identity, left, right, combine left.implementation right.implementation⟩

def linkedSpecification (specification : Specification Output) : Specification (Linked Left Right Output) :=
  ⟨specification.identity, fun linked => specification.law linked.implementation⟩

/-- Component contracts alone do not imply an interaction law: it is an explicit premise. -/
theorem Certificate.compose {Left Right Output : Type}
    {left : Definition Left} {right : Definition Right}
    {leftSpec : Specification Left} {rightSpec : Specification Right}
    (leftProof : Certificate LeftPremises leftSpec left)
    (rightProof : Certificate RightPremises rightSpec right)
    (identity : Identity) (combine : Left → Right → Output)
    (target : Specification Output) (Compatible : Left → Right → Prop)
    (composition : ∀ x y, leftSpec.law x → rightSpec.law y → Compatible x y → target.law (combine x y)) :
    Certificate (LeftPremises ∧ RightPremises ∧ Compatible left.implementation right.implementation)
      (linkedSpecification target) (link identity combine left right) :=
  ⟨fun premises => composition _ _ (leftProof.proves premises.1) (rightProof.proves premises.2.1) premises.2.2⟩

theorem link_preserves_dependencies (identity : Identity) (combine : Left → Right → Output)
    (left : Definition Left) (right : Definition Right) :
    (link identity combine left right).implementation.left = left ∧
    (link identity combine left right).implementation.right = right := ⟨rfl, rfl⟩

theorem identity_distinguishes {left right : Definition Implementation}
    (different : left.identity ≠ right.identity) : left ≠ right := by
  intro same
  exact different (congrArg Definition.identity same)

theorem body_distinguishes {left right : Definition Implementation}
    (different : left.implementation ≠ right.implementation) : left ≠ right := by
  intro same
  exact different (congrArg Definition.implementation same)

theorem dependency_distinguishes (identity : Identity) (combine : Left → Right → Output)
    (left replacement : Definition Left) (right : Definition Right) (different : left ≠ replacement) :
    link identity combine left right ≠ link identity combine replacement right := by
  intro same
  exact different (congrArg (fun definition => definition.implementation.left) same)

/-- Ordinary executable extensions eliminate to unchanged primitive calculus terms and transitions. -/
theorem definition_executes (definition : Definition (PureFunction input output)) (value : Checked input)
    (world : World [] .unit) :
    evaluate (definition.implementation.steps value + extraSteps) (definition.implementation.cells value + extraCells)
      definition.implementation.code (Environment.cons value Environment.empty) world =
      .success (definition.implementation.meaning value) world extraSteps extraCells :=
  definition.implementation.executes value world

end Ral.Module
