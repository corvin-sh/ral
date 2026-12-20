import Ral.Constructive

namespace Ral.Constructive.Pipeline

/-- A relational contract is independent of the program chosen to implement it. -/
structure Contract (input output : Ty) where
  pre : Checked input → Prop
  post : Checked input → Checked output → Prop

def Contract.specification (contract : Contract input output) (identity : Module.Identity) :
    Module.Specification (PureFunction input output) :=
  ⟨identity, fun function => ∀ value, contract.pre value →
    contract.post value (function.meaning value)⟩

/-- Component descriptions contain actual definitions, not names resolved by a whitelist.
    Certificates and their premises are supplied separately by `Plan.Valid`. -/
structure Component (input output : Ty) where
  definition : Module.Definition (PureFunction input output)
  contract : Contract input output
  lawIdentity : Module.Identity
  premises : Prop

def Component.specification (component : Component input output) :
    Module.Specification (PureFunction input output) :=
  component.contract.specification component.lawIdentity

/-- A finite, intrinsically typed construction recipe. Plans contain no law proofs. -/
inductive Plan : Ty → Ty → Type where
  | identity (type : Ty) : Plan type type
  | component (component : Component input output) : Plan input output
  | compose (first : Plan input middle) (last : Plan middle output) : Plan input output

/-- Interpretation constructs ordinary P0 code through the existing composition rule. -/
def Plan.compile : Plan input output → PureFunction input output
  | .identity type => PureFunction.identity type
  | .component stage => stage.definition.implementation
  | .compose first last => first.compile.compose last.compile

def Plan.pre : Plan input output → Checked input → Prop
  | .identity _ => fun _ => True
  | .component stage => stage.contract.pre
  | .compose first _ => first.pre

/-- Existential intermediate values retain the relation to the original input. -/
def Plan.post : Plan input output → Checked input → Checked output → Prop
  | .identity _ => fun input output => output = input
  | .component stage => stage.contract.post
  | .compose first last => fun input output =>
      ∃ middle, first.post input middle ∧ last.post middle output

def Plan.contract (plan : Plan input output) : Contract input output :=
  ⟨plan.pre, plan.post⟩

/-- Every boundary must establish the next plan's precondition, for every result
    admitted by the preceding relational contract (not only one execution). -/
def Compatible (first : Plan input middle) (last : Plan middle output) : Prop :=
  ∀ input intermediate, first.pre input → first.post input intermediate → last.pre intermediate

/-- Unmet component premises and missing compatibility proofs remain obligations. -/
def Plan.Valid : Plan input output → Prop
  | .identity _ => True
  | .component stage =>
      Module.Certificate stage.premises stage.specification stage.definition ∧
        stage.premises
  | .compose first last => first.Valid ∧ last.Valid ∧ Compatible first last

/-- Structural soundness applies to arbitrary finite plans and arbitrary definitions. -/
theorem Plan.sound (plan : Plan input output) :
    plan.Valid → ∀ value, plan.pre value → plan.post value (plan.compile.meaning value) := by
  induction plan with
  | identity type =>
      intro _ value _
      rfl
  | component stage =>
      intro valid
      exact valid.1.proves valid.2
  | compose first last firstSound lastSound =>
      intro valid value allowed
      have intermediate := firstSound valid.1 value allowed
      have permitted := valid.2.2 value (first.compile.meaning value) allowed intermediate
      exact ⟨first.compile.meaning value, intermediate,
        lastSound valid.2.1 (first.compile.meaning value) permitted⟩

def Plan.definition (plan : Plan input output) (identity : Module.Identity) :
    Module.Definition (PureFunction input output) :=
  ⟨identity, plan.compile⟩

/-- The caller owns the requested specification. Merely proving a plan's own
    relation is insufficient: an explicit implication to that task is required. -/
def complete (plan : Plan input output) (identity : Module.Identity)
    (task : Module.Specification (PureFunction input output))
    (valid : plan.Valid)
    (entails : ∀ function : PureFunction input output,
      (∀ value, plan.pre value → plan.post value (function.meaning value)) → task.law function) :
    Solution task where
  definition := plan.definition identity
  certificate := ⟨fun _ => entails plan.compile (plan.sound valid)⟩

/-- A requested pre/post task may strengthen the precondition and weaken the
    relational conclusion, but those two implications must be proved explicitly. -/
def completeContract (plan : Plan input output) (identity : Module.Identity)
    (target : Contract input output) (taskIdentity : Module.Identity)
    (valid : plan.Valid)
    (starts : ∀ value, target.pre value → plan.pre value)
    (finishes : ∀ value result, target.pre value → plan.post value result → target.post value result) :
    Solution (target.specification taskIdentity) :=
  complete plan identity (target.specification taskIdentity) valid (by
    intro function sound value allowed
    exact finishes value (function.meaning value) allowed (sound value (starts value allowed)))

theorem complete_implementation (plan : Plan input output) (identity : Module.Identity)
    (task : Module.Specification (PureFunction input output)) (valid : plan.Valid)
    (entails : ∀ function : PureFunction input output,
      (∀ value, plan.pre value → plan.post value (function.meaning value)) → task.law function) :
    (complete plan identity task valid entails).definition = plan.definition identity := rfl

end Ral.Constructive.Pipeline
