import Ral.Module

namespace Ral.Interaction

def constant (n : Nat) : PureFunction .unit .nat where
  code := .literal (.nat n)
  run _ := ⟨.nat n, 1, 1⟩
  correct := by
    intro value world
    refine Reaches.next (cost := 1) ?_ .refl
    rfl

def producer (n : Nat) : Module.Definition (PureFunction .unit .nat) :=
  ⟨⟨"producer", 1⟩, constant n⟩

def producerSpec (n : Nat) : Module.Specification (PureFunction .unit .nat) :=
  ⟨⟨"producer-result", 1⟩, fun function => ∀ value, (function.meaning value).asNat = n⟩

theorem producerCertificate (n : Nat) : Module.Certificate True (producerSpec n) (producer n) :=
  ⟨fun _ _ => rfl⟩

def consumer : Module.Definition (PureFunction .nat .nat) :=
  ⟨⟨"consumer", 1⟩, PureFunction.successor⟩

def consumerSpec : Module.Specification (PureFunction .nat .nat) :=
  ⟨⟨"consumer-result", 1⟩, fun function => ∀ value, 10 ≤ value.asNat → 11 ≤ (function.meaning value).asNat⟩

theorem consumerCertificate : Module.Certificate True consumerSpec consumer := by
  constructor
  intro _ value enough
  change 11 ≤ value.asNat + 1
  omega

def targetSpec : Module.Specification (PureFunction .unit .nat) :=
  ⟨⟨"pipeline-result", 1⟩, fun function => ∀ value, 11 ≤ (function.meaning value).asNat⟩

def compatible (producerFunction : PureFunction .unit .nat) (_ : PureFunction .nat .nat) : Prop :=
  ∀ value, 10 ≤ (producerFunction.meaning value).asNat

theorem composition_law (n : Nat) (first : PureFunction .unit .nat) (last : PureFunction .nat .nat)
    (_ : (producerSpec n).law first) (lastLaw : consumerSpec.law last) (fits : compatible first last) :
    targetSpec.law (first.compose last) :=
  fun value => lastLaw (first.meaning value) (fits value)

def pipeline (n : Nat) := Module.link ⟨"pipeline", 1⟩ PureFunction.compose (producer n) consumer

theorem conditionalPipeline (n : Nat) :
    Module.Certificate (True ∧ True ∧ compatible (producer n).implementation consumer.implementation)
      (Module.linkedSpecification targetSpec) (pipeline n) :=
  (producerCertificate n).compose consumerCertificate ⟨"pipeline", 1⟩ PureFunction.compose
    targetSpec compatible (composition_law n)

theorem validPipeline : Module.Certificate True (Module.linkedSpecification targetSpec) (pipeline 10) :=
  (conditionalPipeline 10).strengthen (fun _ => ⟨True.intro, True.intro, fun _ => Nat.le_refl 10⟩)

theorem invalidCompatibility : ¬ compatible (producer 0).implementation consumer.implementation := by
  intro fits
  have impossible := fits Checked.unit
  change 10 ≤ 0 at impossible
  omega

theorem individually_correct_but_incompatible :
    Module.Certificate True (producerSpec 0) (producer 0) ∧
    Module.Certificate True consumerSpec consumer ∧
    ¬ (Module.linkedSpecification targetSpec).law (pipeline 0).implementation := by
  refine ⟨producerCertificate 0, consumerCertificate, ?_⟩
  intro composed
  have impossible := composed Checked.unit
  change 11 ≤ 1 at impossible
  omega

end Ral.Interaction
