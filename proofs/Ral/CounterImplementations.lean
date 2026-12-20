import Ral.Counter

namespace Ral.Counter

private def scalarImplementation : Implementation where
  representation := .nat
  zero := .nat 0
  increment := PureFunction.successor
  view := Checked.asNat

private def pairImplementation : Implementation where
  representation := .product .nat .nat
  zero := .pair (.nat 0) (.nat 0)
  increment := PureFunction.incrementPair
  view value := value.parts.1.asNat + value.parts.2.asNat

def scalarDefinition : Module.Definition Implementation := ⟨⟨"scalar-counter", 1⟩, scalarImplementation⟩
def pairDefinition : Module.Definition Implementation := ⟨⟨"pair-counter", 1⟩, pairImplementation⟩

theorem scalarCertificate : Module.Certificate True specification scalarDefinition := by
  constructor
  intro _
  constructor
  · rfl
  · intro value; rfl

theorem pairCertificate : Module.Certificate True specification pairDefinition := by
  constructor
  intro _
  constructor
  · rfl
  · intro value
    change (value.parts.1.asNat + 1) + value.parts.2.asNat =
      (value.parts.1.asNat + value.parts.2.asNat) + 1
    omega

def scalarTwice : Twice scalarDefinition := instantiate scalarDefinition scalarCertificate
def pairTwice : Twice pairDefinition := instantiate pairDefinition pairCertificate

theorem scalar_count (value : Checked .nat) :
    scalarDefinition.implementation.view (scalarTwice.function.meaning value) = value.asNat + 2 :=
  scalarTwice.count value

theorem pair_count (value : Checked (.product .nat .nat)) :
    pairDefinition.implementation.view (pairTwice.function.meaning value) =
      value.parts.1.asNat + value.parts.2.asNat + 2 :=
  pairTwice.count value

end Ral.Counter
