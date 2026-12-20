import Ral.CounterImplementations

namespace Ral.ModuleReuse

/-- Re-importing the identical mathematical definition does not need a new proof. -/
def aliasDefinition := Counter.scalarDefinition

theorem aliasCertificate : Module.Certificate True Counter.specification aliasDefinition :=
  Counter.scalarCertificate

def versioned (version : Nat) : Module.Definition Counter.Implementation :=
  { Counter.scalarDefinition with identity := ⟨"scalar-counter", version⟩ }

def equivalentVersion (version : Nat) : Module.Definition Counter.Implementation :=
  { Counter.scalarDefinition with identity := ⟨"scalar-counter", 0 + version⟩ }

theorem equivalent_definition (version : Nat) : equivalentVersion version = versioned version := by
  simp [equivalentVersion, versioned]

/-- Propositionally equal indices can be transported, but the equality is checked. -/
theorem transport_certificate (version : Nat)
    (certificate : Module.Certificate True Counter.specification (versioned version)) :
    Module.Certificate True Counter.specification (equivalentVersion version) := by
  rw [equivalent_definition]
  exact certificate

theorem transported_scalar : Module.Certificate True Counter.specification (equivalentVersion 1) :=
  transport_certificate 1 Counter.scalarCertificate

/-- A linked artifact keeps an unused dependency too; equal output is not equal provenance. -/
theorem unused_dependency_still_bound :
    Module.link ⟨"constant-link", 1⟩ (fun (_ : Counter.Implementation) (_ : Unit) => 7)
      (versioned 1) (⟨⟨"unit", 1⟩, ()⟩ : Module.Definition Unit) ≠
    Module.link ⟨"constant-link", 1⟩ (fun (_ : Counter.Implementation) (_ : Unit) => 7)
      (versioned 2) (⟨⟨"unit", 1⟩, ()⟩ : Module.Definition Unit) := by
  apply Module.dependency_distinguishes
  apply Module.identity_distinguishes
  decide

end Ral.ModuleReuse
