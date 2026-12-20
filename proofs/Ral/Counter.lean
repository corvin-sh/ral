import Ral.Module

namespace Ral.Counter

/-- Clients quantify over an abstract carrier; no concrete encoding is exposed here. -/
structure Interface where
  Carrier : Type
  zero : Carrier
  increment : Carrier → Carrier
  view : Carrier → Nat

structure Laws (counter : Interface) : Prop where
  zero : counter.view counter.zero = 0
  increment : ∀ value, counter.view (counter.increment value) = counter.view value + 1

def advanceTwice (counter : Interface) (value : counter.Carrier) : counter.Carrier :=
  counter.increment (counter.increment value)

theorem advanceTwice_count (counter : Interface) (laws : Laws counter) (value : counter.Carrier) :
    counter.view (advanceTwice counter value) = counter.view value + 2 := by
  rw [advanceTwice, laws.increment, laws.increment]

/-- Implementation-side encoding and actual core code are not part of Interface. -/
structure Implementation where
  representation : Ty
  zero : Checked representation
  increment : PureFunction representation representation
  view : Checked representation → Nat

def Implementation.interface (implementation : Implementation) : Interface where
  Carrier := Checked implementation.representation
  zero := implementation.zero
  increment := implementation.increment.meaning
  view := implementation.view

def specification : Module.Specification Implementation :=
  ⟨⟨"counter", 1⟩, fun implementation => Laws implementation.interface⟩

def twiceCode (implementation : Implementation) : PureFunction implementation.representation implementation.representation :=
  implementation.increment.compose implementation.increment

/-- The complete dependency is a type index: neither a same-name replacement nor
    a version change can inherit this instance by passing the old witness. -/
structure Twice (dependency : Module.Definition Implementation) where
  function : PureFunction dependency.implementation.representation dependency.implementation.representation
  definition_exact : function.code = (twiceCode dependency.implementation).code
  count : ∀ value, dependency.implementation.view (function.meaning value) = dependency.implementation.view value + 2

def instantiate (dependency : Module.Definition Implementation)
    (certificate : Module.Certificate True specification dependency) : Twice dependency where
  function := twiceCode dependency.implementation
  definition_exact := rfl
  count value := advanceTwice_count dependency.implementation.interface (certificate.proves True.intro) value

theorem instantiated_meaning (dependency : Module.Definition Implementation)
    (certificate : Module.Certificate True specification dependency)
    (value : Checked dependency.implementation.representation) :
    (instantiate dependency certificate).function.meaning value =
      advanceTwice dependency.implementation.interface value := rfl

theorem instance_executes (dependency : Module.Definition Implementation)
    (inst : Twice dependency) (value : Checked dependency.implementation.representation) (world : World [] .unit) :
    evaluate (inst.function.steps value + extraSteps) (inst.function.cells value + extraCells)
      inst.function.code (Environment.cons value Environment.empty) world =
      .success (inst.function.meaning value) world extraSteps extraCells :=
  inst.function.executes value world

theorem representation_independent (left right : Interface) (leftLaws : Laws left) (rightLaws : Laws right)
    (x : left.Carrier) (y : right.Carrier) (same : left.view x = right.view y) :
    left.view (advanceTwice left x) = right.view (advanceTwice right y) := by
  rw [advanceTwice_count left leftLaws, advanceTwice_count right rightLaws, same]

end Ral.Counter
