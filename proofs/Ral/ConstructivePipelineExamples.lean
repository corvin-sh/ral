import Ral.ConstructivePipeline
import Ral.LibraryBuffer

namespace Ral.Constructive.Pipeline.Examples

open PureTerm Library

/- Descriptions and requested tasks below do not contain construction proofs. -/

def incrementDefinition : Module.Definition (PureFunction .nat .nat) :=
  ⟨⟨"pipeline.increment", 1⟩, PureFunction.successor⟩

def incrementContract (minimum : Nat) : Contract .nat .nat :=
  ⟨fun input => minimum ≤ input.asNat,
    fun input output => output.asNat = input.asNat + 1⟩

def increment (minimum : Nat) : Component .nat .nat :=
  ⟨incrementDefinition, incrementContract minimum, ⟨"pipeline.increment-law", 1⟩, True⟩

/-- Same declared identity, deliberately different actual implementation. -/
def replacementIncrementDefinition : Module.Definition (PureFunction .nat .nat) :=
  ⟨incrementDefinition.identity, PureFunction.identity .nat⟩

def unavailableIncrement : Component .nat .nat :=
  { increment 0 with premises := False }

def arithmeticPlan : Plan .nat .nat :=
  .compose (.component (increment 0)) (.component (increment 1))

def plusTask (amount : Nat) : Contract .nat .nat :=
  ⟨fun _ => True, fun input output => output.asNat = input.asNat + amount⟩

def arithmeticTask : Module.Specification (PureFunction .nat .nat) :=
  (plusTask 2).specification ⟨"pipeline.plus-two", 1⟩

def otherArithmeticTask : Module.Specification (PureFunction .nat .nat) :=
  (plusTask 3).specification ⟨"pipeline.plus-three", 1⟩

def arithmeticDefinition : Module.Definition (PureFunction .nat .nat) :=
  arithmeticPlan.definition ⟨"pipeline.two-increments", 1⟩

def capacityIncrementDefinition :
    Module.Definition (PureFunction BinaryNatural.type BinaryNatural.type) :=
  ⟨⟨"pipeline.capacity-increment", 1⟩, BinaryNatural.successor⟩

def capacityIncrementContract : Contract BinaryNatural.type BinaryNatural.type :=
  ⟨fun _ => True,
    fun input output => BinaryNatural.value output = BinaryNatural.value input + 1⟩

def capacityIncrement : Component BinaryNatural.type BinaryNatural.type :=
  ⟨capacityIncrementDefinition, capacityIncrementContract,
    ⟨"pipeline.capacity-increment-law", 1⟩, True⟩

abbrev Buffer : Ty := Library.bufferType .nat
abbrev AppendInput : Ty := .product Buffer (.list .nat)

def appendInput (capacity : Nat) : Checked AppendInput :=
  .pair (Library.buffer capacity []) (Library.sequence [Checked.nat 7])

def prepareDefinition : Module.Definition (PureFunction BinaryNatural.type AppendInput) :=
  ⟨⟨"pipeline.prepare-buffer", 1⟩,
    (pair (call (Library.emptyBuffer .nat) (ref .zero))
      (literal (Library.sequence [Checked.nat 7]))).toFunction⟩

def prepareContract : Contract BinaryNatural.type AppendInput :=
  ⟨fun input => 1 ≤ BinaryNatural.value input,
    fun input output => output = appendInput (BinaryNatural.value input)⟩

def prepare : Component BinaryNatural.type AppendInput :=
  ⟨prepareDefinition, prepareContract, ⟨"pipeline.prepare-buffer-law", 1⟩, True⟩

def appendDefinition : Module.Definition (PureFunction AppendInput (.option Buffer)) :=
  ⟨⟨"pipeline.append-buffer", 1⟩, Library.bufferAppend .nat⟩

/-- This component promises success, not merely the library's failure-or-success
    disjunction. The representation and positive capacity are required premises. -/
def appendContract : Contract AppendInput (.option Buffer) :=
  ⟨fun input => ∃ capacity, input = appendInput capacity ∧ 1 ≤ capacity,
    fun input output => output =
      .right (Library.buffer (BinaryNatural.value input.parts.1.parts.1) [Checked.nat 7])⟩

def append : Component AppendInput (.option Buffer) :=
  ⟨appendDefinition, appendContract, ⟨"pipeline.append-buffer-success", 1⟩, True⟩

def bufferPlan : Plan BinaryNatural.type (.option Buffer) :=
  .compose (.component capacityIncrement)
    (.compose (.component prepare) (.component append))

def bufferTarget : Contract BinaryNatural.type (.option Buffer) :=
  ⟨fun _ => True, fun input output =>
    output = .right (Library.buffer (BinaryNatural.value input + 1) [Checked.nat 7])⟩

def bufferTask : Module.Specification (PureFunction BinaryNatural.type (.option Buffer)) :=
  bufferTarget.specification ⟨"pipeline.singleton-with-spare-capacity", 1⟩

def bufferDefinition : Module.Definition (PureFunction BinaryNatural.type (.option Buffer)) :=
  bufferPlan.definition ⟨"pipeline.allocate-and-append", 1⟩

/- Construction certificates: each is indexed by the actual description above. -/

theorem incrementCertificate (minimum : Nat) :
    Module.Certificate True (increment minimum).specification incrementDefinition := by
  constructor
  intro _ input _
  rfl

theorem incrementValid (minimum : Nat) : (Plan.component (increment minimum)).Valid :=
  ⟨incrementCertificate minimum, True.intro⟩

theorem incrementCompatible :
    Compatible (.component (increment 0)) (.component (increment 1)) := by
  intro input intermediate _ result
  change intermediate.asNat = input.asNat + 1 at result
  change 1 ≤ intermediate.asNat
  omega

theorem arithmeticValid : arithmeticPlan.Valid :=
  ⟨incrementValid 0, incrementValid 1, incrementCompatible⟩

def arithmeticSolution : Solution arithmeticTask :=
  completeContract arithmeticPlan ⟨"pipeline.two-increments", 1⟩
    (plusTask 2) ⟨"pipeline.plus-two", 1⟩ arithmeticValid
    (by intro input _; exact Nat.zero_le input.asNat)
    (by
      intro input output _ result
      obtain ⟨middle, first, last⟩ := result
      change middle.asNat = input.asNat + 1 at first
      change output.asNat = middle.asNat + 1 at last
      change output.asNat = input.asNat + 2
      omega)

theorem arithmeticDefinition_exact : arithmeticSolution.definition = arithmeticDefinition := rfl

theorem capacityIncrementCertificate :
    Module.Certificate True capacityIncrement.specification capacityIncrementDefinition := by
  constructor
  intro _ input _
  exact BinaryNatural.successor_value input

theorem capacityIncrementValid : (Plan.component capacityIncrement).Valid :=
  ⟨capacityIncrementCertificate, True.intro⟩

theorem prepareCertificate : Module.Certificate True prepare.specification prepareDefinition := by
  constructor
  intro _ input _
  change Checked.pair (.pair input (Library.sequence [])) (Library.sequence [Checked.nat 7]) =
    appendInput (BinaryNatural.value input)
  simp only [appendInput, Library.buffer, BinaryNatural.encode_value]
  rfl

theorem appendCertificate : Module.Certificate True append.specification appendDefinition := by
  constructor
  intro _ input allowed
  obtain ⟨capacity, representation, fits⟩ := allowed
  subst input
  change (Library.bufferAppend .nat).meaning (appendInput capacity) =
    .right (Library.buffer (BinaryNatural.value (BinaryNatural.encode capacity)) [Checked.nat 7])
  rw [BinaryNatural.value_encode]
  unfold appendInput
  rw [Library.bufferAppend_spec]
  simp [fits] <;> rfl

theorem prepareValid : (Plan.component prepare).Valid := ⟨prepareCertificate, True.intro⟩
theorem appendValid : (Plan.component append).Valid := ⟨appendCertificate, True.intro⟩

theorem prepareAppendCompatible : Compatible (.component prepare) (.component append) := by
  intro input intermediate allowed result
  exact ⟨BinaryNatural.value input, result, allowed⟩

theorem bufferValid : bufferPlan.Valid := by
  refine ⟨capacityIncrementValid, ⟨prepareValid, appendValid, prepareAppendCompatible⟩, ?_⟩
  intro input intermediate _ result
  change BinaryNatural.value intermediate = BinaryNatural.value input + 1 at result
  change 1 ≤ BinaryNatural.value intermediate
  omega

def bufferSolution : Solution bufferTask :=
  completeContract bufferPlan ⟨"pipeline.allocate-and-append", 1⟩
    bufferTarget ⟨"pipeline.singleton-with-spare-capacity", 1⟩ bufferValid
    (by intro _ _; trivial)
    (by
      intro input output _ result
      obtain ⟨capacity, incremented, prepared, representation, appended⟩ := result
      change BinaryNatural.value capacity = BinaryNatural.value input + 1 at incremented
      change prepared = appendInput (BinaryNatural.value capacity) at representation
      change output = .right (Library.buffer (BinaryNatural.value prepared.parts.1.parts.1)
        [Checked.nat 7]) at appended
      change output = .right (Library.buffer (BinaryNatural.value input + 1) [Checked.nat 7])
      rw [representation] at appended
      change output = .right (Library.buffer
        (BinaryNatural.value (BinaryNatural.encode (BinaryNatural.value capacity))) [Checked.nat 7]) at appended
      rw [BinaryNatural.value_encode] at appended
      rw [incremented] at appended
      exact appended)

theorem bufferDefinition_exact : bufferSolution.definition = bufferDefinition := rfl

/-- A real missing boundary premise: one increment does not establish a lower
    bound of two when the initial input is zero. -/
theorem impossibleIncrementCompatibility :
    ¬ Compatible (.component (increment 0)) (.component (increment 2)) := by
  intro compatible
  have impossible := compatible (.nat 0) (.nat 1) (Nat.zero_le 0) rfl
  change 2 ≤ 1 at impossible
  omega

/-- An empty buffer at zero capacity cannot be passed to the success-only append. -/
theorem zeroCapacityRejected : ¬ append.contract.pre (appendInput 0) := by
  intro allowed
  obtain ⟨capacity, representation, fits⟩ := allowed
  have equalCapacity := congrArg
    (fun value : Checked AppendInput => BinaryNatural.value value.parts.1.parts.1) representation
  change BinaryNatural.value (BinaryNatural.encode 0) =
    BinaryNatural.value (BinaryNatural.encode capacity) at equalCapacity
  simp only [BinaryNatural.value_encode] at equalCapacity
  omega

/-- A correct proof for the plus-two task is not a proof for plus-three. -/
theorem otherTaskRejected : ¬ otherArithmeticTask.law arithmeticDefinition.implementation := by
  intro wrong
  have impossible := wrong (.nat 0) True.intro
  change (0 + 1) + 1 = 0 + 3 at impossible
  omega

/-- A conditional certificate cannot discharge its own false premise. -/
theorem unavailablePremiseRejected : ¬ (Plan.component unavailableIncrement).Valid := by
  intro valid
  exact valid.2

/-- Names cannot transfer the increment certificate onto identity code. -/
theorem replacementCertificateRejected :
    ¬ Module.Certificate True (increment 0).specification replacementIncrementDefinition := by
  intro certificate
  have impossible := certificate.proves True.intro (.nat 0) (Nat.zero_le 0)
  change 0 = 0 + 1 at impossible
  omega

end Ral.Constructive.Pipeline.Examples
