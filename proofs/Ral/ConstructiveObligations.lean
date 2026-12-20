import Ral.ConstructiveSort
import Ral.ConstructivePipelineExamples

namespace Ral.Constructive.Obligations

/-- Each task is caller-owned; only the proposed concrete implementation differs
    between the generated and manually authored ascending clients. -/
def AscendingFirst : Prop :=
  Sorting.Examples.ascendingFirstTask.specification.law
    Sorting.Examples.ascendingFirstDefinition.implementation

def DescendingSecond : Prop :=
  Sorting.Examples.descendingSecondTask.specification.law
    Sorting.Examples.descendingSecondDefinition.implementation

def ManualFirst : Prop :=
  Sorting.Examples.ascendingFirstTask.specification.law
    Sorting.Examples.manualFirstDefinition.implementation

def Arithmetic : Prop :=
  Pipeline.Examples.arithmeticTask.law Pipeline.Examples.arithmeticDefinition.implementation

def Buffer : Prop :=
  Pipeline.Examples.bufferTask.law Pipeline.Examples.bufferDefinition.implementation

/-- Construction prerequisites are explicit obligations, not assumptions made
    trustworthy by the eventual output passing a few examples. -/
def ParameterLaw : Prop :=
  Module.Certificate True (Sorting.keySpecification Sorting.Examples.firstKey)
    Sorting.Examples.firstProjection

def ArithmeticPlanValid : Prop := Pipeline.Examples.arithmeticPlan.Valid

def BufferPlanValid : Prop := Pipeline.Examples.bufferPlan.Valid

end Ral.Constructive.Obligations
