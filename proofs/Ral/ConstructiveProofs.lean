import Ral.ConstructiveObligations

namespace Ral.Constructive.Proofs

/-- The same Solution elimination is used regardless of implementation origin. -/
theorem ascendingFirst : Obligations.AscendingFirst :=
  Sorting.Examples.ascendingFirst.solves

theorem descendingSecond : Obligations.DescendingSecond :=
  Sorting.Examples.descendingSecond.solves

theorem manualFirst : Obligations.ManualFirst :=
  Sorting.Examples.manualFirst.solves

theorem arithmetic : Obligations.Arithmetic :=
  Pipeline.Examples.arithmeticSolution.solves

theorem buffer : Obligations.Buffer :=
  Pipeline.Examples.bufferSolution.solves

theorem parameterLaw : Obligations.ParameterLaw :=
  Sorting.Examples.firstProjection_certificate

theorem arithmeticPlanValid : Obligations.ArithmeticPlanValid :=
  Pipeline.Examples.arithmeticValid

theorem bufferPlanValid : Obligations.BufferPlanValid :=
  Pipeline.Examples.bufferValid

end Ral.Constructive.Proofs
