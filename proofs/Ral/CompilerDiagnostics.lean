import Ral.CompilerTokens
import Ral.LibrarySort

namespace Ral.Library

/-- Diagnostic records retain offset, extent and opaque code. The layout is
    structural, like tokenType; ordering never interprets or drops payloads. -/
def diagnosticOrder : Order tokenType := byKey (.product .nat .nat)
def orderDiagnostics : PureFunction (.list tokenType) (.list tokenType) := sort diagnosticOrder

theorem orderDiagnostics_spec (values : List (Checked tokenType)) :
    orderDiagnostics.meaning (sequence values) = sequence (sortModel diagnosticOrder values) :=
  sort_spec diagnosticOrder values

theorem orderDiagnostics_permutation (values : List (Checked tokenType)) :
    (sequenceValues (orderDiagnostics.meaning (sequence values))).Perm values :=
  sort_permutation diagnosticOrder values

theorem orderDiagnostics_ordered (values : List (Checked tokenType)) :
    (sequenceValues (orderDiagnostics.meaning (sequence values))).Pairwise
      (fun left right => tokenStart left ≤ tokenStart right) := by
  apply List.Pairwise.imp ?_ (sort_ordered diagnosticOrder values)
  intro left right ordered
  exact of_decide_eq_true ordered

end Ral.Library
