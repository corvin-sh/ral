import Ral.BinaryWordData

namespace Ral.Library.BinaryZip

/-- Exact structural zip: unlike `List.zip`, an unmatched suffix is rejected. -/
def zipModel : List Bool → List Bool → Option (List (Bool × Bool))
  | [], [] => some []
  | a :: as, b :: bs => (zipModel as bs).map (fun rest => (a, b) :: rest)
  | _, _ => none

/-- The independent contract preserves the ordinary list order and every bit. -/
theorem zipModel_spec (lhs rhs : List Bool) :
    zipModel lhs rhs =
      if lhs.length = rhs.length then some (lhs.zip rhs) else none := by
  induction lhs generalizing rhs with
  | nil => cases rhs <;> simp [zipModel]
  | cons a as ih =>
    cases rhs with
    | nil => simp [zipModel]
    | cons b bs =>
      rw [zipModel, ih]
      by_cases same : as.length = bs.length <;> simp [same]

theorem zipModel_valid (lhs rhs : List Bool) (same : lhs.length = rhs.length) :
    zipModel lhs rhs = some (lhs.zip rhs) := by
  simp [zipModel_spec, same]

theorem zipModel_invalid (lhs rhs : List Bool) (different : lhs.length ≠ rhs.length) :
    zipModel lhs rhs = none := by
  simp [zipModel_spec, different]

theorem zipModel_rejected_iff (lhs rhs : List Bool) :
    zipModel lhs rhs = none ↔ lhs.length ≠ rhs.length := by
  by_cases same : lhs.length = rhs.length <;> simp [zipModel_spec, same]

/-- Traversal model for the length-bounded P0 loop. The remaining right suffix
    is retained until the final emptiness check, rather than silently dropped. -/
def scanModel : List Bool → List Bool → List (Bool × Bool) →
    Option (List Bool × List (Bool × Bool))
  | [], rhs, acc => some (rhs, acc)
  | _ :: _, [], _ => none
  | a :: as, b :: bs, acc => scanModel as bs ((a, b) :: acc)

def finishModel : Option (List Bool × List (Bool × Bool)) →
    Option (List (Bool × Bool))
  | none => none
  | some ([], acc) => some acc.reverse
  | some (_ :: _, _) => none

/-- This accumulator invariant connects the executable traversal to the
    independent exact zip, not merely to another implementation trace. -/
theorem scan_finish (lhs rhs : List Bool) (acc : List (Bool × Bool)) :
    finishModel (scanModel lhs rhs acc) =
      (zipModel lhs rhs).map (fun bits => acc.reverse ++ bits) := by
  induction lhs generalizing rhs acc with
  | nil => cases rhs <;> simp [scanModel, finishModel, zipModel]
  | cons a as ih =>
    cases rhs with
    | nil => rfl
    | cons b bs =>
      rw [scanModel, ih, zipModel]
      cases zipModel as bs <;>
        simp [List.reverse_cons, List.append_assoc]

theorem scan_finish_empty (lhs rhs : List Bool) :
    finishModel (scanModel lhs rhs []) = zipModel lhs rhs := by
  simpa using scan_finish lhs rhs []

end Ral.Library.BinaryZip
