import Ral.CompilerDiagnostics

namespace Ral.Library

open PureTerm

def tokenPartitionType : Ty := .product (.list tokenType) (.list tokenType)

def partitionTokensBody : PureTerm
    [.sum .unit (.product tokenType tokenPartitionType), .product .nat (.list tokenType)] tokenPartitionType :=
  cases (ref .zero) (literal (.pair (sequence []) (sequence [])))
    (cases (call validateToken (pair (first (ref (.successor (.successor .zero)))) (first (ref .zero))))
      (pair (first (second (ref (.successor .zero))))
        (sequenceCons (first (ref (.successor .zero))) (second (second (ref (.successor .zero))))))
      (pair (sequenceCons (ref .zero) (first (second (ref (.successor .zero)))))
        (second (second (ref (.successor .zero))))))

def partitionTokens : PureFunction (.product .nat (.list tokenType)) tokenPartitionType :=
  (sequenceFold (second (ref .zero)) partitionTokensBody).toFunction

def tokenCons (value : Checked tokenType) (tail : Checked (.list tokenType)) : Checked (.list tokenType) :=
  .roll (.right (.pair value tail))

def partitionTokensStep (capacity : Nat) (value : Checked tokenType) (acc : Checked tokenPartitionType) : Checked tokenPartitionType :=
  if TokenFits capacity value then .pair (tokenCons value acc.parts.1) acc.parts.2
  else .pair acc.parts.1 (tokenCons value acc.parts.2)

set_option backward.isDefEq.respectTransparency false in
theorem partitionTokensBody_spec (capacity : Nat) (original : List (Checked tokenType))
    (value : Checked tokenType) (acc : Checked tokenPartitionType) :
    (partitionTokensBody.run (Environment.cons (.right (.pair value acc))
      (Environment.cons (.pair (.nat capacity) (sequence original)) Environment.empty))).value =
      partitionTokensStep capacity value acc := by
  simp only [partitionTokensBody, cases_value, ref_value, Environment.cons, Checked.branch_right,
    call_value, pair_value, first_value, second_value, Checked.parts_pair, validateToken_checked_spec]
  by_cases fits : TokenFits capacity value <;>
    simp only [fits, ↓reduceIte, Checked.branch_left, Checked.branch_right, first_value,
      second_value, ref_value, Environment.cons, Checked.parts_pair, sequenceCons_value, partitionTokensStep, tokenCons] <;> rfl

theorem partitionTokens_loop (capacity : Nat) (original values : List (Checked tokenType)) :
    (sequenceFoldRun partitionTokensBody (Environment.empty.cons (.pair (.nat capacity) (sequence original))) values).value =
      .pair (sequence (values.filter (fun value => decide (TokenFits capacity value))))
        (sequence (values.filter (fun value => !decide (TokenFits capacity value)))) := by
  induction values with
  | nil => rfl
  | cons value rest ih =>
    change (partitionTokensBody.run (Environment.cons
      (.right (.pair value (sequenceFoldRun partitionTokensBody (Environment.empty.cons (.pair (.nat capacity) (sequence original))) rest).value))
      (Environment.cons (.pair (.nat capacity) (sequence original)) Environment.empty))).value = _
    rw [partitionTokensBody_spec, ih]
    by_cases fits : TokenFits capacity value <;>
      simp only [partitionTokensStep, fits, ↓reduceIte, decide_true, decide_false, List.filter_cons,
        Bool.not_true, Bool.not_false, tokenCons, Checked.parts_pair, sequence] <;> rfl

theorem partitionTokens_spec (capacity : Nat) (values : List (Checked tokenType)) :
    partitionTokens.meaning (.pair (.nat capacity) (sequence values)) =
      .pair (sequence (values.filter (fun value => decide (TokenFits capacity value))))
        (sequence (values.filter (fun value => !decide (TokenFits capacity value)))) := by
  change (sequenceFoldRun partitionTokensBody (Environment.empty.cons (.pair (.nat capacity) (sequence values)))
    (sequenceValues (sequence values))).value = _
  rw [sequenceValues_sequence, partitionTokens_loop]

/-- A compiler-library client: validate all spans, retain accepted tokens in
    source order, and sort all rejected records as diagnostics without loss. -/
def prepareTokens : PureFunction (.product .nat (.list tokenType)) tokenPartitionType :=
  (bind (call partitionTokens (ref .zero))
    (pair (first (ref .zero)) (call orderDiagnostics (second (ref .zero))))).toFunction

theorem prepareTokens_spec (capacity : Nat) (values : List (Checked tokenType)) :
    prepareTokens.meaning (.pair (.nat capacity) (sequence values)) =
      .pair (sequence (values.filter (fun value => decide (TokenFits capacity value))))
        (sequence (sortModel diagnosticOrder (values.filter (fun value => !decide (TokenFits capacity value))))) := by
  change Checked.pair (partitionTokens.meaning (.pair (.nat capacity) (sequence values))).parts.1
    (orderDiagnostics.meaning (partitionTokens.meaning (.pair (.nat capacity) (sequence values))).parts.2) = _
  rw [partitionTokens_spec]
  simp only [Checked.parts_pair, orderDiagnostics_spec]

theorem prepareTokens_valid (capacity : Nat) (values : List (Checked tokenType)) :
    ∀ value ∈ sequenceValues (prepareTokens.meaning (.pair (.nat capacity) (sequence values))).parts.1,
      TokenFits capacity value := by
  rw [prepareTokens_spec]
  simp only [Checked.parts_pair, sequenceValues_sequence]
  intro value present
  exact of_decide_eq_true (List.mem_filter.mp present).2

theorem prepareTokens_diagnostics_invalid (capacity : Nat) (values : List (Checked tokenType)) :
    ∀ value ∈ sequenceValues (prepareTokens.meaning (.pair (.nat capacity) (sequence values))).parts.2,
      ¬TokenFits capacity value := by
  rw [prepareTokens_spec]
  simp only [Checked.parts_pair, sequenceValues_sequence]
  intro value present fits
  have retained := (sortModel_perm diagnosticOrder (values.filter (fun value => !decide (TokenFits capacity value)))).mem_iff.mp present
  have rejected := (List.mem_filter.mp retained).2
  simp [fits] at rejected

theorem prepareTokens_complete (capacity : Nat) (values : List (Checked tokenType)) :
    ((sequenceValues (prepareTokens.meaning (.pair (.nat capacity) (sequence values))).parts.1) ++
      (sequenceValues (prepareTokens.meaning (.pair (.nat capacity) (sequence values))).parts.2)).Perm values := by
  rw [prepareTokens_spec]
  simp only [Checked.parts_pair, sequenceValues_sequence]
  exact ((sortModel_perm diagnosticOrder (values.filter (fun value => !decide (TokenFits capacity value)))).append_left
    (values.filter (fun value => decide (TokenFits capacity value)))).trans (List.filter_append_perm _ values)

theorem prepareTokens_diagnostics_ordered (capacity : Nat) (values : List (Checked tokenType)) :
    (sequenceValues (prepareTokens.meaning (.pair (.nat capacity) (sequence values))).parts.2).Pairwise
      (fun left right => tokenStart left ≤ tokenStart right) := by
  rw [prepareTokens_spec]
  simp only [Checked.parts_pair, sequenceValues_sequence]
  simpa only [orderDiagnostics_spec, sequenceValues_sequence] using
    orderDiagnostics_ordered (values.filter (fun value => !decide (TokenFits capacity value)))

theorem prepareTokens_executes (capacity : Nat) (values : List (Checked tokenType)) (world : World [] .unit) :
    evaluate (prepareTokens.steps (.pair (.nat capacity) (sequence values)) + extraSteps)
      (prepareTokens.cells (.pair (.nat capacity) (sequence values)) + extraCells)
      prepareTokens.code (Environment.empty.cons (.pair (.nat capacity) (sequence values))) world =
      .success (.pair (sequence (values.filter (fun value => decide (TokenFits capacity value))))
        (sequence (sortModel diagnosticOrder (values.filter (fun value => !decide (TokenFits capacity value))))))
        world extraSteps extraCells := by
  simpa only [prepareTokens_spec] using prepareTokens.executes (.pair (.nat capacity) (sequence values)) world

end Ral.Library
