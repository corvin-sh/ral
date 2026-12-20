import Ral.DomainCollectionRange

namespace Ral.DomainCollectionLaws

open Library DomainCollectionData

private theorem group_fold_none (same : Checked key → Checked key → Bool) (capacity countMax : Nat)
    (values : List (Checked key)) : values.foldl (groupStep same capacity countMax) none = none := by
  induction values with
  | nil => rfl
  | cons value rest ih => exact ih

private theorem group_fold_facts (capacity countMax : Nat) (values : List (Checked key))
    (initialGroups result : Groups key) (before : GroupsBounded capacity countMax initialGroups)
    (success : values.foldl (groupStep (fun a b => decide (a = b)) capacity countMax) (some initialGroups) = some result) :
    expandGroups result = values.reverse ++ expandGroups initialGroups ∧ GroupsBounded capacity countMax result := by
  induction values generalizing initialGroups with
  | nil => cases success; exact ⟨rfl, before⟩
  | cons value rest ih =>
    change rest.foldl (groupStep (fun a b => decide (a = b)) capacity countMax)
      (groupStep (fun a b => decide (a = b)) capacity countMax (some initialGroups) value) = some result at success
    cases step : groupStep (fun a b => decide (a = b)) capacity countMax (some initialGroups) value with
    | none => rw [step, group_fold_none] at success; cases success
    | some next =>
      rw [step] at success
      have bounded := groupStep_bounded _ capacity countMax initialGroups next value before step
      have expanded := groupStep_expansion capacity countMax initialGroups next value step
      have tail := ih next bounded success
      refine ⟨?_, tail.2⟩
      rw [tail.1, expanded]
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private theorem expand_reverse (groups : Groups key) :
    expandGroups groups.reverse = (expandGroups groups).reverse := by
  simp only [expandGroups, List.flatMap_reverse]
  have same : (List.reverse ∘ fun entry : Checked key × Nat => List.replicate entry.2 entry.1) =
      (fun entry : Checked key × Nat => List.replicate entry.2 entry.1) := by
    funext entry
    exact List.reverse_replicate
  rw [same]

/-- A successful COMPLETE traversal preserves the entire sorted input, with
    strictly positive nominally bounded multiplicities and bounded group count.
    The step equations alone are not being passed off as a full-fold theorem. -/
theorem group_model_facts (order : Order key) (capacity countMax : Nat) (values : List (Checked key))
    (groups : Groups key)
    (success : groupModel order (fun a b => decide (a = b)) capacity countMax values = some groups) :
    expandGroups groups = sortModel order values ∧ GroupsBounded capacity countMax groups := by
  cases folded : (sortModel order values).foldl
    (groupStep (fun a b => decide (a = b)) capacity countMax) (some []) with
  | none => simp only [groupModel, folded, Option.map_none] at success; cases success
  | some reversed =>
    have same : reversed.reverse = groups := by
      simpa only [groupModel, folded, Option.map_some, Option.some.injEq] using success
    subst groups
    have facts := group_fold_facts capacity countMax (sortModel order values) [] reversed
      (by simp [GroupsBounded]) folded
    refine ⟨?_, ?_⟩
    · rw [expand_reverse, facts.1]
      simp only [expandGroups, List.flatMap_nil, List.append_nil, List.reverse_reverse]
    · refine ⟨?_, ?_⟩
      · simpa only [List.length_reverse] using facts.2.1
      · intro entry member
        exact facts.2.2 entry (by simpa only [List.mem_reverse] using member)

theorem weighted_count (groups : Groups key) (value : Checked key) :
    (expandGroups groups).countP (fun item => decide (item = value)) =
      (groups.map fun entry => if entry.1 = value then entry.2 else 0).sum := by
  induction groups with
  | nil => rfl
  | cons entry rest ih =>
    simp only [expandGroups, List.flatMap_cons, List.countP_append, List.countP_replicate,
      decide_eq_true_eq, List.map_cons, List.sum_cons]
    exact congrArg (fun count => (if entry.1 = value then entry.2 else 0) + count) ih

/-- Every original duplicate is counted exactly once. This is per-value source
    multiplicity, not an equality of independently supplied aggregate oracles. -/
theorem group_multiplicity (order : Order key) (capacity countMax : Nat) (values : List (Checked key))
    (groups : Groups key)
    (success : groupModel order (fun a b => decide (a = b)) capacity countMax values = some groups)
    (value : Checked key) :
    (groups.map fun entry => if entry.1 = value then entry.2 else 0).sum =
      values.countP (fun item => decide (item = value)) := by
  rw [← weighted_count, (group_model_facts order capacity countMax values groups success).1]
  exact (sortModel_perm order values).countP_eq _

theorem group_sorted_expansion (order : Order key) (capacity countMax : Nat) (values : List (Checked key))
    (groups : Groups key)
    (success : groupModel order (fun a b => decide (a = b)) capacity countMax values = some groups) :
    (expandGroups groups).Pairwise (fun left right => order.le left right = true) := by
  rw [(group_model_facts order capacity countMax values groups success).1]
  exact sortModel_sorted order values

theorem group_client_facts (order : DomainCollection.KeyOrder key) (equality : Equality key)
    (capacity countMax : Nat) (fits : countMax ≤ 2^63 - 1) (values : List (Checked key)) (groups : Groups key)
    (success : groupModel order.toOrder (fun a b => decide (a = b)) capacity countMax values = some groups) :
    (DomainCollection.groupClient order equality capacity countMax fits).val.meaning (sequence values) =
      .right (encodeGroups groups) ∧ expandGroups groups = sortModel order.toOrder values ∧
      GroupsBounded capacity countMax groups := by
  refine ⟨?_, group_model_facts order.toOrder capacity countMax values groups success⟩
  have executes := (DomainCollection.groupClient order equality capacity countMax fits).property.2 values
  simpa only [success, Option.map_some, Library.optional] using executes

end Ral.DomainCollectionLaws
