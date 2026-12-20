import Ral.EvolutionData

namespace Ral.DomainEvolution

open PureTerm Library SnapshotData EvolutionData

@[simp] private theorem identity_spec (x : Checked a) :
    (PureFunction.identity a).meaning x = x := rfl

private def negate (f : PureFunction a .boolean) : PureFunction a .boolean :=
  choose f (constant (boolean false)) (constant (boolean true))
@[simp] private theorem negate_spec (f : PureFunction a .boolean) (x : Checked a) :
    (negate f).meaning x = boolean (!DomainAuthority.truth (f.meaning x)) := by
  simp only [negate, choose_spec, constant_spec]
  cases DomainAuthority.truth (f.meaning x) <;> rfl
private def disjoin (f g : PureFunction a .boolean) : PureFunction a .boolean :=
  choose f (constant (boolean true)) g
@[simp] private theorem disjoin_spec (f g : PureFunction a .boolean) (x : Checked a) :
    (disjoin f g).meaning x = boolean
      (DomainAuthority.truth (f.meaning x) || DomainAuthority.truth (g.meaning x)) := by
  simp only [disjoin, choose_spec, constant_spec]
  rw [← DomainAuthority.boolean_truth (g.meaning x)]
  simp only [DomainAuthority.truth_boolean]
  cases DomainAuthority.truth (f.meaning x) <;> rfl

private def equals (e : Equality b) (f g : PureFunction a b) : PureFunction a .boolean :=
  (fork f g).compose e.compare
@[simp] private theorem equals_spec (e : Equality b) (f g : PureFunction a b) (x : Checked a) :
    (equals e f g).meaning x = boolean (decide (f.meaning x = g.meaning x)) := by
  simp only [equals, PureFunction.compose_meaning, fork_spec, e.correct]

private def numberIs (f : PureFunction a Number) (n : Nat) : PureFunction a .boolean :=
  equals BinaryNatural.equality f (constant (BinaryNatural.encode n))
@[simp] private theorem numberIs_spec (f : PureFunction a Number) (n : Nat) (x : Checked a) :
    (numberIs f n).meaning x = boolean (decide (BinaryNatural.value (f.meaning x) = n)) := by
  simp only [numberIs, equals_spec, constant_spec]
  change boolean (decide (f.meaning x = BinaryNatural.encode n)) =
    boolean (decide (BinaryNatural.value (f.meaning x) = n))
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor
  · intro h; rw [h, BinaryNatural.value_encode]
  · intro h; apply BinaryNatural.value_injective; simpa only [BinaryNatural.value_encode] using h

private def empty (item : Ty) : PureFunction (.list item) .boolean :=
  (cases (unroll (ref .zero)) (literal (boolean true)) (literal (boolean false))).toFunction
@[simp] private theorem empty_spec (rows : List (Checked item)) :
    (empty item).meaning (sequence rows) = boolean rows.isEmpty := by cases rows <;> rfl

private def anyWith (predicate : PureFunction (.product ctx item) .boolean) :
    PureFunction (.product ctx (.list item)) .boolean :=
  negate (RetentionData.allWith (negate predicate))
private theorem anyWith_spec (predicate : PureFunction (.product ctx item) .boolean)
    (model : Checked ctx → Checked item → Bool)
    (correct : ∀ c row, predicate.meaning (.pair c row) = boolean (model c row))
    (x : Checked (.product ctx (.list item))) :
    (anyWith predicate).meaning x =
      boolean ((sequenceValues x.parts.2).any (model x.parts.1)) := by
  have negCorrect : ∀ c row, (negate predicate).meaning (.pair c row) = boolean (!(model c row)) := by
    intro c row; simp only [negate_spec, correct, DomainAuthority.truth_boolean]
  simp only [anyWith, negate_spec,
    RetentionData.allWith_spec (negate predicate) (fun c row => !(model c row)) negCorrect,
    DomainAuthority.truth_boolean]
  congr 1
  induction sequenceValues x.parts.2 with
  | nil => rfl
  | cons h t ih => simp [List.all_cons, List.any_cons, ih, Bool.not_and, Bool.not_not]

private def hCode : PureFunction (Input old new context) Header := fst _ _
private def histCode : PureFunction (Input old new context) History :=
  (snd _ _).compose (fst _ _)
private def mCode : PureFunction (Input old new context) Metadata :=
  (second (second (ref .zero)) |> first).toFunction
private def sourceCode : PureFunction (Input old new context) (.list (Row old)) :=
  (first (first (second (second (second (ref .zero)))))).toFunction
private def stagedCode : PureFunction (Input old new context) (.list (Stage old new)) :=
  (second (first (second (second (second (ref .zero)))))).toFunction
private def ctxCode : PureFunction (Input old new context) context :=
  (first (second (second (second (second (ref .zero)))))).toFunction
private def boxCode : PureFunction (Input old new context) Outbox :=
  (second (second (second (second (second (ref .zero)))))).toFunction
private def signatureCode : PureFunction Metadata Identity := (first (second (ref .zero))).toFunction
private def phaseCode : PureFunction Metadata Number := (first (second (second (ref .zero)))).toFunction
private def cursorCode : PureFunction Metadata Cursor := (second (second (second (ref .zero)))).toFunction

@[simp] private theorem hCode_spec (x : Checked (Input old new context)) : hCode.meaning x = header x := rfl
@[simp] private theorem histCode_spec (x : Checked (Input old new context)) : histCode.meaning x = histories x := rfl
@[simp] private theorem mCode_spec (x : Checked (Input old new context)) : mCode.meaning x = metadata x := rfl
@[simp] private theorem sourceCode_spec (x : Checked (Input old new context)) :
    sourceCode.meaning x = sequence (source x) := (sequence_sequenceValues _).symm
@[simp] private theorem stagedCode_spec (x : Checked (Input old new context)) :
    stagedCode.meaning x = sequence (staged x) := (sequence_sequenceValues _).symm
@[simp] private theorem ctxCode_spec (x : Checked (Input old new context)) : ctxCode.meaning x = durable x := rfl
@[simp] private theorem boxCode_spec (x : Checked (Input old new context)) : boxCode.meaning x = outbox x := rfl
@[simp] private theorem signatureCode_spec (m : Checked Metadata) : signatureCode.meaning m = signature m := rfl
@[simp] private theorem cursorCode_spec (m : Checked Metadata) : cursorCode.meaning m = cursor m := rfl
@[simp] private theorem phaseCode_spec (m : Checked Metadata) : BinaryNatural.value (phaseCode.meaning m) = phase m := rfl

/-- Unlike a clamped signed conversion, the initial -1 admits id zero. -/
def beyondCursor : PureFunction (.product Cursor (Row old)) .boolean :=
  (cases (first (ref .zero)) (literal (boolean true))
    (call (negate BinaryNatural.lessEqual)
      (pair (first (second (ref (.successor .zero)))) (ref .zero)))).toFunction

private theorem cursor_cases (c : Checked Cursor) :
    c = Checked.left Checked.unit ∨ ∃ n, c = Checked.right n := by
  obtain ⟨raw, typed⟩ := c
  cases typed with
  | left h => cases h; exact .inl rfl
  | right h => exact .inr ⟨⟨_, h⟩, rfl⟩

theorem beyondCursor_spec (c : Checked Cursor) (row : Checked (Row old)) :
    beyondCursor.meaning (.pair c row) = boolean (beyond c row) := by
  rcases cursor_cases c with h | ⟨n, h⟩
  · subst c; rfl
  · subst c
    change (negate BinaryNatural.lessEqual).meaning (.pair row.parts.1 n) = _
    simp only [negate_spec, BinaryNatural.lessEqual_checked, DomainAuthority.truth_boolean,
      beyond, Checked.branch_right, rowId]
    congr 1
    change (!decide (BinaryNatural.value row.parts.1 ≤ BinaryNatural.value n)) =
      decide (BinaryNatural.value n < BinaryNatural.value row.parts.1)
    by_cases hle : BinaryNatural.value row.parts.1 ≤ BinaryNatural.value n
    · have hlt : ¬ BinaryNatural.value n < BinaryNatural.value row.parts.1 := by omega
      simp [hle, hlt]
    · have hlt : BinaryNatural.value n < BinaryNatural.value row.parts.1 := by omega
      simp [hle, hlt]

private def candidate : PureFunction (.product (Input old new context) (Row old)) .boolean :=
  (fork ((fst _ _).compose (mCode.compose cursorCode)) (snd _ _)).compose beyondCursor
private theorem candidate_spec (x : Checked (Input old new context)) (row : Checked (Row old)) :
    candidate.meaning (.pair x row) = boolean (beyond (cursor (metadata x)) row) := by
  simp only [candidate, PureFunction.compose_meaning, fork_spec, fst_spec, snd_spec,
    Checked.parts_pair, mCode_spec, cursorCode_spec, beyondCursor_spec]

private def boundedSort (item : Ty) : PureFunction (.list (Row item)) (.list (Row item)) :=
  (sort (rowOrder item)).compose
    ((fork (constant (.nat 128)) (PureFunction.identity _)).compose (Traversal.takeRows _))
private theorem boundedSort_spec (rows : List (Checked (Row item))) :
    (boundedSort item).meaning (sequence rows) = sequence ((sortModel (rowOrder item) rows).take 128) := by
  simp only [boundedSort, PureFunction.compose_meaning, sort_spec, fork_spec,
    constant_spec, identity_spec, Traversal.takeRows_spec]

def selectBackfill : PureFunction (Input old new context) (.list (Row old)) :=
  ((fork (PureFunction.identity _) sourceCode).compose (RetentionData.filterWith candidate)).compose (boundedSort old)

theorem selectBackfill_spec (x : Checked (Input old new context)) :
    selectBackfill.meaning x = sequence (backfill x) := by
  simp only [selectBackfill, PureFunction.compose_meaning, fork_spec, identity_spec, sourceCode_spec,
    RetentionData.filterWith_spec candidate (fun x r => beyond (cursor (metadata x)) r) candidate_spec,
    Checked.parts_pair, sequenceValues_sequence, boundedSort_spec]
  rfl

private def differentId : PureFunction (.product (Stage old new) (Row old)) .boolean :=
  negate (equals BinaryNatural.equality ((fst _ _).compose (fst _ _)) ((snd _ _).compose (fst _ _)))
private theorem differentId_spec (s : Checked (Stage old new)) (r : Checked (Row old)) :
    differentId.meaning (.pair s r) = boolean (decide (stageId s ≠ rowId r)) := by
  simp only [differentId, negate_spec, equals_spec, PureFunction.compose_meaning,
    fst_spec, snd_spec, Checked.parts_pair, DomainAuthority.truth_boolean]
  change boolean (!decide (s.parts.1 = r.parts.1)) =
    boolean (decide (stageId s ≠ rowId r))
  congr 1
  have eq : s.parts.1 = r.parts.1 ↔ stageId s = rowId r :=
    ⟨congrArg BinaryNatural.value, BinaryNatural.value_injective⟩
  simp only [eq]
  by_cases h : stageId s = rowId r <;> simp [h]

private def missing : PureFunction (.product (Input old new context) (Stage old new)) .boolean :=
  (fork (snd _ _) ((fst _ _).compose sourceCode)).compose (RetentionData.allWith differentId)
private theorem missing_spec (x : Checked (Input old new context)) (s : Checked (Stage old new)) :
    missing.meaning (.pair x s) = boolean ((source x).all (fun r => decide (stageId s ≠ rowId r))) := by
  simp only [missing, PureFunction.compose_meaning, fork_spec, fst_spec, snd_spec, Checked.parts_pair,
    sourceCode_spec, RetentionData.allWith_spec differentId
      (fun s r => decide (stageId s ≠ rowId r)) differentId_spec, sequenceValues_sequence]
  rfl

def selectObsolete : PureFunction (Input old new context) (.list (Stage old new)) :=
  ((fork (PureFunction.identity _) stagedCode).compose (RetentionData.filterWith missing)).compose
    ((fork (constant (.nat 128)) (PureFunction.identity _)).compose (Traversal.takeRows _))

theorem selectObsolete_spec (x : Checked (Input old new context)) :
    selectObsolete.meaning x = sequence (obsolete x) := by
  simp only [selectObsolete, PureFunction.compose_meaning, fork_spec, identity_spec, stagedCode_spec,
    RetentionData.filterWith_spec missing (fun x s => (source x).all (fun r => decide (stageId s ≠ rowId r))) missing_spec,
    Checked.parts_pair, sequenceValues_sequence, constant_spec, Traversal.takeRows_spec]
  rfl

private def savedEqual (p : Policy old new context) : PureFunction (.product (Row old) (Stage old new)) .boolean :=
  conjunction
    (equals BinaryNatural.equality ((fst _ _).compose (fst _ _)) ((snd _ _).compose (fst _ _)))
    (equals p.oldEquality ((fst _ _).compose (snd _ _)) ((snd _ _).compose ((snd _ _).compose (fst _ _))))
private theorem savedEqual_spec (p : Policy old new context) (r : Checked (Row old)) (s : Checked (Stage old new)) :
    (savedEqual p).meaning (.pair r s) = boolean (unchanged r s) := by
  simp only [savedEqual, conjunction_spec, equals_spec, PureFunction.compose_meaning,
    fst_spec, snd_spec, Checked.parts_pair, DomainAuthority.truth_boolean]
  congr 1
  have eq : r.parts.1 = s.parts.1 ↔ rowId r = stageId s :=
    ⟨congrArg BinaryNatural.value, BinaryNatural.value_injective⟩
  simp only [unchanged, eq]
  rfl

private def changedCode (p : Policy old new context) : PureFunction (.product (Input old new context) (Row old)) .boolean :=
  negate ((fork (snd _ _) ((fst _ _).compose stagedCode)).compose (anyWith (savedEqual p)))
private theorem changedCode_spec (p : Policy old new context) (x : Checked (Input old new context)) (r : Checked (Row old)) :
    (changedCode p).meaning (.pair x r) = boolean (changed x r) := by
  simp only [changedCode, negate_spec, PureFunction.compose_meaning, fork_spec,
    fst_spec, snd_spec, Checked.parts_pair, stagedCode_spec,
    anyWith_spec (savedEqual p) unchanged (savedEqual_spec p), sequenceValues_sequence,
    DomainAuthority.truth_boolean]
  rfl

def selectRefresh (p : Policy old new context) : PureFunction (Input old new context) (.list (Row old)) :=
  ((fork (PureFunction.identity _) sourceCode).compose (RetentionData.filterWith (changedCode p))).compose (boundedSort old)

theorem selectRefresh_spec (p : Policy old new context) (x : Checked (Input old new context)) :
    (selectRefresh p).meaning x = sequence (refresh x) := by
  simp only [selectRefresh, PureFunction.compose_meaning, fork_spec, identity_spec, sourceCode_spec,
    RetentionData.filterWith_spec (changedCode p) changed (changedCode_spec p),
    Checked.parts_pair, sequenceValues_sequence, boundedSort_spec]
  rfl

private def convertRow (p : Policy old new context) : PureFunction (Row old) (Stage old new) :=
  fork (fst _ _) (fork (snd _ _) ((snd _ _).compose p.mapper))
private theorem convertRow_spec (p : Policy old new context) (r : Checked (Row old)) :
    (convertRow p).meaning r = converted p r := by
  simp only [convertRow, fork_spec, fst_spec, snd_spec, PureFunction.compose_meaning, p.mapper_correct]
  rfl
private def conversionValid (p : Policy old new context) : PureFunction (Row old) .boolean :=
  conjunction ((snd _ _).compose p.sourceCheck) (((snd _ _).compose p.mapper).compose p.targetCheck)
private theorem conversionValid_spec (p : Policy old new context) (r : Checked (Row old)) :
    (conversionValid p).meaning r = boolean (convertedOK p r) := by
  simp only [conversionValid, conjunction_spec, PureFunction.compose_meaning, snd_spec,
    p.source_correct, p.mapper_correct, p.target_correct, DomainAuthority.truth_boolean]
  rfl

private def targetCode : PureFunction (Stage old new) (Row new) :=
  fork (fst _ _) ((snd _ _).compose (snd _ _))
private theorem targetCode_spec (s : Checked (Stage old new)) : targetCode.meaning s = targetRow s := rfl
private def targetsCode : PureFunction (Input old new context) (.list (Row new)) :=
  stagedCode.compose (map targetCode)
private theorem targetsCode_spec (x : Checked (Input old new context)) :
    targetsCode.meaning x = sequence ((staged x).map targetRow) := by
  simp only [targetsCode, PureFunction.compose_meaning, stagedCode_spec, map_spec]
  rw [show targetCode.meaning = @targetRow old new from funext targetCode_spec]

private def stageValid (p : Policy old new context) : PureFunction (Stage old new) .boolean :=
  conjunction (((snd _ _).compose (fst _ _)).compose p.sourceCheck)
    (conjunction (((snd _ _).compose (snd _ _)).compose p.targetCheck)
      (equals p.newEquality ((snd _ _).compose (snd _ _)) (((snd _ _).compose (fst _ _)).compose p.mapper)))
private theorem stageValid_spec (p : Policy old new context) (s : Checked (Stage old new)) :
    (stageValid p).meaning s = boolean (stagedOK p s) := by
  simp only [stageValid, conjunction_spec, PureFunction.compose_meaning, fst_spec, snd_spec,
    p.source_correct, p.target_correct, equals_spec, p.mapper_correct, DomainAuthority.truth_boolean]
  rfl

private def allRows (f : PureFunction item .boolean) : PureFunction (.list item) .boolean :=
  (fork (constant Checked.unit) (PureFunction.identity _)).compose (RetentionData.allWith ((snd _ _).compose f))
private theorem allRows_spec (f : PureFunction item .boolean) (model : Checked item → Bool)
    (correct : ∀ r, f.meaning r = boolean (model r)) (rows : List (Checked item)) :
    (allRows f).meaning (sequence rows) = boolean (rows.all model) := by
  have hc : ∀ (c : Checked Ty.unit) r, (((snd _ _).compose f)).meaning (.pair c r) = boolean (model r) := by
    intro c r; simp only [PureFunction.compose_meaning, snd_spec, Checked.parts_pair, correct]
  simp only [allRows, PureFunction.compose_meaning, fork_spec, constant_spec, identity_spec,
    RetentionData.allWith_spec ((snd _ _).compose f) (fun _ r => model r) hc,
    Checked.parts_pair, sequenceValues_sequence]

private def sourceMatched (p : Policy old new context) : PureFunction (.product (Input old new context) (Row old)) .boolean :=
  (fork (snd _ _) ((fst _ _).compose stagedCode)).compose (anyWith (savedEqual p))
private theorem sourceMatched_spec (p : Policy old new context) (x : Checked (Input old new context)) (r : Checked (Row old)) :
    (sourceMatched p).meaning (.pair x r) = boolean ((staged x).any (unchanged r)) := by
  simp only [sourceMatched, PureFunction.compose_meaning, fork_spec, fst_spec, snd_spec,
    Checked.parts_pair, stagedCode_spec, anyWith_spec (savedEqual p) unchanged (savedEqual_spec p), sequenceValues_sequence]
private def reverseSaved (p : Policy old new context) : PureFunction (.product (Stage old new) (Row old)) .boolean :=
  (fork (snd _ _) (fst _ _)).compose (savedEqual p)
private theorem reverseSaved_spec (p : Policy old new context) (s : Checked (Stage old new)) (r : Checked (Row old)) :
    (reverseSaved p).meaning (.pair s r) = boolean (unchanged r s) := by
  simp only [reverseSaved, PureFunction.compose_meaning, fork_spec, fst_spec, snd_spec,
    Checked.parts_pair, savedEqual_spec]
private def stageMatched (p : Policy old new context) : PureFunction (.product (Input old new context) (Stage old new)) .boolean :=
  (fork (snd _ _) ((fst _ _).compose sourceCode)).compose (anyWith (reverseSaved p))
private theorem stageMatched_spec (p : Policy old new context) (x : Checked (Input old new context)) (s : Checked (Stage old new)) :
    (stageMatched p).meaning (.pair x s) = boolean ((source x).any (fun r => unchanged r s)) := by
  simp only [stageMatched, PureFunction.compose_meaning, fork_spec, fst_spec, snd_spec,
    Checked.parts_pair, sourceCode_spec,
    anyWith_spec (reverseSaved p) (fun s r => unchanged r s) (reverseSaved_spec p), sequenceValues_sequence]

def checkReconciled (p : Policy old new context) : PureFunction (Input old new context) .boolean :=
  conjunction
    ((fork (PureFunction.identity _) sourceCode).compose (RetentionData.allWith (sourceMatched p)))
    ((fork (PureFunction.identity _) stagedCode).compose (RetentionData.allWith (stageMatched p)))
theorem checkReconciled_spec (p : Policy old new context) (x : Checked (Input old new context)) :
    (checkReconciled p).meaning x = boolean (reconciled x) := by
  simp only [checkReconciled, conjunction_spec, PureFunction.compose_meaning, fork_spec,
    identity_spec, sourceCode_spec, stagedCode_spec,
    RetentionData.allWith_spec (sourceMatched p) (fun x r => (staged x).any (unchanged r)) (sourceMatched_spec p),
    RetentionData.allWith_spec (stageMatched p) (fun x s => (source x).any (fun r => unchanged r s)) (stageMatched_spec p),
    Checked.parts_pair, sequenceValues_sequence, DomainAuthority.truth_boolean]
  rfl

private def sameRowId : PureFunction (.product (Row item) (Row item)) .boolean :=
  equals BinaryNatural.equality ((fst _ _).compose (fst _ _)) ((snd _ _).compose (fst _ _))
private theorem sameRowId_spec (r s : Checked (Row item)) :
    sameRowId.meaning (.pair r s) = boolean (decide (rowId r = rowId s)) := by
  simp only [sameRowId, equals_spec, PureFunction.compose_meaning, fst_spec, snd_spec, Checked.parts_pair]
  change boolean (decide (r.parts.1 = s.parts.1)) = boolean (decide (rowId r = rowId s))
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact ⟨congrArg BinaryNatural.value, BinaryNatural.value_injective⟩
private def oneId : PureFunction (.product (.list (Row item)) (Row item)) .boolean :=
  numberIs (((fork (snd _ _) (fst _ _)).compose (RetentionData.filterWith sameRowId)).compose (BinaryNatural.length _)) 1
private theorem oneId_spec (rows : Checked (.list (Row item))) (r : Checked (Row item)) :
    oneId.meaning (.pair rows r) = boolean
      (((sequenceValues rows).filter (fun s => decide (rowId r = rowId s))).length == 1) := by
  simp only [oneId, numberIs_spec, PureFunction.compose_meaning, fork_spec, fst_spec, snd_spec,
    Checked.parts_pair, RetentionData.filterWith_spec sameRowId (fun r s => decide (rowId r = rowId s)) sameRowId_spec,
    BinaryNatural.length_spec, BinaryNatural.value_encode]
  congr 1

def checkUniqueIds (item : Ty) : PureFunction (.list (Row item)) .boolean :=
  (fork (PureFunction.identity _) (PureFunction.identity _)).compose (RetentionData.allWith oneId)
theorem checkUniqueIds_spec (rows : List (Checked (Row item))) :
    (checkUniqueIds item).meaning (sequence rows) = boolean (uniqueIds rows) := by
  simp only [checkUniqueIds, PureFunction.compose_meaning, fork_spec, identity_spec,
    RetentionData.allWith_spec oneId
      (fun rows r => ((sequenceValues rows).filter (fun s => decide (rowId r = rowId s))).length == 1) oneId_spec,
    Checked.parts_pair, sequenceValues_sequence]
  rfl

private def boxAllowed : PureFunction Outbox .boolean :=
  disjoin (numberIs (fst _ _) 0)
    (disjoin (numberIs (fst _ _) 2) (conjunction (numberIs (fst _ _) 1) ((snd _ _).compose (empty _))))
private theorem boxAllowed_spec (box : Checked Outbox) : boxAllowed.meaning box = boolean (outboxOK box) := by
  simp only [boxAllowed, disjoin_spec, conjunction_spec, numberIs_spec, fst_spec,
    PureFunction.compose_meaning, snd_spec, DomainAuthority.truth_boolean]
  rw [← sequence_sequenceValues box.parts.2, empty_spec]
  simp only [DomainAuthority.truth_boolean]
  rfl
private def upgradeBox : PureFunction Outbox Outbox :=
  choose (numberIs (fst _ _) 1) (fork (constant (BinaryNatural.encode 2)) (snd _ _)) (PureFunction.identity _)
private theorem upgradeBox_spec (box : Checked Outbox) : upgradeBox.meaning box = upgradedOutbox box := by
  simp only [upgradeBox, choose_spec, numberIs_spec, fst_spec, DomainAuthority.truth_boolean,
    fork_spec, constant_spec, snd_spec, identity_spec]
  change (if decide (BinaryNatural.value box.parts.1 = 1) then
    .pair (BinaryNatural.encode 2) box.parts.2 else box) = upgradedOutbox box
  simp only [decide_eq_true_eq, upgradedOutbox]

def checkCutover (p : Policy old new context) : PureFunction (Input old new context) .boolean :=
  conjunction (checkReconciled p)
    (conjunction (stagedCode.compose (allRows (stageValid p)))
      (conjunction (sourceCode.compose (checkUniqueIds old))
        (conjunction (targetsCode.compose (checkUniqueIds new))
          (conjunction (ctxCode.compose p.keysCheck)
            (conjunction ((fork ctxCode targetsCode).compose p.constraintCheck)
              (if p.lastTable then boxCode.compose boxAllowed else constant (boolean true)))))))

theorem checkCutover_spec (p : Policy old new context) (x : Checked (Input old new context)) :
    (checkCutover p).meaning x = boolean (cutoverOK p x) := by
  cases last : p.lastTable <;>
    simp only [checkCutover, last, Bool.false_eq_true, ↓reduceIte,
      conjunction_spec, checkReconciled_spec, PureFunction.compose_meaning,
      stagedCode_spec, allRows_spec (stageValid p) (stagedOK p) (stageValid_spec p),
      sourceCode_spec, checkUniqueIds_spec, targetsCode_spec, ctxCode_spec, p.keys_correct,
      fork_spec, p.constraint_correct, boxCode_spec, boxAllowed_spec, constant_spec,
      DomainAuthority.truth_boolean, cutoverOK, last, Bool.false_eq_true, ↓reduceIte]

private def lastBody (item : Ty) :
    PureTerm [.sum .unit (.product (Row item) Cursor), .list (Row item)] Cursor :=
  cases (ref .zero) (literal (.left .unit))
    (cases (second (ref .zero))
      (right (first (first (ref (.successor .zero)))))
      (right (ref .zero)))

private theorem last_loop (env : Environment [.list (Row item)]) (rows : List (Checked (Row item))) :
    (sequenceFoldRun (lastBody item) env rows).value = lastCursor rows := by
  induction rows with
  | nil => rfl
  | cons head tail ih =>
    change ((lastBody item).run (env.cons (.right (.pair head
      (sequenceFoldRun (lastBody item) env tail).value)))).value = _
    rw [ih]
    rcases cursor_cases (lastCursor tail) with h | ⟨n, h⟩ <;>
      simp only [lastBody, cases_value, literal_value, second_value, ref_value,
        Environment.cons, Checked.branch_right, Checked.parts_pair, h,
        Checked.branch_left, right_value, first_value, lastCursor] <;> rfl

def finalCursor (item : Ty) : PureFunction (.list (Row item)) Cursor :=
  (sequenceFold (ref .zero) (lastBody item)).toFunction
theorem finalCursor_spec (rows : List (Checked (Row item))) :
    (finalCursor item).meaning (sequence rows) = lastCursor rows := by
  change (sequenceFoldRun (lastBody item) (Environment.empty.cons (sequence rows))
    (sequenceValues (sequence rows))).value = _
  rw [sequenceValues_sequence]
  exact last_loop _ _

private def metadataWith (p : Policy old new context) (phase : Checked Number)
    (c : PureFunction a Cursor) : PureFunction a Metadata :=
  fork (constant (BinaryNatural.encode 1))
    (fork (constant p.signature) (fork (constant phase) c))
private theorem metadataWith_spec (p : Policy old new context) (phase : Checked Number)
    (c : PureFunction a Cursor) (x : Checked a) :
    (metadataWith p phase c).meaning x = makeMetadata p.signature phase (c.meaning x) := rfl

private def proposalCode (action : Nat) (m : PureFunction a Metadata)
    (inserts : PureFunction a (.list (Stage old new))) (deletes : PureFunction a (.list Number))
    (rows : PureFunction a (.list (Row new))) (h : PureFunction a Header)
    (ctx : PureFunction a context) (box : PureFunction a Outbox) : PureFunction a (Proposal old new context) :=
  fork (number action) (fork m (fork inserts (fork deletes (fork rows (fork h (fork ctx box))))))
private theorem proposalCode_spec (action : Nat) (m : PureFunction a Metadata)
    (inserts : PureFunction a (.list (Stage old new))) (deletes : PureFunction a (.list Number))
    (rows : PureFunction a (.list (Row new))) (h : PureFunction a Header)
    (ctx : PureFunction a context) (box : PureFunction a Outbox) (x : Checked a) :
    (proposalCode action m inserts deletes rows h ctx box).meaning x =
      proposal action (m.meaning x) (sequenceValues (inserts.meaning x))
        (sequenceValues (deletes.meaning x)) (sequenceValues (rows.meaning x))
        (h.meaning x) (ctx.meaning x) (box.meaning x) := by
  simp only [proposalCode, fork_spec, number, constant_spec, proposal, sequence_sequenceValues]

private def accept : PureFunction (Proposal old new context) (Result old new context) :=
  (right (ref .zero)).toFunction
@[simp] private theorem accept_spec (p : Checked (Proposal old new context)) :
    accept.meaning p = .right p := rfl
private def reject (reason : Nat) : PureFunction a (Result old new context) :=
  constant (.left (.nat reason))
@[simp] private theorem reject_spec (reason : Nat) (x : Checked a) :
    (reject (old := old) (new := new) (context := context) reason).meaning x = .left (.nat reason) := rfl

private def idleProposal (action : Nat) (m : PureFunction (Input old new context) Metadata) :
    PureFunction (Input old new context) (Result old new context) :=
  (proposalCode action m (constant (sequence [])) (constant (sequence []))
    (constant (sequence [])) hCode ctxCode boxCode).compose accept
private theorem idleProposal_spec (action : Nat) (m : PureFunction (Input old new context) Metadata)
    (x : Checked (Input old new context)) :
    (idleProposal action m).meaning x =
      .right (proposal action (m.meaning x) [] [] [] (header x) (durable x) (outbox x)) := by
  simp only [idleProposal, PureFunction.compose_meaning, proposalCode_spec, constant_spec,
    sequenceValues_sequence, hCode_spec, ctxCode_spec, boxCode_spec, accept_spec]

def initializeStep (p : Policy old new context) : PureFunction (Input old new context) (Result old new context) :=
  (proposalCode 0 (constant (initialMetadata p)) (constant (sequence []))
    (constant (sequence [])) (constant (sequence []))
    (fork (constant p.activeSchema) (hCode.compose (snd _ _))) ctxCode boxCode).compose accept
theorem initialize_spec (p : Policy old new context) (x : Checked (Input old new context)) :
    (initializeStep p).meaning x =
      .right (proposal 0 (initialMetadata p) [] [] []
        (.pair p.activeSchema (header x).parts.2) (durable x) (outbox x)) := by
  simp only [initializeStep, PureFunction.compose_meaning, proposalCode_spec, constant_spec,
    sequenceValues_sequence, fork_spec, hCode_spec, snd_spec, ctxCode_spec, boxCode_spec, accept_spec]

private def batchCode (p : Policy old new context) (action : Nat) :
    PureFunction (.product (Input old new context) (.list (Row old))) (Result old new context) :=
  (proposalCode action
    (if action = 1 then metadataWith p BinaryNatural.zero ((snd _ _).compose (finalCursor old))
      else (fst _ _).compose mCode)
    ((snd _ _).compose (map (convertRow p))) (constant (sequence [])) (constant (sequence []))
    ((fst _ _).compose hCode) ((fst _ _).compose ctxCode) ((fst _ _).compose boxCode)).compose accept

private theorem batchCode_spec (p : Policy old new context) (action : Nat)
    (x : Checked (Input old new context)) (rows : List (Checked (Row old))) :
    (batchCode p action).meaning (.pair x (sequence rows)) = .right (batchProposal p x action rows) := by
  have mapped : (convertRow p).meaning = converted p := funext (convertRow_spec p)
  by_cases h : action = 1 <;>
    simp only [batchCode, h, ↓reduceIte, PureFunction.compose_meaning, proposalCode_spec,
      metadataWith_spec, fst_spec, snd_spec, Checked.parts_pair, finalCursor_spec,
      map_spec, mapped, constant_spec, sequenceValues_sequence,
      hCode_spec, ctxCode_spec, boxCode_spec, mCode_spec, accept_spec, batchProposal, h, ↓reduceIte]

private def pruneCode : PureFunction (.product (Input old new context) (.list (Stage old new))) (Result old new context) :=
  (proposalCode 2 ((fst _ _).compose mCode) (constant (sequence []))
    ((snd _ _).compose (map (fst _ _))) (constant (sequence []))
    ((fst _ _).compose hCode) ((fst _ _).compose ctxCode) ((fst _ _).compose boxCode)).compose accept
private theorem pruneCode_spec (x : Checked (Input old new context)) (rows : List (Checked (Stage old new))) :
    pruneCode.meaning (.pair x (sequence rows)) =
      .right (proposal 2 (metadata x) [] (rows.map (fun s => s.parts.1)) [] (header x) (durable x) (outbox x)) := by
  simp only [pruneCode, PureFunction.compose_meaning, proposalCode_spec, fst_spec, snd_spec,
    Checked.parts_pair, mCode_spec, constant_spec, map_spec, sequenceValues_sequence,
    hCode_spec, ctxCode_spec, boxCode_spec, accept_spec]
  rfl

def cutover (p : Policy old new context) : PureFunction (Input old new context) (Result old new context) :=
  (proposalCode 4 (metadataWith p (BinaryNatural.encode 1) (mCode.compose cursorCode))
    (constant (sequence [])) (constant (sequence [])) targetsCode
    (fork (constant p.cutoverSchema) (if p.lastTable then constant p.targetVersion else hCode.compose (snd _ _)))
    ctxCode (if p.lastTable then boxCode.compose upgradeBox else boxCode)).compose accept
theorem cutover_spec (p : Policy old new context) (x : Checked (Input old new context)) :
    (cutover p).meaning x = .right (cutoverProposal p x) := by
  cases last : p.lastTable <;>
    simp only [cutover, last, Bool.false_eq_true, ↓reduceIte,
      PureFunction.compose_meaning, proposalCode_spec, metadataWith_spec, mCode_spec, cursorCode_spec,
      constant_spec, sequenceValues_sequence, targetsCode_spec, fork_spec, hCode_spec, snd_spec,
      ctxCode_spec, boxCode_spec, upgradeBox_spec, accept_spec, cutoverProposal,
      completedMetadata, last, Bool.false_eq_true, ↓reduceIte]

/-- Selection is evaluated once and shared by emptiness, validation and proposal. -/
private def batchOr (p : Policy old new context) (action : Nat)
    (fallback : PureFunction (Input old new context) (Result old new context)) :
    PureFunction (.product (Input old new context) (.list (Row old))) (Result old new context) :=
  choose (negate ((snd _ _).compose (empty _)))
    (choose ((snd _ _).compose (allRows (conversionValid p))) (batchCode p action) (reject 7))
    ((fst _ _).compose fallback)
private theorem batchOr_spec (p : Policy old new context) (action : Nat)
    (fallback : PureFunction (Input old new context) (Result old new context))
    (x : Checked (Input old new context)) (rows : List (Checked (Row old))) :
    (batchOr p action fallback).meaning (.pair x (sequence rows)) =
      if !rows.isEmpty then
        if rows.all (convertedOK p) then .right (batchProposal p x action rows) else .left (.nat 7)
      else fallback.meaning x := by
  simp only [batchOr, choose_spec, negate_spec, PureFunction.compose_meaning, snd_spec,
    fst_spec, Checked.parts_pair, empty_spec, DomainAuthority.truth_boolean,
    allRows_spec (conversionValid p) (convertedOK p) (conversionValid_spec p), batchCode_spec, reject_spec]

private def afterPrune (p : Policy old new context) : PureFunction (Input old new context) (Result old new context) :=
  (fork (PureFunction.identity _) (selectRefresh p)).compose
    (batchOr p 3 (choose (checkCutover p) (cutover p) (reject 8)))
private theorem afterPrune_spec (p : Policy old new context) (x : Checked (Input old new context)) :
    (afterPrune p).meaning x =
      if !(refresh x).isEmpty then
        if (refresh x).all (convertedOK p) then .right (batchProposal p x 3 (refresh x)) else .left (.nat 7)
      else if cutoverOK p x then .right (cutoverProposal p x) else .left (.nat 8) := by
  simp only [afterPrune, PureFunction.compose_meaning, fork_spec, identity_spec, selectRefresh_spec,
    batchOr_spec, choose_spec, checkCutover_spec, DomainAuthority.truth_boolean, cutover_spec, reject_spec]

private def reconcile (p : Policy old new context) : PureFunction (Input old new context) (Result old new context) :=
  (fork (PureFunction.identity _) selectObsolete).compose
    (choose (negate ((snd _ _).compose (empty _))) pruneCode ((fst _ _).compose (afterPrune p)))
private theorem reconcile_spec (p : Policy old new context) (x : Checked (Input old new context)) :
    (reconcile p).meaning x =
      if !(obsolete x).isEmpty then
        .right (proposal 2 (metadata x) [] ((obsolete x).map (fun s => s.parts.1)) [] (header x) (durable x) (outbox x))
      else if !(refresh x).isEmpty then
        if (refresh x).all (convertedOK p) then .right (batchProposal p x 3 (refresh x)) else .left (.nat 7)
      else if cutoverOK p x then .right (cutoverProposal p x) else .left (.nat 8) := by
  simp only [reconcile, PureFunction.compose_meaning, fork_spec, identity_spec, selectObsolete_spec,
    choose_spec, negate_spec, snd_spec, Checked.parts_pair, empty_spec, DomainAuthority.truth_boolean,
    pruneCode_spec, fst_spec, afterPrune_spec]

def activeStep (p : Policy old new context) : PureFunction (Input old new context) (Result old new context) :=
  (fork (PureFunction.identity _) selectBackfill).compose (batchOr p 1 (reconcile p))
theorem activeStep_spec (p : Policy old new context) (x : Checked (Input old new context)) :
    (activeStep p).meaning x = active p x := by
  simp only [activeStep, PureFunction.compose_meaning, fork_spec, identity_spec,
    selectBackfill_spec, batchOr_spec, reconcile_spec]
  rfl

private def schemaVersion (schema : Checked Identity) (version : Checked Number) :
    PureFunction (Input old new context) .boolean :=
  conjunction (equals (sequenceEquality natEquality) (hCode.compose (fst _ _)) (constant schema))
    (equals BinaryNatural.equality (hCode.compose (snd _ _)) (constant version))
private theorem schemaVersion_spec (schema : Checked Identity) (version : Checked Number)
    (x : Checked (Input old new context)) :
    (schemaVersion schema version).meaning x =
      boolean (decide ((header x).parts.1 = schema ∧ (header x).parts.2 = version)) := by
  simp only [schemaVersion, conjunction_spec, equals_spec, PureFunction.compose_meaning,
    hCode_spec, fst_spec, snd_spec, constant_spec, DomainAuthority.truth_boolean]
  change boolean (decide ((header x).parts.1 = schema) && decide ((header x).parts.2 = version)) =
    boolean (decide ((header x).parts.1 = schema ∧ (header x).parts.2 = version))
  by_cases hs : (header x).parts.1 = schema <;>
    by_cases hv : (header x).parts.2 = version <;> simp [hs, hv] <;> rfl

private def historyGuard : PureFunction (Input old new context) .boolean :=
  equals (sequenceEquality natEquality) (histCode.compose (fst _ _)) (histCode.compose (snd _ _))
private theorem historyGuard_spec (x : Checked (Input old new context)) :
    historyGuard.meaning x = boolean (decide ((histories x).parts.1 = (histories x).parts.2)) := by
  simp only [historyGuard, equals_spec, PureFunction.compose_meaning, histCode_spec, fst_spec, snd_spec]
  rfl

def constructor (p : Policy old new context) : PureFunction (Input old new context) (Result old new context) :=
  choose historyGuard
    (choose (ctxCode.compose p.catalogCheck)
      (choose (numberIs (mCode.compose (fst _ _)) 0)
        (choose (schemaVersion p.initialSchema p.previousVersion)
          (choose (ctxCode.compose p.keysCheck) (initializeStep p) (reject 2)) (reject 4))
        (choose (numberIs (mCode.compose (fst _ _)) 1)
          (choose (equals (sequenceEquality natEquality) (mCode.compose signatureCode) (constant p.signature))
            (choose (numberIs (mCode.compose phaseCode) 0)
              (choose (schemaVersion p.activeSchema p.previousVersion) (activeStep p) (reject 4))
              (choose (numberIs (mCode.compose phaseCode) 1)
                (choose (schemaVersion p.finishedSchema (if p.lastTable then p.targetVersion else p.previousVersion))
                  (choose (stagedCode.compose (empty _)) (idleProposal 5 mCode) (reject 9)) (reject 4))
                (reject 6)))
            (reject 5))
          (reject 3)))
      (reject 2))
    (reject 1)

theorem constructor_spec (p : Policy old new context) (x : Checked (Input old new context)) :
    (constructor p).meaning x = prepare p x := by
  simp only [constructor, choose_spec, historyGuard_spec, PureFunction.compose_meaning,
    ctxCode_spec, p.catalog_correct, p.keys_correct, numberIs_spec, mCode_spec, fst_spec,
    schemaVersion_spec, initialize_spec, reject_spec, equals_spec, signatureCode_spec,
    constant_spec, phaseCode_spec, activeStep_spec, stagedCode_spec, empty_spec,
    idleProposal_spec, DomainAuthority.truth_boolean]
  change (if decide ((histories x).parts.1 = (histories x).parts.2) then
    if p.catalogOK (durable x) then
      if decide (presence (metadata x) = 0) then
        if decide ((header x).parts.1 = p.initialSchema ∧ (header x).parts.2 = p.previousVersion) then
          if p.keysOK (durable x) then
            .right (proposal 0 (initialMetadata p) [] [] []
              (.pair p.activeSchema (header x).parts.2) (durable x) (outbox x))
          else .left (.nat 2)
        else .left (.nat 4)
      else if decide (presence (metadata x) = 1) then
        if decide (signature (metadata x) = p.signature) then
          if decide (phase (metadata x) = 0) then
            if decide ((header x).parts.1 = p.activeSchema ∧ (header x).parts.2 = p.previousVersion) then
              active p x else .left (.nat 4)
          else if decide (phase (metadata x) = 1) then
            if decide ((header x).parts.1 = p.finishedSchema ∧
                (header x).parts.2 = (if p.lastTable then p.targetVersion else p.previousVersion)) then
              if (staged x).isEmpty then
                .right (proposal 5 (metadata x) [] [] [] (header x) (durable x) (outbox x))
              else .left (.nat 9)
            else .left (.nat 4)
          else .left (.nat 6)
        else .left (.nat 5)
      else .left (.nat 3)
    else .left (.nat 2)
    else .left (.nat 1)) = prepare p x
  simp only [decide_eq_true_eq]
  rfl

def definition (p : Policy old new context) : Module.Definition (PureFunction (Input old new context) (Result old new context)) :=
  ⟨⟨"evolution.prepare", 1⟩, constructor p⟩
def specification (p : Policy old new context) : Module.Specification (PureFunction (Input old new context) (Result old new context)) :=
  ⟨⟨"evolution.checked-atomic-proposal", 1⟩, fun f => ∀ x, f.meaning x = prepare p x⟩
theorem certificate (p : Policy old new context) :
    Module.Certificate True (specification p) (definition p) := ⟨fun _ => constructor_spec p⟩
def client (p : Policy old new context) : PureFunction (Input old new context) (Result old new context) :=
  (Module.importDefinition (definition p) (specification p) (certificate p) True.intro).val
theorem client_spec (p : Policy old new context) (x : Checked (Input old new context)) :
    (client p).meaning x = prepare p x :=
  Module.import_sound (definition p) (specification p) (certificate p) True.intro x
theorem client_executes (p : Policy old new context) (x : Checked (Input old new context)) (world : World [] .unit) :
    evaluate ((client p).steps x + extraSteps) ((client p).cells x + extraCells)
      (client p).code (Environment.empty.cons x) world =
      .success (prepare p x) world extraSteps extraCells := by
  rw [← client_spec p x]
  exact ((client p).correct x world).execute

theorem client_stale_history (p : Policy old new context) (x : Checked (Input old new context))
    (stale : (histories x).parts.1 ≠ (histories x).parts.2) :
    (client p).meaning x = .left (.nat 1) := by rw [client_spec]; simp [prepare, stale]

theorem client_invalid_phase (p : Policy old new context) (x : Checked (Input old new context))
    (history : (histories x).parts.1 = (histories x).parts.2)
    (catalog : p.catalogOK (durable x) = true) (present : presence (metadata x) = 1)
    (sig : signature (metadata x) = p.signature)
    (notZero : phase (metadata x) ≠ 0) (notOne : phase (metadata x) ≠ 1) :
    (client p).meaning x = .left (.nat 6) := by
  rw [client_spec]; simp [prepare, history, catalog, present, sig, notZero, notOne]

theorem empty_tail_not_completion (p : Policy old new context) (x : Checked (Input old new context))
    (tailEmpty : (backfill x).isEmpty = true) (obsoletePresent : (obsolete x).isEmpty = false) :
    (activeStep p).meaning x =
      .right (proposal 2 (metadata x) [] ((obsolete x).map (fun s => s.parts.1)) []
        (header x) (durable x) (outbox x)) := by
  rw [activeStep_spec]; simp [active, tailEmpty, obsoletePresent]

theorem changed_below_cursor_reconciled (p : Policy old new context) (x : Checked (Input old new context))
    (tailEmpty : (backfill x).isEmpty = true) (noObsolete : (obsolete x).isEmpty = true)
    (changedPresent : (refresh x).isEmpty = false) (valid : (refresh x).all (convertedOK p) = true) :
    (activeStep p).meaning x = .right (batchProposal p x 3 (refresh x)) := by
  rw [activeStep_spec]; simp [active, tailEmpty, noObsolete, changedPresent, valid]

theorem invalid_cutover_rejected (p : Policy old new context) (x : Checked (Input old new context))
    (tailEmpty : (backfill x).isEmpty = true) (noObsolete : (obsolete x).isEmpty = true)
    (noChanges : (refresh x).isEmpty = true) (invalid : cutoverOK p x = false) :
    (activeStep p).meaning x = .left (.nat 8) := by
  rw [activeStep_spec]; simp [active, tailEmpty, noObsolete, noChanges, invalid]

def resolve : PureFunction .nat .nat := DomainRetention.resolve
theorem resolve_unknown : resolve.meaning (.nat 0) = .nat 0 := DomainRetention.unknown_not_applied
theorem resolve_failed : resolve.meaning (.nat 2) = .nat 2 := DomainRetention.failed_not_applied

/-- Absent source declarations are rejected before any migration proposal. -/
def declaredConstructor (p : Option (Policy old new context)) :
    PureFunction (Input old new context) (Result old new context) :=
  match p with | none => reject 10 | some policy => constructor policy
theorem declaredConstructor_spec (p : Option (Policy old new context)) (x : Checked (Input old new context)) :
    (declaredConstructor p).meaning x =
      match p with | none => .left (.nat 10) | some policy => prepare policy x := by
  cases p <;> simp only [declaredConstructor, reject_spec, constructor_spec]

/-- Source-time catalog initialization installs every metadata row together.
    false is migrate-start phase 0; true is fresh current-schema install phase 1.
    Neither operation clears or rewrites existing operation/result records. -/
def installCatalog (signatures : List (Checked Identity)) (completed : Bool) :
    PureFunction .unit (.list Metadata) := constant (sequence (catalogMetadata signatures completed))
theorem installCatalog_spec (signatures : List (Checked Identity)) (completed : Bool) (x : Checked Ty.unit) :
    (installCatalog signatures completed).meaning x = sequence (catalogMetadata signatures completed) := rfl

private def completedRow : PureFunction Metadata .boolean :=
  conjunction (numberIs (fst _ _) 1) (numberIs phaseCode 1)
private theorem completedRow_spec (m : Checked Metadata) :
    completedRow.meaning m = boolean (decide (presence m = 1) && decide (phase m = 1)) := by
  simp only [completedRow, conjunction_spec, numberIs_spec, fst_spec, phaseCode_spec, DomainAuthority.truth_boolean]
  rfl

def checkCompleted (schema : Checked Identity) (version : Checked Number)
    (signatures : List (Checked Identity)) : PureFunction (CompletedInput stage) .boolean :=
  conjunction (equals (sequenceEquality natEquality) ((fst _ _).compose (fst _ _)) (constant schema))
    (conjunction (equals BinaryNatural.equality ((fst _ _).compose (snd _ _)) (constant version))
      (conjunction
        (equals (sequenceEquality (sequenceEquality natEquality))
          (((snd _ _).compose (fst _ _)).compose (map signatureCode)) (constant (sequence signatures)))
        (conjunction (((snd _ _).compose (fst _ _)).compose (allRows completedRow))
          (((snd _ _).compose (snd _ _)).compose (empty _)))))

theorem checkCompleted_spec (schema : Checked Identity) (version : Checked Number)
    (signatures : List (Checked Identity)) (x : Checked (CompletedInput stage)) :
    (checkCompleted schema version signatures).meaning x = boolean (completed schema version signatures x) := by
  have sigs := map_spec signatureCode (sequenceValues x.parts.2.parts.1)
  rw [sequence_sequenceValues] at sigs
  rw [show signatureCode.meaning = signature from funext signatureCode_spec] at sigs
  have phases := allRows_spec completedRow
    (fun m => decide (presence m = 1) && decide (phase m = 1)) completedRow_spec (sequenceValues x.parts.2.parts.1)
  rw [sequence_sequenceValues] at phases
  have noStage := empty_spec (sequenceValues x.parts.2.parts.2)
  rw [sequence_sequenceValues] at noStage
  simp only [checkCompleted, conjunction_spec, equals_spec, PureFunction.compose_meaning,
    fst_spec, snd_spec, constant_spec, sigs, signatureCode_spec, phases, noStage,
    DomainAuthority.truth_boolean, completed]
  change boolean (decide (x.parts.1.parts.1 = schema) &&
    (decide (x.parts.1.parts.2 = version) &&
      (decide (sequence ((sequenceValues x.parts.2.parts.1).map signature) = sequence signatures) &&
        ((sequenceValues x.parts.2.parts.1).all (fun m => decide (presence m = 1) && decide (phase m = 1)) &&
          (sequenceValues x.parts.2.parts.2).isEmpty)))) =
    boolean (completed schema version signatures x)
  have eq : sequence ((sequenceValues x.parts.2.parts.1).map signature) = sequence signatures ↔
      (sequenceValues x.parts.2.parts.1).map signature = signatures := by
    constructor
    · intro h; simpa only [sequenceValues_sequence] using congrArg sequenceValues h
    · exact congrArg sequence
  simp only [eq, completed]

def completedDefinition (schema : Checked Identity) (version : Checked Number)
    (signatures : List (Checked Identity)) : Module.Definition (PureFunction (CompletedInput stage) .boolean) :=
  ⟨⟨"evolution.check-completed", 1⟩, checkCompleted schema version signatures⟩
def completedSpecification (schema : Checked Identity) (version : Checked Number)
    (signatures : List (Checked Identity)) : Module.Specification (PureFunction (CompletedInput stage) .boolean) :=
  ⟨⟨"evolution.exact-completed-catalog", 1⟩, fun f => ∀ x, f.meaning x = boolean (completed schema version signatures x)⟩
theorem completedCertificate (schema : Checked Identity) (version : Checked Number) (signatures : List (Checked Identity)) :
    Module.Certificate True (completedSpecification (stage := stage) schema version signatures)
      (completedDefinition schema version signatures) := ⟨fun _ => checkCompleted_spec schema version signatures⟩
def completedClient (schema : Checked Identity) (version : Checked Number)
    (signatures : List (Checked Identity)) : PureFunction (CompletedInput stage) .boolean :=
  (Module.importDefinition (completedDefinition schema version signatures) (completedSpecification schema version signatures)
    (completedCertificate schema version signatures) True.intro).val
theorem completedClient_spec (schema : Checked Identity) (version : Checked Number)
    (signatures : List (Checked Identity)) (x : Checked (CompletedInput stage)) :
    (completedClient schema version signatures).meaning x = boolean (completed schema version signatures x) :=
  Module.import_sound (completedDefinition schema version signatures) (completedSpecification schema version signatures)
    (completedCertificate schema version signatures) True.intro x

private def outboxHeader : PureFunction OutboxInput Header := fst _ _
private def outboxHistory : PureFunction OutboxInput History := (snd _ _).compose (fst _ _)
private def outboxData : PureFunction OutboxInput Outbox := (snd _ _).compose (snd _ _)
private def outboxReject (reason : Nat) : PureFunction OutboxInput OutboxResult := constant (.left (.nat reason))
private def outboxAccept : PureFunction OutboxInput OutboxResult := (right (ref .zero)).toFunction

def migrateOutbox (p : OutboxPolicy) : PureFunction OutboxInput OutboxResult :=
  if p.declared && p.noTableEvolution then
    choose (equals (sequenceEquality natEquality) (outboxHistory.compose (fst _ _)) (outboxHistory.compose (snd _ _)))
      (choose (equals BinaryNatural.equality (outboxHeader.compose (snd _ _)) (constant p.version))
        (choose
          (conjunction (equals (sequenceEquality natEquality) (outboxHeader.compose (fst _ _)) (constant p.currentSchema))
            (numberIs (outboxData.compose (fst _ _)) 2))
          outboxAccept
          (choose
            (conjunction (equals (sequenceEquality natEquality) (outboxHeader.compose (fst _ _)) (constant p.legacySchema))
              (numberIs (outboxData.compose (fst _ _)) 1))
            (choose ((outboxData.compose (snd _ _)).compose (empty _))
              ((fork (constant (.pair p.currentSchema p.version))
                (fork outboxHistory (outboxData.compose upgradeBox))).compose outboxAccept)
              (outboxReject 8))
            (outboxReject 4)))
        (outboxReject 4))
      (outboxReject 1)
  else outboxReject 10

theorem migrateOutbox_spec (p : OutboxPolicy) (x : Checked OutboxInput) :
    (migrateOutbox p).meaning x = prepareOutbox p x := by
  have noEvents := empty_spec (sequenceValues x.parts.2.parts.2.parts.2)
  rw [sequence_sequenceValues] at noEvents
  by_cases permitted : (p.declared && p.noTableEvolution) = true
  · simp only [migrateOutbox, permitted, ↓reduceIte, choose_spec, equals_spec,
      PureFunction.compose_meaning, outboxHistory, outboxHeader, outboxData, fst_spec, snd_spec,
      constant_spec, conjunction_spec, numberIs_spec, DomainAuthority.truth_boolean, noEvents,
      fork_spec, upgradeBox_spec, outboxReject, outboxAccept, toFunction_meaning,
      right_value, ref_value, Environment.cons]
    change (if decide (x.parts.2.parts.1.parts.1 = x.parts.2.parts.1.parts.2) then
      if decide (x.parts.1.parts.2 = p.version) then
        if (decide (x.parts.1.parts.1 = p.currentSchema) &&
            decide (BinaryNatural.value x.parts.2.parts.2.parts.1 = 2)) then .right x
        else if (decide (x.parts.1.parts.1 = p.legacySchema) &&
            decide (BinaryNatural.value x.parts.2.parts.2.parts.1 = 1)) then
          if (sequenceValues x.parts.2.parts.2.parts.2).isEmpty then
            .right (.pair (.pair p.currentSchema p.version)
              (.pair x.parts.2.parts.1 (upgradedOutbox x.parts.2.parts.2)))
          else .left (.nat 8)
        else .left (.nat 4)
      else .left (.nat 4)
      else .left (.nat 1)) = prepareOutbox p x
    simp only [Bool.and_eq_true, decide_eq_true_eq, prepareOutbox, permitted, ↓reduceIte]
  · simp [migrateOutbox, prepareOutbox, permitted, outboxReject, constant_spec]

def outboxDefinition (p : OutboxPolicy) : Module.Definition (PureFunction OutboxInput OutboxResult) :=
  ⟨⟨"evolution.outbox-only", 1⟩, migrateOutbox p⟩
def outboxSpecification (p : OutboxPolicy) : Module.Specification (PureFunction OutboxInput OutboxResult) :=
  ⟨⟨"evolution.no-fabricated-producer", 1⟩, fun f => ∀ x, f.meaning x = prepareOutbox p x⟩
theorem outboxCertificate (p : OutboxPolicy) :
    Module.Certificate True (outboxSpecification p) (outboxDefinition p) := ⟨fun _ => migrateOutbox_spec p⟩
def outboxClient (p : OutboxPolicy) : PureFunction OutboxInput OutboxResult :=
  (Module.importDefinition (outboxDefinition p) (outboxSpecification p) (outboxCertificate p) True.intro).val
theorem outboxClient_spec (p : OutboxPolicy) (x : Checked OutboxInput) :
    (outboxClient p).meaning x = prepareOutbox p x :=
  Module.import_sound (outboxDefinition p) (outboxSpecification p) (outboxCertificate p) True.intro x
theorem outboxClient_executes (p : OutboxPolicy) (x : Checked OutboxInput) (world : World [] .unit) :
    evaluate ((outboxClient p).steps x + extraSteps) ((outboxClient p).cells x + extraCells)
      (outboxClient p).code (Environment.empty.cons x) world =
      .success (prepareOutbox p x) world extraSteps extraCells := by
  rw [← outboxClient_spec p x]
  exact ((outboxClient p).correct x world).execute

/-- Signed scalar admission is all-or-nothing: negative row IDs and phase values
    cannot enter as zero. Runtime i64 encoding limits remain an adapter check,
    not an artificial limit on the pure binary arithmetic. -/
def checkedId : PureFunction RetentionData.Signed (.option Number) := DomainRetention.checkedNatural
theorem checkedId_negative (n : Checked Number) :
    checkedId.meaning (.left n) = .left .unit := DomainRetention.checkedNatural_negative n
theorem checkedId_nonnegative (n : Checked Number) :
    checkedId.meaning (.right n) = .right n := DomainRetention.checkedNatural_nonnegative n

/-- Outer None is a corrupt signed cursor; Some None is exactly -1. -/
def checkedCursor : PureFunction RetentionData.Signed (.option Cursor) :=
  (cases (ref .zero)
    (call (choose (numberIs (PureFunction.identity _) 0)
      (constant (.right (.left Checked.unit))) (constant (.left Checked.unit))) (ref .zero))
    (right (right (ref .zero)))).toFunction
theorem checkedCursor_initial :
    checkedCursor.meaning (.left BinaryNatural.zero) = .right (.left Checked.unit) := rfl
theorem checkedCursor_nonnegative (n : Checked Number) :
    checkedCursor.meaning (.right n) = .right (.right n) := rfl
theorem checkedCursor_invalid_negative (n : Checked Number) (notMinusOne : BinaryNatural.value n ≠ 0) :
    checkedCursor.meaning (.left n) = .left Checked.unit := by
  change (choose (numberIs (PureFunction.identity _) 0)
    (constant (.right (.left Checked.unit))) (constant (.left Checked.unit))).meaning n = _
  simp only [choose_spec, numberIs_spec, identity_spec, DomainAuthority.truth_boolean,
    decide_eq_true_eq, notMinusOne, ↓reduceIte, constant_spec]
  rfl

/-- Source-time explicit case map; no ordinal-preserving cast is generated.
    The source elaborator supplies every old case and proves its target name.
    Missing cases are an explicit failure, not a default new enum value. -/
def enumModel (mapping : List (Nat × Nat)) (ordinal : Nat) : Checked (.option Number) :=
  match mapping with
  | [] => .left .unit
  | (before, after) :: rest =>
    if ordinal = before then .right (BinaryNatural.encode after) else enumModel rest ordinal

def enumMapper : List (Nat × Nat) → PureFunction Number (.option Number)
  | [] => constant (.left .unit)
  | (before, after) :: rest =>
    choose (numberIs (PureFunction.identity _) before)
      (constant (.right (BinaryNatural.encode after))) (enumMapper rest)

theorem enumMapper_spec (mapping : List (Nat × Nat)) (ordinal : Checked Number) :
    (enumMapper mapping).meaning ordinal = enumModel mapping (BinaryNatural.value ordinal) := by
  induction mapping with
  | nil => rfl
  | cons pair rest ih =>
    rcases pair with ⟨before, after⟩
    simp only [enumMapper, choose_spec, numberIs_spec, identity_spec,
      DomainAuthority.truth_boolean, constant_spec, ih, enumModel]
    change (if decide (BinaryNatural.value ordinal = before) then
      .right (BinaryNatural.encode after) else enumModel rest (BinaryNatural.value ordinal)) =
      (if BinaryNatural.value ordinal = before then
        .right (BinaryNatural.encode after) else enumModel rest (BinaryNatural.value ordinal))
    simp only [decide_eq_true_eq]

def enumDefinition (mapping : List (Nat × Nat)) : Module.Definition (PureFunction Number (.option Number)) :=
  ⟨⟨"evolution.named-enum-map", 1⟩, enumMapper mapping⟩
def enumSpecification (mapping : List (Nat × Nat)) : Module.Specification (PureFunction Number (.option Number)) :=
  ⟨⟨"evolution.explicit-case-refinement", 1⟩, fun f => ∀ n, f.meaning n = enumModel mapping (BinaryNatural.value n)⟩
theorem enumCertificate (mapping : List (Nat × Nat)) :
    Module.Certificate True (enumSpecification mapping) (enumDefinition mapping) := ⟨fun _ => enumMapper_spec mapping⟩
def enumClient (mapping : List (Nat × Nat)) : PureFunction Number (.option Number) :=
  (Module.importDefinition (enumDefinition mapping) (enumSpecification mapping) (enumCertificate mapping) True.intro).val
theorem enumClient_spec (mapping : List (Nat × Nat)) (n : Checked Number) :
    (enumClient mapping).meaning n = enumModel mapping (BinaryNatural.value n) :=
  Module.import_sound (enumDefinition mapping) (enumSpecification mapping) (enumCertificate mapping) True.intro n

/-- examples/evolution.ral: LegacyStatus { Active, Archived } becomes
    Status { Archived, Active }, explicitly by case name. -/
inductive RecordsCase where
  | active
  | archived
  deriving DecidableEq
def oldRecordsOrdinal : RecordsCase → Nat | .active => 0 | .archived => 1
def newRecordsOrdinal : RecordsCase → Nat | .active => 1 | .archived => 0
def recordsStatus : PureFunction Number (.option Number) := enumClient [(0, 1), (1, 0)]
theorem records_named_case_preserved (name : RecordsCase) :
    recordsStatus.meaning (BinaryNatural.encode (oldRecordsOrdinal name)) =
      .right (BinaryNatural.encode (newRecordsOrdinal name)) := by
  cases name <;> rw [recordsStatus, enumClient_spec, BinaryNatural.value_encode] <;>
    simp [enumModel, oldRecordsOrdinal, newRecordsOrdinal] <;> rfl
theorem records_unknown_case_rejected (n : Checked Number) (unknown : 1 < BinaryNatural.value n) :
    recordsStatus.meaning n = .left .unit := by
  rw [recordsStatus, enumClient_spec]
  have notZero : BinaryNatural.value n ≠ 0 := by omega
  have notOne : BinaryNatural.value n ≠ 1 := by omega
  simp only [enumModel, notZero, notOne, ↓reduceIte]
  rfl

end Ral.DomainEvolution
