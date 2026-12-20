import Ral.DomainRelationalData

set_option backward.isDefEq.respectTransparency.types false

namespace Ral.DomainRelational

open PureTerm Library SnapshotData DomainRelationalData

private theorem identity_spec (x : Checked a) : (PureFunction.identity a).meaning x = x := rfl

/-- Filter, including exact field equality and owner/tenant selection, executes
    the supplied certified FIELD predicate for every candidate. -/
def filter (predicate : PureFunction row .boolean) : PureFunction (.list row) (.list row) :=
  (fork (constant Checked.unit) (PureFunction.identity _)).compose
    (RetentionData.filterWith ((snd .unit row).compose predicate))

theorem filter_spec (predicate : PureFunction row .boolean) (rows : List (Checked row)) :
    (filter predicate).meaning (sequence rows) =
      sequence (rows.filter fun row => DomainAuthority.truth (predicate.meaning row)) := by
  simp only [filter, PureFunction.compose_meaning, fork_spec, constant_spec, identity_spec]
  have law := RetentionData.filterWith_spec ((snd .unit row).compose predicate)
    (fun _ row => DomainAuthority.truth (predicate.meaning row))
    (by
      intro ctx value
      simp only [PureFunction.compose_meaning, snd_spec, Checked.parts_pair]
      exact (DomainAuthority.boolean_truth (predicate.meaning value)).symm)
    (.pair Checked.unit (sequence rows))
  simpa only [Checked.parts_pair, sequenceValues_sequence] using law

/-- Projection is a checked P0 field operation; count is never a caller input. -/
def flattenBody (item : Ty) (context : List Ty) :
    PureTerm (.sum .unit (.product (.list item) (.list item)) :: context) (.list item) :=
  cases (ref .zero) (literal (sequence [])) (call (append item) (ref .zero))
def flatten (item : Ty) : PureFunction (.list (.list item)) (.list item) :=
  (sequenceFold (ref .zero) (flattenBody item [_])).toFunction

theorem flatten_loop (env : Environment context) (rows : List (Checked (.list item))) :
    (sequenceFoldRun (flattenBody item context) env rows).value =
      sequence (rows.flatMap sequenceValues) := by
  induction rows with
  | nil => rfl
  | cons x xs ih =>
    change (append item).meaning (.pair x (sequenceFoldRun (flattenBody item context) env xs).value) = _
    rw [ih, ← sequence_sequenceValues x, append_spec]
    simp only [List.flatMap_cons, sequenceValues_sequence]

theorem flatten_spec (rows : List (Checked (.list item))) :
    (flatten item).meaning (sequence rows) = sequence (rows.flatMap sequenceValues) := by
  change (sequenceFoldRun (flattenBody item [_]) (Environment.empty.cons (sequence rows))
    (sequenceValues (sequence rows))).value = _
  rw [sequenceValues_sequence]
  exact flatten_loop _ _

def joinOneBody {left right : Ty} (predicate : PureFunction (.product left right) .boolean) :
    PureTerm [.sum .unit (.product right (.list (.product left right))),
      .product left (.list right)] (.list (.product left right)) :=
  cases (ref .zero) (literal (sequence []))
    (cases (call predicate (pair (first (ref (.successor (.successor .zero)))) (first (ref .zero))))
      (sequenceCons
        (pair (first (ref (.successor (.successor (.successor .zero)))))
          (first (ref (.successor .zero))))
        (second (ref (.successor .zero))))
      (second (ref (.successor .zero))))

def joinOne {left right : Ty} (predicate : PureFunction (.product left right) .boolean) :
    PureFunction (.product left (.list right)) (.list (.product left right)) :=
  (sequenceFold (second (ref .zero)) (joinOneBody predicate)).toFunction

def joinOneModel {left right : Ty} (predicate : PureFunction (.product left right) .boolean)
    (lhs : Checked left) (rhs : List (Checked right)) :=
  (rhs.filter fun row => DomainAuthority.truth (predicate.meaning (.pair lhs row))).map (Checked.pair lhs)

set_option backward.isDefEq.respectTransparency.types false in
theorem joinOne_loop {left right : Ty} (predicate : PureFunction (.product left right) .boolean)
    (env : Environment [.product left (.list right)]) (rhs : List (Checked right)) :
    (sequenceFoldRun (joinOneBody predicate) env rhs).value =
      sequence (joinOneModel predicate (env .zero).parts.1 rhs) := by
  induction rhs with
  | nil => rfl
  | cons x xs ih =>
    change ((joinOneBody predicate).run (env.cons (.right (.pair x
      (sequenceFoldRun (joinOneBody predicate) env xs).value)))).value = _
    rw [ih]
    simp only [joinOneBody, cases_value, call_value, pair_value, first_value, second_value,
      ref_value, Environment.cons, Checked.parts_pair, Checked.branch_right]
    rw [← DomainAuthority.boolean_truth (predicate.meaning (.pair (env .zero).parts.1 x))]
    cases h : DomainAuthority.truth (predicate.meaning (.pair (env .zero).parts.1 x)) <;>
      simp [h, boolean, joinOneModel, sequenceCons_value] <;> rfl

theorem joinOne_spec {left right : Ty} (predicate : PureFunction (.product left right) .boolean)
    (lhs : Checked left) (rhs : List (Checked right)) :
    (joinOne predicate).meaning (.pair lhs (sequence rhs)) = sequence (joinOneModel predicate lhs rhs) := by
  change (sequenceFoldRun (joinOneBody predicate) (Environment.empty.cons (.pair lhs (sequence rhs)))
    (sequenceValues (sequence rhs))).value = _
  rw [sequenceValues_sequence, joinOne_loop]
  rfl

def joinBody {left right : Ty} (predicate : PureFunction (.product left right) .boolean) :
    PureTerm [.sum .unit (.product left (.list (.product left right))),
      .product (.list left) (.list right)] (.list (.product left right)) :=
  cases (ref .zero) (literal (sequence []))
    (call (append _) (pair
      (call (joinOne predicate) (pair (first (ref .zero))
        (second (ref (.successor (.successor .zero))))))
      (second (ref .zero))))

/-- Nested-loop inner join. It preserves ALL matching pairs and duplicates,
    unlike the map merge join. Declared FK validation is descriptor admission;
    this predicate is the conjunction of its actual field equalities. -/
def join {left right : Ty} (predicate : PureFunction (.product left right) .boolean) :
    PureFunction (.product (.list left) (.list right)) (.list (.product left right)) :=
  (sequenceFold (first (ref .zero)) (joinBody predicate)).toFunction

def joinModel {left right : Ty} (predicate : PureFunction (.product left right) .boolean)
    (lhs : List (Checked left)) (rhs : List (Checked right)) :=
  lhs.flatMap fun row => joinOneModel predicate row rhs

theorem join_loop {left right : Ty} (predicate : PureFunction (.product left right) .boolean)
    (env : Environment [.product (.list left) (.list right)]) (lhs : List (Checked left))
    (rhs : List (Checked right)) (exactRight : (env .zero).parts.2 = sequence rhs) :
    (sequenceFoldRun (joinBody predicate) env lhs).value = sequence (joinModel predicate lhs rhs) := by
  induction lhs with
  | nil => rfl
  | cons x xs ih =>
    change (append _).meaning (.pair
      ((joinOne predicate).meaning (.pair x (env .zero).parts.2))
      (sequenceFoldRun (joinBody predicate) env xs).value) = _
    rw [exactRight, ih, joinOne_spec, append_spec]
    rfl

theorem join_spec {left right : Ty} (predicate : PureFunction (.product left right) .boolean)
    (lhs : List (Checked left)) (rhs : List (Checked right)) :
    (join predicate).meaning (.pair (sequence lhs) (sequence rhs)) = sequence (joinModel predicate lhs rhs) := by
  change (sequenceFoldRun (joinBody predicate)
    (Environment.empty.cons (.pair (sequence lhs) (sequence rhs)))
    (sequenceValues (sequence lhs))).value = _
  rw [sequenceValues_sequence]
  exact join_loop _ _ _ _ rfl

private def orderedPrefix (p : Plan row item) (count : Nat) : PureFunction (.list row) (.list row) :=
  (filter p.select).compose ((sort p.order).compose
    ((fork (number count) (PureFunction.identity _)).compose (Traversal.takeRowsClient row).val))

private theorem orderedPrefix_spec (p : Plan row item) (count : Nat) (rows : List (Checked row)) :
    (orderedPrefix p count).meaning (sequence rows) = sequence ((selected p rows).take count) := by
  simp only [orderedPrefix, PureFunction.compose_meaning, filter_spec, sort_spec,
    fork_spec, number, constant_spec, identity_spec, Traversal.takeRowsClient_spec,
    Checked.parts_pair, Checked.asNat_nat, sequenceValues_sequence]
  rfl

/-- The production specialization is exactly LIMIT 1001. Its proof instantiates
    a symbolic bound, rather than kernel-normalizing 1001 loop iterations. -/
def orderedWindow (p : Plan row item) : PureFunction (.list row) (.list row) := orderedPrefix p 1001

theorem orderedWindow_spec (p : Plan row item) (rows : List (Checked row)) :
    (orderedWindow p).meaning (sequence rows) = sequence (window p rows) :=
  orderedPrefix_spec p 1001 rows

private def includeSum (item : Ty) : PureFunction (.option item) (.option (.option item)) :=
  (cases (ref .zero) (left (literal .unit)) (right (right (ref .zero)))).toFunction

private theorem includeSum_spec (value : Option (Checked item)) :
    (includeSum item).meaning (Library.optional value) =
      Library.optional (value.map fun x => Library.optional (some x)) := by
  cases value <;> rfl

private theorem importedFold_spec (input : Checked (.list Binary.word)) :
    DomainCollection.foldClient.val.meaning input = Library.optional
      ((DomainCollectionData.foldWords (some DomainCollectionData.zeroWord)
        ((sequenceValues input).map Binary.decode)).map Binary.encode) :=
  DomainCollection.foldClient.property.2 input

def sumRows (p : Plan row item) : PureFunction (.list row) (.option (.option Binary.word)) :=
  match p.delta with
  | none => constant (.right (.left .unit))
  | some delta => (map delta).compose (DomainCollection.foldClient.val.compose (includeSum Binary.word))

theorem sumRows_spec (p : Plan row item) (rows : List (Checked row)) :
    (sumRows p).meaning (sequence rows) =
      Library.optional ((aggregate p rows).map fun sum => Library.optional (sum.map Binary.encode)) := by
  unfold sumRows aggregate
  cases h : p.delta with
  | none => rfl
  | some delta =>
    simp only [PureFunction.compose_meaning, map_spec, importedFold_spec,
      sequenceValues_sequence, List.map_map, Function.comp_def, includeSum_spec, Option.map_map]
    rfl

private def wordStepCode (width : Nat) :
    PureFunction (.product (.option (FixedWord.type width)) (FixedWord.type width))
      (.option (FixedWord.type width)) :=
  DomainCollection.optionStep (FixedWord.client width).val.checkedAdd

private theorem wordStepCode_spec (width : Nat) (acc : Option (Checked (FixedWord.type width)))
    (size : Checked (FixedWord.type width)) :
    (wordStepCode width).meaning (.pair (Library.optional acc) size) =
      Library.optional (acc.bind fun previous => FixedWord.checkedAddModel width previous size) := by
  cases acc with
  | none => exact DomainCollection.optionStep_none _ _
  | some acc =>
    simp only [wordStepCode, DomainCollection.optionStep_optional]
    exact FixedWord.client_checkedAdd_spec width acc size

abbrev byteStepCode : PureFunction (.product (.option Scalar) Scalar) (.option Scalar) := wordStepCode 64

theorem byteStepCode_spec (acc : Option (Checked (FixedWord.type 64)))
    (size : Checked (FixedWord.type 64)) :
    (wordStepCode 64).meaning (.pair (Library.optional acc) size) =
      Library.optional (acc.bind fun previous => FixedWord.checkedAddModel 64 previous size) :=
  wordStepCode_spec 64 acc size

def bytesRows (p : Plan row item) : PureFunction (.list row) (.option Scalar) :=
  (map (p.project.compose p.bytes)).compose
    ((fork (constant (b := .option Scalar) (.right (FixedWord.ofNat 64 0)))
      (PureFunction.identity _)).compose (DomainCollection.foldLeft byteStepCode))

theorem byte_fold (sizes : List (Checked Scalar)) (acc : Option (Checked Scalar)) :
    sizes.foldl (fun s x => byteStepCode.meaning (.pair s x)) (Library.optional acc) =
      Library.optional (sizes.foldl byteStep acc) := by
  induction sizes generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, byteStepCode, byteStepCode_spec, byteStep]
    exact ih _

theorem bytesRows_spec (p : Plan row item) (rows : List (Checked row)) :
    (bytesRows p).meaning (sequence rows) = Library.optional (byteTotal p rows) := by
  simp only [bytesRows, PureFunction.compose_meaning, map_spec, fork_spec, constant_spec,
    identity_spec, DomainCollection.foldLeft_spec]
  have composition : (p.project.compose p.bytes).meaning =
      fun value => p.bytes.meaning (p.project.meaning value) := by
    funext value
    exact PureFunction.compose_meaning p.project p.bytes value
  rw [composition]
  simpa only [DomainCollection.optional_some_value, byteTotal, PureFunction.compose_meaning] using
    byte_fold (rows.map fun value => p.bytes.meaning (p.project.meaning value))
      (some (FixedWord.ofNat 64 0))

/-- No outer snapshot aggregate/size is trusted: both come from these traversals. -/
def pack (p : Plan row item) :
    PureFunction (.product Binding (.product (.list row) (.option Binary.word))) (Content item) :=
  let rows := (snd Binding _).compose (fst (.list row) _)
  fork (fst _ _) (fork (rows.compose (map p.project))
    (fork (rows.compose ((map p.sources).compose (flatten .nat)))
      (fork (rows.compose (length row)) ((snd _ _).compose (snd _ _)))))

theorem pack_spec (p : Plan row item) (binding : Checked Binding)
    (rows : List (Checked row)) (sum : Option (List Bool)) :
    (pack p).meaning (.pair binding (.pair (sequence rows) (Library.optional (sum.map Binary.encode)))) =
      packed p binding rows sum := by
  simp only [pack, fork_spec, PureFunction.compose_meaning, fst_spec, snd_spec,
    Checked.parts_pair, map_spec, flatten_spec, length_spec, List.flatMap_map]
  rfl

def cardinalityCode (cardinality : Cardinality) (row : Ty) : PureFunction (.list row) .boolean :=
  match cardinality with
  | .many => constant (boolean true)
  | .optional => le (length row) (number 1)
  | .one => eqNat (length row) (number 1)

private def rowsAllowedWithin (p : Plan row item) (count : Nat) : PureFunction (.list row) .boolean :=
  conjunction (le (length row) (number count))
    (conjunction (cardinalityCode p.cardinality row)
      ((fork (constant Checked.unit) (PureFunction.identity _)).compose
        (RetentionData.allWith ((snd .unit row).compose p.valid))))

def rowsAllowed (p : Plan row item) : PureFunction (.list row) .boolean := rowsAllowedWithin p 1000

private def finishInputAt (row size : Ty) := Ty.product Binding (.product (.list row)
  (.product (.option (.option Binary.word)) (.option size)))

def finishInput (row : Ty) := finishInputAt row Scalar

/-- Generic option/boolean control flow. Concrete arithmetic stays behind its
    certified function boundary while both aggregate failures remain fatal. -/
def finishCode {size : Ty} (fits : PureFunction size .boolean)
    (packRows : PureFunction (.product Binding (.product (.list row) (.option Binary.word)))
      (Content item)) : PureFunction (finishInputAt row size) (.option (Content item)) :=
  (cases (first (second (second (ref .zero)))) (left (literal .unit))
    (cases (second (second (second (ref (.successor .zero))))) (left (literal .unit))
      (cases (call fits (ref .zero))
        (right (call packRows
          (pair (first (ref (.successor (.successor (.successor .zero)))))
            (pair (first (second (ref (.successor (.successor (.successor .zero))))))
              (ref (.successor (.successor .zero)))))))
        (left (literal .unit))))).toFunction

theorem finishCode_some {size : Ty} (fits : PureFunction size .boolean)
    (packRows : PureFunction (.product Binding (.product (.list row) (.option Binary.word)))
      (Content item)) (binding : Checked Binding) (rows : Checked (.list row))
    (sum : Checked (.option Binary.word)) (bytes : Checked size) :
    (finishCode fits packRows).meaning (.pair binding (.pair rows (.pair (.right sum) (.right bytes)))) =
      match (fits.meaning bytes).branch with
      | .inl _ => .right (packRows.meaning (.pair binding (.pair rows sum)))
      | .inr _ => .left .unit := by
  simp only [finishInputAt, Ty.option, Ty.boolean, finishCode, toFunction_meaning, cases_value, call_value, pair_value,
    first_value, second_value, ref_value, Environment.cons, Checked.parts_pair,
    Checked.branch_right, right_value, left_value, literal_value]
  cases (fits.meaning bytes).branch <;> rfl

theorem finishCode_optional {size : Ty} (fits : PureFunction size .boolean)
    (packRows : PureFunction (.product Binding (.product (.list row) (.option Binary.word)))
      (Content item)) (binding : Checked Binding) (rows : Checked (.list row))
    (sum : Option (Checked (.option Binary.word))) (bytes : Option (Checked size)) :
    (finishCode fits packRows).meaning
      (.pair binding (.pair rows (.pair (Library.optional sum) (Library.optional bytes)))) =
      Library.optional (sum.bind fun total => bytes.bind fun measured =>
        if DomainAuthority.truth (fits.meaning measured) then
          some (packRows.meaning (.pair binding (.pair rows total))) else none) := by
  cases sum with
  | none => rfl
  | some total =>
    cases bytes with
    | none => rfl
    | some measured =>
      erw [finishCode_some fits packRows binding rows total measured]
      simp only [Option.bind_some]
      unfold DomainAuthority.truth
      cases (fits.meaning measured).branch <;> rfl

private def withinWord (width : Nat) (bound : Checked (FixedWord.type width)) :
    PureFunction (FixedWord.type width) .boolean :=
  (fork (PureFunction.identity _) (constant bound)).compose (FixedWord.client width).val.lessEqual

private theorem withinWord_spec (width : Nat) (bound value : Checked (FixedWord.type width)) :
    (withinWord width bound).meaning value =
      boolean (decide (FixedWord.value width value ≤ FixedWord.value width bound)) := by
  unfold withinWord
  rw [PureFunction.compose_meaning, fork_spec, identity_spec, constant_spec]
  exact FixedWord.client_lessEqual_spec width value bound

def finish (p : Plan row item) : PureFunction (finishInput row) (.option (Content item)) :=
  finishCode (withinWord 64 (FixedWord.ofNat 64 (8 * 1024 * 1024))) (pack p)

private def admitUsing
    (allowed : PureFunction (.list row) .boolean)
    (sums : PureFunction (.list row) (.option (.option Binary.word)))
    (sizes : PureFunction (.list row) (.option Scalar))
    (finishRows : PureFunction (finishInput row) (.option (Content item))) :
    PureFunction (.product Binding (.list row)) (.option (Content item)) :=
  choose ((snd _ _).compose allowed)
    ((fork (fst _ _) (fork (snd _ _)
      ((snd _ _).compose (fork sums sizes)))).compose finishRows)
    (constant (.left .unit))

private theorem admitUsing_spec
    (allowed : PureFunction (.list row) .boolean)
    (sums : PureFunction (.list row) (.option (.option Binary.word)))
    (sizes : PureFunction (.list row) (.option Scalar))
    (finishRows : PureFunction (finishInput row) (.option (Content item)))
    (binding : Checked Binding) (rows : Checked (.list row)) :
    (admitUsing allowed sums sizes finishRows).meaning (.pair binding rows) =
      if DomainAuthority.truth (allowed.meaning rows) then
        finishRows.meaning (.pair binding (.pair rows (.pair (sums.meaning rows) (sizes.meaning rows))))
      else .left .unit := by
  simp only [admitUsing, choose_spec, PureFunction.compose_meaning, snd_spec,
    Checked.parts_pair, fork_spec, fst_spec, constant_spec]

def admitRows (p : Plan row item) :
    PureFunction (.product Binding (.list row)) (.option (Content item)) :=
  admitUsing (rowsAllowed p) (sumRows p) (bytesRows p) (finish p)

/-- Preserve the complete binding while transforming only its row input. -/
private def passBinding (transform : PureFunction input output)
    (consume : PureFunction (.product Binding output) result) :
    PureFunction (.product Binding input) result :=
  (fork (fst _ _) ((snd _ _).compose transform)).compose consume

private theorem passBinding_spec (transform : PureFunction input output)
    (consume : PureFunction (.product Binding output) result)
    (binding : Checked Binding) (value : Checked input) :
    (passBinding transform consume).meaning (.pair binding value) =
      consume.meaning (.pair binding (transform.meaning value)) := by
  simp only [passBinding, PureFunction.compose_meaning, fork_spec, fst_spec, snd_spec, Checked.parts_pair]

def materialize (p : Plan row item) :
    PureFunction (.product Binding (.list row)) (.option (Content item)) :=
  passBinding (orderedWindow p) (admitRows p)

/-- Clients can run joins and materialization together without a materialization
    premise; their FK predicate must be built from the declared field lenses. -/
def joinedMaterialize {left right : Ty} (predicate : PureFunction (.product left right) .boolean)
    (p : Plan (.product left right) item) :
    PureFunction (.product Binding (.product (.list left) (.list right))) (.option (Content item)) :=
  passBinding (join predicate) (materialize p)

theorem cardinalityCode_spec (cardinality : Cardinality) (rows : List (Checked row)) :
    (cardinalityCode cardinality row).meaning (sequence rows) =
      boolean (cardinalityAllowed cardinality rows.length) := by
  cases cardinality with
  | many => rfl
  | optional =>
    simp [cardinalityCode, cardinalityAllowed, le_spec, length_spec, number, Checked.asNat_nat]
  | one =>
    simp only [cardinalityCode, cardinalityAllowed, eqNat_spec, length_spec, number,
      constant_spec, Checked.asNat_nat]
    congr 1

private theorem rowsAllowedWithin_spec (p : Plan row item) (count : Nat) (rows : List (Checked row)) :
    (rowsAllowedWithin p count).meaning (sequence rows) = boolean
      (decide (rows.length ≤ count) && (cardinalityAllowed p.cardinality rows.length &&
        rows.all (fun row => DomainAuthority.truth (p.valid.meaning row)))) := by
  have all := RetentionData.allWith_spec ((snd .unit row).compose p.valid)
    (fun _ row => DomainAuthority.truth (p.valid.meaning row))
    (by intro c row; exact (DomainAuthority.boolean_truth _).symm)
    (.pair Checked.unit (sequence rows))
  simp only [rowsAllowedWithin, conjunction_spec, le_spec, length_spec, number, constant_spec,
    Checked.asNat_nat, DomainAuthority.truth_boolean, cardinalityCode_spec,
    PureFunction.compose_meaning, fork_spec, identity_spec, all,
    Checked.parts_pair, sequenceValues_sequence]

theorem rowsAllowed_spec (p : Plan row item) (rows : List (Checked row)) :
    (rowsAllowed p).meaning (sequence rows) = boolean
      (decide (rows.length ≤ 1000) && (cardinalityAllowed p.cardinality rows.length &&
        rows.all (fun row => DomainAuthority.truth (p.valid.meaning row)))) :=
  rowsAllowedWithin_spec p 1000 rows

set_option backward.isDefEq.respectTransparency.types false in
theorem finish_spec (p : Plan row item) (binding : Checked Binding)
    (rows : List (Checked row)) (sum : Option (Option (List Bool))) (bytes : Option (Checked Scalar)) :
    (finish p).meaning (.pair binding (.pair (sequence rows)
      (.pair (Library.optional (sum.map fun s => Library.optional (s.map Binary.encode))) (Library.optional bytes)))) =
      Library.optional (sum.bind fun s => bytes.bind fun b =>
        if scalarValue b ≤ 8 * 1024 * 1024 then some (packed p binding rows s) else none) := by
  unfold finish
  rw [finishCode_optional]
  have cap : FixedWord.value 64 (FixedWord.ofNat 64 (8 * 1024 * 1024)) = 8 * 1024 * 1024 :=
    FixedWord.ofNat_exact 64 (8 * 1024 * 1024) (by decide)
  simp only [withinWord_spec, cap, DomainAuthority.truth_boolean, decide_eq_true_eq]
  cases sum with
  | none => rfl
  | some total =>
    simp only [Option.map_some, Option.bind_some, pack_spec, scalarValue]
    rfl

theorem admitRows_spec (p : Plan row item) (binding : Checked Binding) (rows : List (Checked row)) :
    (admitRows p).meaning (.pair binding (sequence rows)) = Library.optional (admit p binding rows) := by
  simp only [admitRows, admitUsing_spec, rowsAllowed_spec, DomainAuthority.truth_boolean,
    sumRows_spec, bytesRows_spec, finish_spec]
  simp only [admit, Bool.and_assoc]
  cases gate : decide (rows.length ≤ 1000) && (cardinalityAllowed p.cardinality rows.length &&
    rows.all (fun value => DomainAuthority.truth (p.valid.meaning value))) <;>
    simp only [gate, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] <;> rfl

theorem materialize_spec (p : Plan row item) (binding : Checked Binding) (rows : List (Checked row)) :
    (materialize p).meaning (.pair binding (sequence rows)) =
      Library.optional (materializeModel p binding rows) := by
  rw [materialize, passBinding_spec, orderedWindow_spec, admitRows_spec]
  rfl

theorem materialize_checked (p : Plan row item) (input : Checked (.product Binding (.list row))) :
    (materialize p).meaning input =
      Library.optional (materializeModel p input.parts.1 (sequenceValues input.parts.2)) := by
  simpa only [sequence_sequenceValues, pair_eta] using
    materialize_spec p input.parts.1 (sequenceValues input.parts.2)

theorem joinedMaterialize_spec {left right : Ty} (predicate : PureFunction (.product left right) .boolean)
    (p : Plan (.product left right) item) (binding : Checked Binding)
    (lhs : List (Checked left)) (rhs : List (Checked right)) :
    (joinedMaterialize predicate p).meaning
      (.pair binding (.pair (sequence lhs) (sequence rhs))) =
      Library.optional (materializeModel p binding (joinModel predicate lhs rhs)) := by
  rw [joinedMaterialize, passBinding_spec, join_spec, materialize_spec]

theorem materialize_sentinel_rejection (p : Plan row item) (binding : Checked Binding)
    (rows : List (Checked row)) (oversized : 1000 < (selected p rows).length) :
    (materialize p).meaning (.pair binding (sequence rows)) = .left .unit := by
  rw [materialize_spec, sentinel_rejects p binding rows oversized]
  rfl

def definition (p : Plan row item) :
    Module.Definition (PureFunction (.product Binding (.list row)) (.option (Content item))) :=
  ⟨⟨"domain.relational.materialize", 1⟩, materialize p⟩
def specification (p : Plan row item) :
    Module.Specification (PureFunction (.product Binding (.list row)) (.option (Content item))) :=
  ⟨⟨"domain.relational.filter-order-project-aggregate", 1⟩, fun f => ∀ input,
    f.meaning input = Library.optional (materializeModel p input.parts.1 (sequenceValues input.parts.2))⟩
theorem certificate (p : Plan row item) : Module.Certificate True (specification p) (definition p) :=
  ⟨fun _ => materialize_checked p⟩
def client (p : Plan row item) :=
  Module.importDefinition (definition p) (specification p) (certificate p) True.intro

theorem client_executes (p : Plan row item) (input : Checked (.product Binding (.list row)))
    (world : World [] .unit) :
    evaluate ((client p).val.steps input + extraSteps) ((client p).val.cells input + extraCells)
      (client p).val.code (Environment.empty.cons input) world =
      .success (Library.optional (materializeModel p input.parts.1 (sequenceValues input.parts.2)))
        world extraSteps extraCells := by
  rw [← (client p).property.2 input]
  exact (client p).val.executes input world

/-- Descriptor admission is computational rather than a supplied allow flag.
    Field resolution specializes project/order/filter/sum code before this
    boundary; its correspondence to the source schema is a client obligation.
    Count is compiled here and cannot be replaced by a caller aggregate oracle. -/
def declaredPlan (q : Query) (p : Plan row item) : Plan row item :=
  { p with cardinality := q.cardinality, delta := match q.aggregate with
    | .absent => none
    | .count => some (constant (Binary.encode (List.replicate 63 false ++ [true])))
    | .sum _ => p.delta }

def declaredAllowed (root : Table) (joined : Option Table) (catalog : List ForeignKey)
    (q : Query) (p : Plan row item) : Bool :=
  validate root joined catalog q && match q.aggregate with
    | .sum _ => p.delta.isSome
    | _ => true

def declaredMaterialize (root : Table) (joined : Option Table) (catalog : List ForeignKey)
    (q : Query) (p : Plan row item) :
    PureFunction (.product Binding (.list row)) (.option (Content item)) :=
  choose (constant (boolean (declaredAllowed root joined catalog q p)))
    (client (declaredPlan q p)).val (constant (.left .unit))

theorem declaredMaterialize_spec (root : Table) (joined : Option Table) (catalog : List ForeignKey)
    (q : Query) (p : Plan row item) (input : Checked (.product Binding (.list row))) :
    (declaredMaterialize root joined catalog q p).meaning input =
      if declaredAllowed root joined catalog q p then
        Library.optional (materializeModel (declaredPlan q p) input.parts.1 (sequenceValues input.parts.2))
      else .left .unit := by
  simp only [declaredMaterialize, choose_spec, constant_spec, DomainAuthority.truth_boolean,
    (client (declaredPlan q p)).property.2 input]

end Ral.DomainRelational
