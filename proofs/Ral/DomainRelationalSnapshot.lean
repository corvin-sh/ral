import Ral.DomainRelationalSource
import Ral.AtomicPreparation

set_option backward.isDefEq.respectTransparency.types false

namespace Ral.DomainRelationalSnapshot

open PureTerm Library SnapshotData DomainRelationalData

abbrev Measured (item : Ty) := Ty.product Scalar (Content item)
abbrev Context := Ty.product Current (.product .nat .nat)
abbrev Input (row : Ty) := Ty.product Context (.list row)

/-- Attach the already computed measurement; no serializer, aggregate, sort,
    projection, or byte fold is executed twice by this composition. -/
def attach {content size : Ty} : PureFunction (.product (.option content) (.option size))
    (.option (.product size content)) :=
  (cases (first (ref .zero)) (left (literal .unit))
    (cases (second (ref (.successor .zero))) (left (literal .unit))
      (right (pair (ref .zero) (ref (.successor .zero)))))).toFunction

def attachModel (content : Option (Checked a)) (size : Option (Checked b)) :
    Option (Checked (.product b a)) :=
  content.bind fun value => size.map fun measured => .pair measured value

theorem attach_spec (content : Option (Checked a)) (size : Option (Checked b)) :
    attach.meaning (.pair (Library.optional content) (Library.optional size)) =
      Library.optional (attachModel content size) := by
  cases content <;> cases size <;> rfl

def measuredFinish (p : Plan row item) :
    PureFunction (DomainRelational.finishInput row) (.option (Measured item)) :=
  (fork (DomainRelational.finish p)
    ((snd _ _).compose ((snd _ _).compose (snd _ _)))).compose attach

theorem measuredFinish_spec (p : Plan row item) (binding : Checked Binding)
    (rows : List (Checked row)) (sum : Option (Option (List Bool))) (bytes : Option (Checked Scalar)) :
    (measuredFinish p).meaning (.pair binding (.pair (sequence rows)
      (.pair (Library.optional (sum.map fun s => Library.optional (s.map Binary.encode))) (Library.optional bytes)))) =
      Library.optional (attachModel (sum.bind fun s => bytes.bind fun b =>
        if scalarValue b ≤ 8 * 1024 * 1024 then some (packed p binding rows s) else none) bytes) := by
  simp only [measuredFinish, PureFunction.compose_meaning, fork_spec, snd_spec,
    Checked.parts_pair, DomainRelational.finish_spec, attach_spec]

private def admitUsing {row result : Ty}
    (allowed : PureFunction (.list row) .boolean)
    (sum : PureFunction (.list row) (.option (.option Binary.word)))
    (size : PureFunction (.list row) (.option Scalar))
    (finish : PureFunction (DomainRelational.finishInput row) (.option result)) :
    PureFunction (.product Binding (.list row)) (.option result) :=
  choose ((snd _ _).compose allowed)
    ((fork (fst _ _) (fork (snd _ _) ((snd _ _).compose (fork sum size)))).compose finish)
    (constant (.left .unit))

private theorem admitUsing_spec {row result : Ty}
    (allowed : PureFunction (.list row) .boolean)
    (sum : PureFunction (.list row) (.option (.option Binary.word)))
    (size : PureFunction (.list row) (.option Scalar))
    (finish : PureFunction (DomainRelational.finishInput row) (.option result))
    (binding : Checked Binding) (rows : Checked (.list row)) :
    (admitUsing allowed sum size finish).meaning (.pair binding rows) =
      if DomainAuthority.truth (allowed.meaning rows) then
        finish.meaning (.pair binding (.pair rows (.pair (sum.meaning rows) (size.meaning rows))))
      else .left .unit := by
  simp only [admitUsing, choose_spec, PureFunction.compose_meaning, snd_spec,
    Checked.parts_pair, fork_spec, fst_spec, constant_spec]

def measuredAdmit (p : Plan row item) :
    PureFunction (.product Binding (.list row)) (.option (Measured item)) :=
  admitUsing (DomainRelational.rowsAllowed p) (DomainRelational.sumRows p)
    (DomainRelational.bytesRows p) (measuredFinish p)

theorem measuredAdmit_spec (p : Plan row item) (binding : Checked Binding) (rows : List (Checked row)) :
    (measuredAdmit p).meaning (.pair binding (sequence rows)) =
      Library.optional (attachModel (admit p binding rows) (byteTotal p rows)) := by
  simp only [measuredAdmit, admitUsing_spec, DomainRelational.rowsAllowed_spec,
    DomainAuthority.truth_boolean, DomainRelational.sumRows_spec,
    DomainRelational.bytesRows_spec, measuredFinish_spec]
  simp only [admit, Bool.and_assoc]
  cases gate : decide (rows.length ≤ 1000) && (cardinalityAllowed p.cardinality rows.length &&
    rows.all (fun value => DomainAuthority.truth (p.valid.meaning value))) <;>
    simp only [gate, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] <;> rfl

private def transformBinding (transform : PureFunction input output)
    (consume : PureFunction (.product Binding output) result) :
    PureFunction (.product Binding input) result :=
  (fork (fst _ _) ((snd _ _).compose transform)).compose consume

private theorem transformBinding_spec (transform : PureFunction input output)
    (consume : PureFunction (.product Binding output) result) (binding : Checked Binding) (value : Checked input) :
    (transformBinding transform consume).meaning (.pair binding value) =
      consume.meaning (.pair binding (transform.meaning value)) := by
  simp only [transformBinding, PureFunction.compose_meaning, fork_spec, fst_spec, snd_spec, Checked.parts_pair]

def measuredMaterialize (p : Plan row item) :
    PureFunction (.product Binding (.list row)) (.option (Measured item)) :=
  transformBinding (DomainRelational.orderedWindow p) (measuredAdmit p)

def measuredModel (p : Plan row item) (binding : Checked Binding) (rows : List (Checked row)) :=
  attachModel (materializeModel p binding rows) (byteTotal p (window p rows))

theorem measuredMaterialize_spec (p : Plan row item) (binding : Checked Binding) (rows : List (Checked row)) :
    (measuredMaterialize p).meaning (.pair binding (sequence rows)) =
      Library.optional (measuredModel p binding rows) := by
  rw [measuredMaterialize, transformBinding_spec, DomainRelational.orderedWindow_spec, measuredAdmit_spec]
  rfl

private theorem attach_success {a b : Ty} (content : Option (Checked a)) (size : Option (Checked b))
    (measured : Checked (.product b a)) (success : attachModel content size = some measured) :
    content = some measured.parts.2 ∧ size = some measured.parts.1 := by
  cases content with
  | none => cases success
  | some value =>
    cases size with
    | none => cases success
    | some amount =>
      simp only [attachModel, Option.bind_some, Option.map_some] at success
      cases success
      exact ⟨rfl, rfl⟩

theorem measured_success (p : Plan row item) (binding : Checked Binding) (rows : List (Checked row))
    (measured : Checked (Measured item)) (success : measuredModel p binding rows = some measured) :
    materializeModel p binding rows = some measured.parts.2 ∧
      byteTotal p (window p rows) = some measured.parts.1 :=
  attach_success _ _ measured success

/-- Structurally assemble Snapshot's exact create input from the complete
    admitted content and the very same checked byte accumulator. -/
def createInputUsing {current size content : Ty} :
    PureFunction (.product (.product current (.product .nat .nat)) (.product size content))
      (.product current (.product size (.product .nat (.product .nat content)))) :=
  (pair (first (first (ref .zero)))
    (pair (first (second (ref .zero)))
      (pair (first (second (first (ref .zero))))
        (pair (second (second (first (ref .zero)))) (second (second (ref .zero))))))).toFunction

def createInputModelUsing {current size content : Ty}
    (context : Checked (.product current (.product .nat .nat))) (measured : Checked (.product size content)) :
    Checked (.product current (.product size (.product .nat (.product .nat content)))) :=
  .pair context.parts.1 (.pair measured.parts.1
    (.pair context.parts.2.parts.1 (.pair context.parts.2.parts.2 measured.parts.2)))

def createInputModel (context : Checked Context) (measured : Checked (Measured item)) :
    Checked (CreateInput item Totals) := @createInputModelUsing Current Scalar (Content item) context measured

theorem createInputUsing_spec {current size content : Ty}
    (context : Checked (.product current (.product .nat .nat))) (measured : Checked (.product size content)) :
    createInputUsing.meaning (.pair context measured) =
      .pair context.parts.1 (.pair measured.parts.1
        (.pair context.parts.2.parts.1 (.pair context.parts.2.parts.2 measured.parts.2))) := rfl

private def createUsing {current size content result : Ty}
    (next : PureFunction (.product current (.product size (.product .nat (.product .nat content)))) result) :
    PureFunction (.product (.product current (.product .nat .nat)) (.product size content)) result :=
  createInputUsing.compose next

private theorem createUsing_spec {current size content result : Ty}
    (next : PureFunction (.product current (.product size (.product .nat (.product .nat content)))) result)
    (context : Checked (.product current (.product .nat .nat))) (measured : Checked (.product size content)) :
    (createUsing next).meaning (.pair context measured) =
      next.meaning (createInputModelUsing context measured) := by
  rw [createUsing, PureFunction.compose_meaning, createInputUsing_spec]
  rfl

private theorem createUsing_model_spec {current size content result : Ty}
    (next : PureFunction (.product current (.product size (.product .nat (.product .nat content)))) result)
    (model : Checked (.product current (.product size (.product .nat (.product .nat content)))) → Checked result)
    (law : ∀ input, next.meaning input = model input)
    (context : Checked (.product current (.product .nat .nat))) (measured : Checked (.product size content)) :
    (createUsing next).meaning (.pair context measured) = model (createInputModelUsing context measured) := by
  rw [createUsing_spec, law]

private theorem pair_eta (input : Checked (.product a b)) :
    Checked.pair input.parts.1 input.parts.2 = input := by
  obtain ⟨raw, typed⟩ := input
  cases typed
  rfl

/-- Replace only the semantic value through its proved equality. The executable
    P0 term and both exact CEK costs remain definitionally unchanged. -/
private def modeled {input output : Ty} (function : PureFunction input output)
    (model : Checked input → Checked output)
    (law : ∀ value, function.meaning value = model value) : PureFunction input output where
  code := function.code
  run value := ⟨model value, function.steps value, function.cells value⟩
  correct value world := by
    have execution := function.correct value world
    have valueLaw : (function.run value).value = model value := law value
    rw [valueLaw] at execution
    exact execution

private theorem modeled_preserves {input output : Ty} (function : PureFunction input output)
    (model : Checked input → Checked output)
    (law : ∀ value, function.meaning value = model value) (value : Checked input) :
    (modeled function model law).code = function.code ∧
      (modeled function model law).steps value = function.steps value ∧
      (modeled function model law).cells value = function.cells value :=
  ⟨rfl, rfl, rfl⟩

private def createUsingCertified {current size content result : Ty}
    (next : PureFunction (.product current (.product size (.product .nat (.product .nat content)))) result)
    (model : Checked (.product current (.product size (.product .nat (.product .nat content)))) → Checked result)
    (law : ∀ input, next.meaning input = model input) :
    PureFunction (.product (.product current (.product .nat .nat)) (.product size content)) result :=
  modeled (createUsing next)
    (fun input => model (createInputModelUsing input.parts.1 input.parts.2))
    (fun input => by
      have result := createUsing_model_spec next model law input.parts.1 input.parts.2
      simpa only [pair_eta] using result)

def createMeasured (item : Ty) : PureFunction (.product Context (Measured item)) (Result item Totals) :=
  @createUsingCertified Current Scalar (Content item) (Result item Totals)
    (DomainSnapshot.productionClient item Totals).create
    (DomainSnapshot.createModel (item := item) (aggregate := Totals) production)
    (DomainSnapshot.productionClient_spec item Totals).create

theorem createMeasured_spec (context : Checked Context) (measured : Checked (Measured item)) :
    (createMeasured item).meaning (.pair context measured) =
      DomainSnapshot.createModel production (createInputModel context measured) := rfl

private def consume {context value result : Ty}
    (next : PureFunction (.product context value) (.option result)) :
    PureFunction (.product context (.option value)) (.option result) :=
  (cases (second (ref .zero)) (left (literal .unit))
    (call next (pair (first (ref (.successor .zero))) (ref .zero)))).toFunction

def optionalResult {α β : Type} (empty : β) (next : α → β) : Option α → β
  | none => empty
  | some value => next value

private theorem consume_spec {context value result : Ty}
    (next : PureFunction (.product context value) (.option result)) (ctx : Checked context)
    (values : Option (Checked value)) :
    (consume next).meaning (.pair ctx (Library.optional values)) =
      @optionalResult (Checked value) (Checked (.option result))
        (.left .unit) (fun value => next.meaning (.pair ctx value)) values := by
  cases values <;> simp only [optionalResult, Ty.option, consume, toFunction_meaning, cases_value, second_value,
    first_value, call_value, pair_value, ref_value, Environment.cons, Checked.parts_pair,
    Library.optional, Checked.branch_left, Checked.branch_right, left_value, literal_value]

private def launchUsing (binding : PureFunction context Binding)
    (materialize : PureFunction (.product Binding rows) (.option measured))
    (next : PureFunction (.product context measured) (.option result)) :
    PureFunction (.product context rows) (.option result) :=
  (fork (fst _ _) ((fork ((fst _ _).compose binding) (snd _ _)).compose materialize)).compose (consume next)

private theorem launchUsing_spec (binding : PureFunction context Binding)
    (materialize : PureFunction (.product Binding rows) (.option measured))
    (next : PureFunction (.product context measured) (.option result))
    (ctx : Checked context) (values : Checked rows) :
    (launchUsing binding materialize next).meaning (.pair ctx values) =
      (consume next).meaning (.pair ctx (materialize.meaning (.pair (binding.meaning ctx) values))) := by
  simp only [launchUsing, PureFunction.compose_meaning, fork_spec, fst_spec, snd_spec, Checked.parts_pair]

private theorem optionalResult_congr {α β : Type} (value : Option α) (empty : β)
    (left right : α → β) (same : ∀ value, left value = right value) :
    optionalResult empty left value = optionalResult empty right value :=
  congrArg (fun next => optionalResult empty next value) (funext same)

private theorem launchRows_model_spec {current row measured result : Ty}
    (binding : PureFunction current Binding)
    (bindingModel : Checked current → Checked Binding)
    (bindingLaw : ∀ value, binding.meaning value = bindingModel value)
    (materialize : PureFunction (.product Binding (.list row)) (.option measured))
    (materializeModel : Checked Binding → List (Checked row) → Option (Checked measured))
    (materializeLaw : ∀ binding rows,
      materialize.meaning (.pair binding (sequence rows)) = Library.optional (materializeModel binding rows))
    (next : PureFunction (.product (.product current (.product .nat .nat)) measured) (.option result))
    (nextModel : Checked (.product current (.product .nat .nat)) → Checked measured → Checked (.option result))
    (nextLaw : ∀ context value, next.meaning (.pair context value) = nextModel context value)
    (context : Checked (.product current (.product .nat .nat))) (rows : List (Checked row)) :
    (launchUsing ((fst current (.product .nat .nat)).compose binding) materialize next).meaning
        (.pair context (sequence rows)) =
      optionalResult (.left .unit) (nextModel context)
        (materializeModel (bindingModel context.parts.1) rows) := by
  rw [launchUsing_spec, PureFunction.compose_meaning, fst_spec, bindingLaw, materializeLaw, consume_spec]
  exact optionalResult_congr _ (.left .unit) _ (nextModel context) (nextLaw context)

private def launchRowsCertified {current row measured result : Ty}
    (binding : PureFunction current Binding)
    (bindingModel : Checked current → Checked Binding)
    (bindingLaw : ∀ value, binding.meaning value = bindingModel value)
    (materialize : PureFunction (.product Binding (.list row)) (.option measured))
    (materializeModel : Checked Binding → List (Checked row) → Option (Checked measured))
    (materializeLaw : ∀ binding rows,
      materialize.meaning (.pair binding (sequence rows)) = Library.optional (materializeModel binding rows))
    (next : PureFunction (.product (.product current (.product .nat .nat)) measured) (.option result))
    (nextModel : Checked (.product current (.product .nat .nat)) → Checked measured → Checked (.option result))
    (nextLaw : ∀ context value, next.meaning (.pair context value) = nextModel context value) :
    PureFunction (.product (.product current (.product .nat .nat)) (.list row)) (.option result) :=
  modeled (launchUsing ((fst current (.product .nat .nat)).compose binding) materialize next)
    (fun input => optionalResult (.left .unit) (nextModel input.parts.1)
      (materializeModel (bindingModel input.parts.1.parts.1) (sequenceValues input.parts.2)))
    (fun input => by
      have result := launchRows_model_spec binding bindingModel bindingLaw
        materialize materializeModel materializeLaw next nextModel nextLaw
        input.parts.1 (sequenceValues input.parts.2)
      simpa only [sequence_sequenceValues, pair_eta] using result)

private theorem creation_binding_law (current : Checked Current) :
    DomainSnapshot.liveBinding.meaning current = current.parts.2.parts.1 := rfl

private theorem creation_materialize_law (p : Plan row item)
    (binding : Checked Binding) (rows : List (Checked row)) :
    @PureFunction.meaning (.product Binding (.list row)) (.option (Measured item))
      (measuredMaterialize p) (.pair binding (sequence rows)) =
      Library.optional (measuredModel p binding rows) :=
  measuredMaterialize_spec p binding rows

private theorem creation_next_law (item : Ty)
    (context : Checked (.product Current (.product .nat .nat))) (measured : Checked (Measured item)) :
    @PureFunction.meaning (.product (.product Current (.product .nat .nat)) (Measured item))
      (.option (.product (Snapshot item Totals) (Page item Totals)))
      (createMeasured item) (.pair context measured) =
      (show Checked (.option (.product (Snapshot item Totals) (Page item Totals))) from
        DomainSnapshot.createModel production (createInputModel context measured)) := rfl

def create (p : Plan row item) : PureFunction (Input row) (Result item Totals) :=
  @launchRowsCertified Current row (Measured item)
    (.product (Snapshot item Totals) (Page item Totals))
    DomainSnapshot.liveBinding (fun current => current.parts.2.parts.1) creation_binding_law
    (measuredMaterialize p) (measuredModel p) (creation_materialize_law p)
    (createMeasured item)
    (fun context measured => DomainSnapshot.createModel production (createInputModel context measured))
    (creation_next_law item)

def createModel (p : Plan row item) (context : Checked Context) (rows : List (Checked row)) :
    Checked (Result item Totals) :=
  @optionalResult (Checked (Measured item)) (Checked (Result item Totals)) (.left .unit)
    (fun measured => DomainSnapshot.createModel production (createInputModel context measured))
    (measuredModel p context.parts.1.parts.2.parts.1 rows)

theorem create_spec (p : Plan row item) (context : Checked Context) (rows : List (Checked row)) :
    (create p).meaning (.pair context (sequence rows)) = createModel p context rows := by
  change createModel p context (sequenceValues (sequence rows)) = createModel p context rows
  rw [sequenceValues_sequence]

def continueSnapshot (item : Ty) := (DomainSnapshot.productionClient item Totals).continueSnapshot

theorem continue_spec (input : Checked (ContinueInput item Totals)) :
    (continueSnapshot item).meaning input = DomainSnapshot.continueModel production input :=
  (DomainSnapshot.productionClient_spec item Totals).continueSnapshot input

/-- Concrete materialization and freezing discharge the former opaque faithful
    materialization/aggregate premises. Whole records and ALL source identities
    survive freezing; pagination has not occurred on either vector. -/
theorem frozen_linkage (p : Plan row item) (context : Checked Context) (rows : List (Checked row))
    (measured : Checked (Measured item)) (saved : Checked (Snapshot item Totals))
    (materialized : measuredModel p context.parts.1.parts.2.parts.1 rows = some measured)
    (frozen : DomainSnapshot.frozenModel production (createInputModel context measured) = some saved) :
    sequenceValues ((DomainSnapshot.rows item Totals).meaning saved.parts.2) =
      (selected p rows).map p.project.meaning ∧
    sequenceValues ((DomainSnapshot.sources item Totals).meaning saved.parts.2) =
      (selected p rows).flatMap (fun value => sequenceValues (p.sources.meaning value)) := by
  have content := (DomainSnapshot.frozenModel_success production _ saved frozen).2
  change saved.parts.2 = measured.parts.2 at content
  rw [content]
  have admitted := (measured_success p _ rows measured materialized).1
  exact ⟨materialize_payloads p _ rows measured.parts.2 admitted,
    materialize_provenance p _ rows measured.parts.2 admitted⟩

/-- Frozen totals are the exact complete selected-row count and the output of
    the implemented checked signed fold, not an independently faithful payload. -/
theorem frozen_aggregate_linkage (p : Plan row item) (context : Checked Context) (rows : List (Checked row))
    (measured : Checked (Measured item)) (saved : Checked (Snapshot item Totals))
    (materialized : measuredModel p context.parts.1.parts.2.parts.1 rows = some measured)
    (frozen : DomainSnapshot.frozenModel production (createInputModel context measured) = some saved) :
    ∃ sum, aggregate p (selected p rows) = some sum ∧
      (DomainSnapshot.aggregateValue item Totals).meaning saved.parts.2 =
        .pair (.nat (selected p rows).length) (Library.optional (sum.map Binary.encode)) := by
  have admission := (measured_success p _ rows measured materialized).1
  have bounded := (materialize_complete p _ rows measured.parts.2 admission).1
  have exactWindow : window p rows = selected p rows := by
    apply List.take_of_length_le
    omega
  have admitted : admit p context.parts.1.parts.2.parts.1 (selected p rows) = some measured.parts.2 := by
    simpa only [materializeModel, exactWindow] using admission
  obtain ⟨_, _, _, sum, _, sumExact, _, _, packed⟩ :=
    admit_success p _ (selected p rows) measured.parts.2 admitted
  have content := (DomainSnapshot.frozenModel_success production _ saved frozen).2
  change saved.parts.2 = measured.parts.2 at content
  refine ⟨sum, sumExact, ?_⟩
  rw [content, packed]
  rfl

theorem created_page (p : Plan row item) (context : Checked Context) (rows : List (Checked row))
    (measured : Checked (Measured item)) (saved : Checked (Snapshot item Totals))
    (materialized : measuredModel p context.parts.1.parts.2.parts.1 rows = some measured)
    (allowed : DomainSnapshot.createPermitted production (createInputModel context measured) = true)
    (frozen : DomainSnapshot.frozenModel production (createInputModel context measured) = some saved) :
    (create p).meaning (.pair context (sequence rows)) = .right (.pair saved
      (DomainSnapshot.pageModel measured.parts.2 0 context.parts.2.parts.2.asNat)) := by
  rw [create_spec]
  simp only [createModel, materialized, optionalResult, DomainSnapshot.createModel, allowed, ↓reduceIte,
    frozen, Option.map_some, Library.optional]
  rfl

/-- Current evidence covers the complete protected vector, including joined
    sources outside this page. Any such denial removes rows/count/aggregate and
    the saved token together, not merely the offending page row. -/
theorem off_page_denied (input : Checked (ContinueInput item Totals)) (source : Checked DomainAuthority.Row)
    (member : source ∈ sequenceValues input.parts.1.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2)
    (denied : DomainAuthority.rowPermitted source = false) :
    (continueSnapshot item).meaning input = .left .unit := by
  rw [continue_spec, ← DomainSnapshot.continue_spec production input]
  exact DomainSnapshot.denied_source production input source member denied

theorem denied_preserves_world (input : Checked (ContinueInput item Totals)) (source : Checked DomainAuthority.Row)
    (member : source ∈ sequenceValues input.parts.1.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2)
    (denied : DomainAuthority.rowPermitted source = false) (world : World [] .unit) :
    evaluate ((continueSnapshot item).steps input + extraSteps) ((continueSnapshot item).cells input + extraCells)
      (continueSnapshot item).code (Environment.empty.cons input) world =
      .success (.left .unit) world extraSteps extraCells := by
  rw [← off_page_denied input source member denied]
  exact (continueSnapshot item).executes input world

structure Implementation (row item : Ty) where
  create : PureFunction (Input row) (Result item Totals)
  continueSnapshot : PureFunction (ContinueInput item Totals) (Result item Totals)

structure Laws (p : Plan row item) (functions : Implementation row item) : Prop where
  create : ∀ context rows, functions.create.meaning (.pair context (sequence rows)) = createModel p context rows
  continueSnapshot : ∀ input, functions.continueSnapshot.meaning input = DomainSnapshot.continueModel production input

def definition (p : Plan row item) : Module.Definition (Implementation row item) :=
  ⟨⟨"domain.relational.snapshot-composition", 1⟩, ⟨create p, continueSnapshot item⟩⟩
def specification (p : Plan row item) : Module.Specification (Implementation row item) :=
  ⟨⟨"domain.relational.full-source-snapshot", 1⟩, Laws p⟩
theorem certificate (p : Plan row item) : Module.Certificate True (specification p) (definition p) :=
  ⟨fun _ => ⟨create_spec p, continue_spec⟩⟩
def client (p : Plan row item) : Implementation row item :=
  (Module.importDefinition (definition p) (specification p) (certificate p) True.intro).val

/-- SQL completeness/authenticity, canonical typed decoding, authentic live
    authority/identity facts, serializer correspondence, clock/token ingress,
    and physical DB publication/concurrency remain explicit adapter premises.
    This pure client does not claim that computing a frozen value durably writes
    a snapshot or rolls back external side effects. -/
structure AdapterPremises (sql decoding liveFacts serializer clockTokens publication : Prop) : Prop where
  sql : sql
  decoding : decoding
  liveFacts : liveFacts
  serializer : serializer
  clockTokens : clockTokens
  publication : publication

end Ral.DomainRelationalSnapshot
