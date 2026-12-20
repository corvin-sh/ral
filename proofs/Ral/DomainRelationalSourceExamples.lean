import Ral.DomainRelationalCollectionExamples
import Ral.DomainRelationalSource
import Ral.DomainRelationalJsonSize

set_option backward.isDefEq.respectTransparency.types false

namespace Ral.DomainRelationalSourceExamples

open PureTerm Library SnapshotData DomainRelationalData DomainRelationalCollectionExamples
open DomainRelationalSource

/-- The bytes are preserved, not hashed or interpreted as a numeric key.
    Canonical UTF-8 and octet bounds are obligations of the source decoder. -/
def octets (value : Checked Bytes) : List Nat :=
  (sequenceValues value).map Checked.asNat

theorem octets_injective {left right : Checked Bytes}
    (equal : octets left = octets right) : left = right := by
  have values := congrArg (List.map Checked.nat) equal
  simp only [octets, List.map_map, Function.comp_def, nat_eta] at values
  change (sequenceValues left).map id = (sequenceValues right).map id at values
  rw [List.map_id, List.map_id] at values
  have encoded := congrArg sequence values
  simpa only [sequence_sequenceValues] using encoded

/-- All four source record fields, with the actual source keys and nominal tag. -/
def detailValue (value : Checked Detail) : DomainRelationalSource.Value :=
  .record "Detail" [("label", .text (octets value.parts.1)),
    ("bytes", .bytes (octets value.parts.2.parts.1)),
    ("used", .integer value.parts.2.parts.2.parts.1.asNat),
    ("limit", .integer value.parts.2.parts.2.parts.2.asNat)]

def stateValue (value : Checked State) : DomainRelationalSource.Value :=
  match value.branch with
  | .inl _ => .variant "State" "Pending" none
  | .inr payload => .variant "State" "Ready" (some (detailValue payload))

/-- Independent source invariant; it does not mention a PureFunction or Plan. -/
def DetailInvariant (value : Checked Detail) : Prop :=
  value.parts.2.parts.2.parts.1.asNat ≤ value.parts.2.parts.2.parts.2.asNat ∧
  value.parts.2.parts.2.parts.2.asNat ≤ 100 ∧
  (sequenceValues value.parts.1).length ≤ 128 ∧
  (sequenceValues value.parts.2.parts.1).length ≤ 128

instance (value : Checked Detail) : Decidable (DetailInvariant value) := by
  unfold DetailInvariant
  infer_instance

def StateInvariant (value : Checked State) : Prop :=
  match value.branch with
  | .inl _ => True
  | .inr payload => DetailInvariant payload

instance (value : Checked State) : Decidable (StateInvariant value) := by
  unfold StateInvariant
  cases value.branch <;> infer_instance

def RowInvariant (value : Checked PairRow) : Prop :=
  DetailInvariant value.parts.2.parts.2.parts.2.parts.1 ∧
  StateInvariant value.parts.2.parts.2.parts.2.parts.2

instance (value : Checked PairRow) : Decidable (RowInvariant value) := by
  unfold RowInvariant
  infer_instance

private theorem length_checked (value : Checked (.list item)) :
    (length item).meaning value = .nat (sequenceValues value).length := by
  simpa only [sequence_sequenceValues] using length_spec (sequenceValues value)

theorem detailValid_source (value : Checked Detail) :
    DomainAuthority.truth (detailValid.meaning value) = decide (DetailInvariant value) := by
  simp only [detailValid, conjunction_spec, DomainAuthority.truth_boolean, le_spec,
    PureFunction.compose_meaning, fst_spec, snd_spec, number, constant_spec,
    length_checked, Checked.asNat_nat]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, DetailInvariant]

theorem stateValid_source (value : Checked State) :
    DomainAuthority.truth (stateValid.meaning value) = decide (StateInvariant value) := by
  simp only [stateValid, toFunction_meaning, cases_value, ref_value, Environment.cons,
    literal_value, call_value]
  cases branch : value.branch with
  | inl pending =>
    simp only [branch, StateInvariant, DomainAuthority.truth_boolean, decide_true]
  | inr payload =>
    simpa only [branch, StateInvariant] using detailValid_source payload

theorem joinedValid_source (value : Checked PairRow) :
    DomainAuthority.truth (joinedValid.meaning value) = decide (RowInvariant value) := by
  simp only [joinedValid, conjunction_spec, DomainAuthority.truth_boolean,
    PureFunction.compose_meaning, fst_spec, snd_spec, detailValid_source, stateValid_source]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, RowInvariant]

/-- Unsupported fields are absent. In particular this reduced typed row does
    not interpret Documents.price, Documents.amount, or Links.count. None is
    referenced by this query. Full-row ingress must still validate them. -/
def sourceField (field : Field) (value : Checked PairRow) : Option DomainRelationalSource.Value :=
  if field.joined then
    if field.name = "label" then some (.text (octets value.parts.2.parts.2.parts.1))
    else if field.name = "detail" then some (detailValue value.parts.2.parts.2.parts.2.parts.1)
    else if field.name = "state" then some (stateValue value.parts.2.parts.2.parts.2.parts.2)
    else none
  else
    if field.name = "label" then some (.text (octets value.parts.1.parts.2.parts.1))
    else if field.name = "payload" then some (.bytes (octets value.parts.1.parts.2.parts.2))
    else none

def outputValue (value : Checked Projection) : List (String × DomainRelationalSource.Value) :=
  [("a.id", .integer (FixedWord.value 63 value.parts.1)),
   ("a.payload", .bytes (octets value.parts.2.parts.1)),
   ("b.detail", detailValue value.parts.2.parts.2.parts.1),
   ("b.state", stateValue value.parts.2.parts.2.parts.2)]

/-- Canonical representation of a projected detail, independent of its numeric
    source invariant and of the executable sizing operation. -/
def DetailIngress (value : Checked Detail) : Prop :=
  DomainRelationalJsonSize.CanonicalText value.parts.1 ∧
  DomainRelationalJsonSize.CanonicalBytes value.parts.2.parts.1

def StateIngress (value : Checked State) : Prop :=
  match value.branch with
  | .inl _ => True
  | .inr payload => DetailIngress payload

def ProjectedIngress (value : Checked Projection) : Prop :=
  DomainRelationalJsonSize.CanonicalBytes value.parts.2.parts.1 ∧
  DetailIngress value.parts.2.parts.2.parts.1 ∧
  StateIngress value.parts.2.parts.2.parts.2

/-- Only projected payloads are modeled here. Validation of omitted fields and
    the actual host decoder remain full-row adapter obligations. -/
def RowIngress (value : Checked PairRow) : Prop :=
  ProjectedIngress (projection.meaning value)

theorem detailCodec_of_ingress (value : Checked Detail)
    (ingress : DetailIngress value) (valid : DetailInvariant value) :
    DomainRelationalJsonSize.DetailCodec value :=
  ⟨ingress.1, ingress.2, valid.1, valid.2.1⟩

theorem stateCodec_of_ingress (value : Checked State)
    (ingress : StateIngress value) (valid : StateInvariant value) :
    DomainRelationalJsonSize.StateCodec value := by
  cases branch : value.branch with
  | inl pending =>
    simpa only [DomainRelationalJsonSize.StateCodec, branch] using True.intro
  | inr payload =>
    simpa only [DomainRelationalJsonSize.StateCodec, branch] using
      detailCodec_of_ingress payload
        (by simpa only [StateIngress, branch] using ingress)
        (by simpa only [StateInvariant, branch] using valid)

theorem projected_typedCodec (value : Checked PairRow)
    (ingress : RowIngress value) (valid : RowInvariant value) :
    DomainRelationalJsonSize.TypedCodec (projection.meaning value) := by
  change DomainRelationalJsonSize.CanonicalBytes value.parts.1.parts.2.parts.2 ∧
    DetailIngress value.parts.2.parts.2.parts.2.parts.1 ∧
    StateIngress value.parts.2.parts.2.parts.2.parts.2 at ingress
  change DomainRelationalJsonSize.CanonicalBytes value.parts.1.parts.2.parts.2 ∧
    DomainRelationalJsonSize.DetailCodec value.parts.2.parts.2.parts.2.parts.1 ∧
    DomainRelationalJsonSize.StateCodec value.parts.2.parts.2.parts.2.parts.2
  exact ⟨ingress.1, detailCodec_of_ingress _ ingress.2.1 valid.1,
    stateCodec_of_ingress _ ingress.2.2 valid.2⟩

/-- A mathematical projected-object length, not an implementation or a claim
    about the actual host serde_json encoder. -/
def interpretation (sizeModel : Checked Projection → Nat) :
    Interpretation PairRow Projection where
  field := sourceField
  output := outputValue
  rootId value := FixedWord.value 63 value.parts.1.parts.1
  joinedId value := FixedWord.value 63 value.parts.2.parts.1
  ownerTenant _ := true
  decoded := RowIngress
  rowValid value := decide (RowInvariant value)
  protectedSources _ := []
  serializerBytes := sizeModel

/-- Sizing is required only for decoded, source-valid projected rows. Raw
    Checked values need not satisfy the source decoder's representation. -/
def ProjectedSizeExact (serializedSize : PureFunction Projection Scalar)
    (sizeModel : Checked Projection → Nat) : Prop :=
  ∀ value, RowIngress value → RowInvariant value →
    FixedWord.value 64 (serializedSize.meaning (projection.meaning value)) =
      sizeModel (projection.meaning value)

/-- Explicit physical-codec boundary: the real encoder must agree with the
    mathematical model on source-valid canonical projected output. -/
def HostJsonAgreement (hostJsonByteLength : List (String × DomainRelationalSource.Value) → Nat)
    (sizeModel : Checked Projection → Nat) : Prop :=
  ∀ value, RowIngress value → RowInvariant value →
    hostJsonByteLength (outputValue (projection.meaning value)) =
      sizeModel (projection.meaning value)

theorem host_json_refinement (serializedSize : PureFunction Projection Scalar)
    (sizeModel : Checked Projection → Nat)
    (hostJsonByteLength : List (String × DomainRelationalSource.Value) → Nat)
    (sizing : ProjectedSizeExact serializedSize sizeModel)
    (agreement : HostJsonAgreement hostJsonByteLength sizeModel)
    (value : Checked PairRow) (ingress : RowIngress value) (valid : RowInvariant value) :
    FixedWord.value 64 (serializedSize.meaning (projection.meaning value)) =
      hostJsonByteLength ((interpretation sizeModel).output (projection.meaning value)) :=
  (sizing value ingress valid).trans (agreement value ingress valid).symm

theorem omitted_price (value : Checked PairRow) :
    sourceField ⟨true, "price", .decimal⟩ value = none := rfl

theorem omitted_amount (value : Checked PairRow) :
    sourceField ⟨true, "amount", .bigint⟩ value = none := rfl

theorem omitted_count (value : Checked PairRow) :
    sourceField ⟨false, "count", .integer⟩ value = none := rfl

private theorem qualify_root_id : qualify links (some documents) "a.id" =
    some ⟨false, "id", .integer⟩ := by decide +kernel
private theorem qualify_payload : qualify links (some documents) "a.payload" =
    some ⟨false, "payload", .bytes⟩ := by decide +kernel
private theorem qualify_detail : qualify links (some documents) "b.detail" =
    some ⟨true, "detail", .record⟩ := by decide +kernel
private theorem qualify_state : qualify links (some documents) "b.state" =
    some ⟨true, "state", .variant⟩ := by decide +kernel
private theorem qualify_link_label : qualify links none "label" =
    some ⟨false, "label", .text⟩ := by decide +kernel
private theorem qualify_document_label : qualify documents none "label" =
    some ⟨false, "label", .text⟩ := by decide +kernel

theorem projection_source (sizeModel) (value : Checked PairRow) :
    (outputValue (projection.meaning value)).map (fun (name, field) => (name, some field)) =
      projectionModel (interpretation sizeModel) links (some documents) linkQuery value := by
  simp only [projection, PureFunction.compose_meaning, fork_spec, fst_spec, snd_spec,
    projectionModel, linkQuery, List.map_cons, List.map_nil,
    qualify_root_id, qualify_payload, qualify_detail, qualify_state]
  rfl

/-- Generic arithmetic lemma: no reduction of a 63/64-bit type is involved.
    The duplicated declared a.id key is followed by both identity tie-breakers. -/
private theorem repeated_root_order (a b c d : Nat) :
    (match (if compareInteger a b = .eq then
        (if compareInteger a b = .eq then some (compareInteger c d)
          else some (compareInteger a b))
      else some (compareInteger a b)) with
     | some .lt | some .eq => true
     | _ => false) = decide (a < b ∨ (a = b ∧ c ≤ d)) := by
  by_cases lt : a < b
  · have ilt : (a : Int) < b := by omega
    simp [compareInteger, lt, ilt]
  · by_cases eq : a = b
    · subst b
      by_cases lastLt : c < d
      · have ilt : (c : Int) < d := by omega
        have le : c ≤ d := by omega
        simp [compareInteger, ilt, le]
      · by_cases lastEq : c = d
        · subst d; simp [compareInteger]
        · have inlt : ¬ (c : Int) < d := by omega
          have ine : (c : Int) ≠ d := by omega
          have nle : ¬ c ≤ d := by omega
          simp [compareInteger, inlt, ine, nle]
    · have inlt : ¬ (a : Int) < b := by omega
      have ine : (a : Int) ≠ b := by omega
      simp [compareInteger, lt, eq, inlt, ine]

private theorem ordering_root_model (source : Interpretation row item) (left right : Checked row) :
    ordered source links (some documents) linkQuery left right =
      decide (source.rootId left < source.rootId right ∨
        (source.rootId left = source.rootId right ∧ source.joinedId left ≤ source.joinedId right)) := by
  unfold ordered
  simp only [linkQuery, compareRows, qualify_root_id]
  change (match (if compareInteger (source.rootId left) (source.rootId right) = .eq then
      (if compareInteger (source.rootId left) (source.rootId right) = .eq then
        some (compareInteger (source.joinedId left) (source.joinedId right))
      else some (compareInteger (source.rootId left) (source.rootId right)))
    else some (compareInteger (source.rootId left) (source.rootId right))) with
    | some .lt | some .eq => true
    | _ => false) = _
  exact repeated_root_order _ _ _ _

theorem ordering_source (sizeModel) (left right : Checked PairRow) :
    idPairLe left right =
      ordered (interpretation sizeModel) links (some documents) linkQuery left right :=
  (ordering_root_model (interpretation sizeModel) left right).symm

private theorem stateValue_kind (value : Checked State) : (stateValue value).kind = .variant := by
  unfold stateValue
  cases value.branch <;> rfl

theorem referenced_field_kinds (sizeModel) (name : String) (field : Field)
    (value : Checked PairRow) (member : name ∈ referencedFields linkQuery)
    (qualified : qualify links (some documents) name = some field) :
    ∃ interpreted, readField (interpretation sizeModel) field value = some interpreted ∧
      interpreted.kind = field.kind := by
  change name ∈ ["a.id", "a.payload", "b.detail", "b.state", "a.id"] at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with h | h | h | h | h
  · subst name
    rw [qualify_root_id] at qualified
    cases qualified
    exact ⟨_, rfl, rfl⟩
  · subst name
    rw [qualify_payload] at qualified
    cases qualified
    exact ⟨_, rfl, rfl⟩
  · subst name
    rw [qualify_detail] at qualified
    cases qualified
    exact ⟨_, rfl, rfl⟩
  · subst name
    rw [qualify_state] at qualified
    cases qualified
    exact ⟨_, rfl, stateValue_kind _⟩
  · subst name
    rw [qualify_root_id] at qualified
    cases qualified
    exact ⟨_, rfl, rfl⟩

private theorem oneWord_signed : SignedWord.signedValue oneWord = 1 := by decide +kernel
private theorem oneWord_width : oneWord.length = 64 := by decide +kernel

theorem coherent (serializedSize : PureFunction Projection Scalar) (sizeModel)
    (sizing : ProjectedSizeExact serializedSize sizeModel) :
    Coherent (interpretation sizeModel) links (some documents) [linkEdge] linkQuery []
      (linkPlan serializedSize) where
  descriptor := link_query_valid
  arguments := rfl
  selection value := rfl
  validity := joinedValid_source
  projection := projection_source sizeModel
  ordering := ordering_source sizeModel
  provenance value := rfl
  aggregate value := by
    simp only [linkPlan, Option.map, constant_spec, Binary.decode_encode, oneWord_signed,
      aggregateField, linkQuery]
  aggregateWidth delta equal value := by
    change some (constant (Binary.encode oneWord)) = some delta at equal
    cases equal
    simpa only [constant_spec, Binary.decode_encode] using oneWord_width
  cardinality := rfl
  bytes value ingress valid :=
    sizing value ingress (of_decide_eq_true valid)
  fieldKinds name field value member qualified _ :=
    referenced_field_kinds sizeModel name field value member qualified
  rootBounds value := FixedWord.value_bound 63 value.parts.1.parts.1
  joinedBounds value := FixedWord.value_bound 63 value.parts.2.parts.1

theorem foreignPredicate_source (sizeModel) (pair : Checked PairRow) :
    DomainAuthority.truth (foreignPredicate.meaning pair) =
      foreignMatch (interpretation sizeModel) links documents linkEdge pair := by
  have predicate := foreignPredicate_exact pair.parts.1 pair.parts.2
  rw [pair_eta] at predicate
  rw [predicate, DomainAuthority.truth_boolean]
  simp only [foreignMatch, linkEdge, List.all_cons, List.all_nil,
    qualify_link_label, qualify_document_label]
  change decide (pair.parts.1.parts.2.parts.1 = pair.parts.2.parts.2.parts.1) =
    (decide (DomainRelationalSource.Value.text (octets pair.parts.1.parts.2.parts.1) =
      .text (octets pair.parts.2.parts.2.parts.1)) && true)
  simp only [Bool.and_true, DomainRelationalSource.Value.text.injEq]
  congr 1
  exact propext ⟨fun h => congrArg octets h, octets_injective⟩

theorem joinCoherent (sizeModel) :
    JoinCoherent (interpretation sizeModel) links documents [linkEdge] linkEdge foreignPredicate where
  declared := by decide +kernel
  nonempty := by decide
  predicate := foreignPredicate_source sizeModel

/-- A Module-certified source client whose sizing obligation is scoped to
    decoded, source-valid projected rows. -/
def sourceClient (serializedSize : PureFunction Projection Scalar) (sizeModel)
    (sizing : ProjectedSizeExact serializedSize sizeModel) :=
  DomainRelationalSource.client (interpretation sizeModel) links (some documents)
    [linkEdge] linkQuery [] (linkPlan serializedSize) (coherent serializedSize sizeModel sizing)

def sourceJoinedRows (sizeModel : Checked Projection → Nat)
    (lhs : List (Checked Link)) (rhs : List (Checked Document)) :
    List (Checked PairRow) :=
  lhs.flatMap fun left =>
    (rhs.filter fun right => foreignMatch (interpretation sizeModel) links documents
      linkEdge (.pair left right)).map (Checked.pair left)

theorem join_source_linkage (sizeModel) (lhs : List (Checked Link)) (rhs : List (Checked Document)) :
    DomainRelational.joinModel foreignPredicate lhs rhs = sourceJoinedRows sizeModel lhs rhs :=
  join_linkage _ _ _ _ _ _ (joinCoherent sizeModel) lhs rhs

theorem sourceClient_law (serializedSize : PureFunction Projection Scalar) (sizeModel)
    (sizing : ProjectedSizeExact serializedSize sizeModel)
    (binding : Checked Binding) (rows : List (Checked PairRow)) :
    (sourceClient serializedSize sizeModel sizing).val.meaning (.pair binding (sequence rows)) =
      Library.optional (materializeModel (linkPlan serializedSize) binding rows) := by
  simpa only [Checked.parts_pair, sequenceValues_sequence] using
    (sourceClient serializedSize sizeModel sizing).property.2.2 (.pair binding (sequence rows))

/-- The existing executable join feeds exactly the source-certified materializer.
    No premise about join, sorting, aggregate, or admission is supplied. -/
theorem joined_source_client (serializedSize : PureFunction Projection Scalar) (sizeModel)
    (sizing : ProjectedSizeExact serializedSize sizeModel)
    (binding : Checked Binding) (lhs : List (Checked Link)) (rhs : List (Checked Document)) :
    (linkClient serializedSize).meaning (.pair binding (.pair (sequence lhs) (sequence rhs))) =
      (sourceClient serializedSize sizeModel sizing).val.meaning
        (.pair binding (sequence (sourceJoinedRows sizeModel lhs rhs))) := by
  rw [sourceClient_law, linkClient, DomainRelational.joinedMaterialize_spec,
    join_source_linkage sizeModel]

theorem joined_output_linkage (serializedSize : PureFunction Projection Scalar) (sizeModel)
    (sizing : ProjectedSizeExact serializedSize sizeModel)
    (binding : Checked Binding) (lhs : List (Checked Link)) (rhs : List (Checked Document))
    (content : Checked (Content Projection))
    (success : materializeModel (linkPlan serializedSize) binding
      (sourceJoinedRows sizeModel lhs rhs) = some content) :
    (sequenceValues ((DomainSnapshot.rows Projection Totals).meaning content)).map
      (fun output => (outputValue output).map fun (name, value) => (name, some value)) =
    (selected (linkPlan serializedSize) (sourceJoinedRows sizeModel lhs rhs)).map
      (projectionModel (interpretation sizeModel) links (some documents) linkQuery) :=
  output_linkage _ _ _ _ _ _ _ (coherent serializedSize sizeModel sizing)
    binding _ content success

theorem joined_provenance_linkage (serializedSize : PureFunction Projection Scalar) (sizeModel)
    (sizing : ProjectedSizeExact serializedSize sizeModel)
    (binding : Checked Binding) (lhs : List (Checked Link)) (rhs : List (Checked Document))
    (content : Checked (Content Projection))
    (success : materializeModel (linkPlan serializedSize) binding
      (sourceJoinedRows sizeModel lhs rhs) = some content) :
    sequenceValues ((DomainSnapshot.sources Projection Totals).meaning content) =
      (selected (linkPlan serializedSize) (sourceJoinedRows sizeModel lhs rhs)).flatMap
        (fun value => ((interpretation sizeModel).protectedSources value).map Checked.nat) :=
  provenance_linkage _ _ _ _ _ _ _ (coherent serializedSize sizeModel sizing)
    binding _ content success

/-- The sizing certificate is discharged by the independently defined model
    and the imported P0 size proof, not by postulating its operation's result. -/
theorem typedProjectedSizeExact :
    ProjectedSizeExact DomainRelationalJsonSize.typedClient.val
      DomainRelationalJsonSize.typedSizeModel := by
  intro value ingress valid
  have codec := projected_typedCodec value ingress valid
  rw [DomainRelationalJsonSize.typedClient.property.2 _ codec]
  apply FixedWord.ofNat_exact
  have bound := DomainRelationalJsonSize.typedSizeModel_bound _ codec
  omega

/-- Closed formal-model source client. Actual host serialization is related
    separately by HostJsonAgreement; it is not defined to be this model. -/
def typedSourceClient :=
  sourceClient DomainRelationalJsonSize.typedClient.val
    DomainRelationalJsonSize.typedSizeModel typedProjectedSizeExact

theorem typedSourceClient_law (binding : Checked Binding) (rows : List (Checked PairRow)) :
    typedSourceClient.val.meaning (.pair binding (sequence rows)) =
      Library.optional (materializeModel (linkPlan DomainRelationalJsonSize.typedClient.val)
        binding rows) :=
  sourceClient_law _ _ typedProjectedSizeExact binding rows

theorem typed_source_coherent :
    Coherent (interpretation DomainRelationalJsonSize.typedSizeModel) links
      (some documents) [linkEdge] linkQuery []
      (linkPlan DomainRelationalJsonSize.typedClient.val) :=
  coherent _ _ typedProjectedSizeExact

theorem joined_typed_source_client (binding : Checked Binding)
    (lhs : List (Checked Link)) (rhs : List (Checked Document)) :
    (linkClient DomainRelationalJsonSize.typedClient.val).meaning
        (.pair binding (.pair (sequence lhs) (sequence rhs))) =
      typedSourceClient.val.meaning (.pair binding
        (sequence (sourceJoinedRows DomainRelationalJsonSize.typedSizeModel lhs rhs))) :=
  joined_source_client _ _ typedProjectedSizeExact binding lhs rhs

theorem typed_host_json_refinement
    (hostJsonByteLength : List (String × DomainRelationalSource.Value) → Nat)
    (agreement : HostJsonAgreement hostJsonByteLength DomainRelationalJsonSize.typedSizeModel)
    (value : Checked PairRow) (ingress : RowIngress value) (valid : RowInvariant value) :
    FixedWord.value 64 (DomainRelationalJsonSize.typedClient.val.meaning (projection.meaning value)) =
      hostJsonByteLength
        ((interpretation DomainRelationalJsonSize.typedSizeModel).output (projection.meaning value)) :=
  host_json_refinement _ _ _ typedProjectedSizeExact agreement value ingress valid

theorem invalid_source_row_rejected (serializedSize : PureFunction Projection Scalar)
    (binding : Checked Binding) (rows : List (Checked PairRow)) (value : Checked PairRow)
    (member : value ∈ rows) (invalid : ¬ RowInvariant value) :
    materializeModel (linkPlan serializedSize) binding rows = none := by
  cases result : materializeModel (linkPlan serializedSize) binding rows with
  | none => rfl
  | some content =>
    have complete := materialize_complete (linkPlan serializedSize) binding rows content result
    have exactWindow : window (linkPlan serializedSize) rows =
        selected (linkPlan serializedSize) rows := by
      apply List.take_of_length_le
      have := complete.1
      omega
    have admitted : admit (linkPlan serializedSize) binding
        (selected (linkPlan serializedSize) rows) = some content := by
      simpa only [materializeModel, exactWindow] using result
    have validRows := (admit_success _ _ _ _ admitted).2.2.1
    have selectedMember : value ∈ selected (linkPlan serializedSize) rows :=
      (selected_membership _ _ _).mpr ⟨member, rfl⟩
    have valid := List.all_eq_true.mp validRows value selectedMember
    change DomainAuthority.truth (joinedValid.meaning value) = true at valid
    rw [joinedValid_source] at valid
    exact False.elim (invalid (of_decide_eq_true valid))

theorem typedSourceClient_rejects_invalid (binding : Checked Binding)
    (rows : List (Checked PairRow)) (value : Checked PairRow)
    (member : value ∈ rows) (invalid : ¬ RowInvariant value) :
    typedSourceClient.val.meaning (.pair binding (sequence rows)) = Library.optional none := by
  rw [typedSourceClient_law, invalid_source_row_rejected _ binding rows value member invalid]

/-- This includes the used = limit = 1000 counterexample, without changing the
    raw size operation outside its source-valid domain. -/
theorem excessive_limit_invalid (value : Checked PairRow)
    (over : 100 < value.parts.2.parts.2.parts.2.parts.1.parts.2.parts.2.parts.2.asNat) :
    ¬ RowInvariant value := by
  intro valid
  have bounded := valid.1.2.1
  omega

/-- These are full payloads, including non-ASCII UTF-8 and raw 0/255 bytes. -/
theorem first_detail_source : detailValue firstDetail =
    .record "Detail" [("label", .text [99, 97, 102, 195, 169, 32, 240, 159, 144, 136]),
      ("bytes", .bytes [0, 255]), ("used", .integer 2), ("limit", .integer 8)] := by decide +kernel

theorem second_detail_source : detailValue secondDetail =
    .record "Detail" [("label", .text [109, 111, 114, 101]),
      ("bytes", .bytes [0, 255]), ("used", .integer 2), ("limit", .integer 8)] := by decide +kernel

theorem first_source_projection : outputValue (projection.meaning (.pair firstLink firstDocument)) =
    [("a.id", .integer 11), ("a.payload", .bytes [1, 2]),
     ("b.detail", .record "Detail"
       [("label", .text [99, 97, 102, 195, 169, 32, 240, 159, 144, 136]),
        ("bytes", .bytes [0, 255]), ("used", .integer 2), ("limit", .integer 8)]),
     ("b.state", .variant "State" "Pending" none)] := by decide +kernel

theorem second_source_projection : outputValue (projection.meaning (.pair secondLink secondDocument)) =
    [("a.id", .integer 12), ("a.payload", .bytes [1, 2]),
     ("b.detail", .record "Detail"
       [("label", .text [109, 111, 114, 101]), ("bytes", .bytes [0, 255]),
        ("used", .integer 2), ("limit", .integer 8)]),
     ("b.state", .variant "State" "Ready" (some (.record "Detail"
       [("label", .text [109, 111, 114, 101]), ("bytes", .bytes [0, 255]),
        ("used", .integer 2), ("limit", .integer 8)])))] := by decide +kernel

theorem example_source_invariants : RowInvariant (.pair firstLink firstDocument) ∧
    RowInvariant (.pair secondLink secondDocument) := by decide +kernel

theorem first_detail_ingress : DetailIngress firstDetail :=
  ⟨⟨by decide +kernel, ⟨"café 🐈", rfl⟩⟩, by unfold DomainRelationalJsonSize.CanonicalBytes; decide +kernel⟩

theorem second_detail_ingress : DetailIngress secondDetail :=
  ⟨⟨by decide +kernel, ⟨"more", rfl⟩⟩, by unfold DomainRelationalJsonSize.CanonicalBytes; decide +kernel⟩

theorem example_source_ingress : RowIngress (.pair firstLink firstDocument) ∧
    RowIngress (.pair secondLink secondDocument) :=
  ⟨⟨by unfold DomainRelationalJsonSize.CanonicalBytes; decide +kernel, first_detail_ingress, True.intro⟩,
   ⟨by unfold DomainRelationalJsonSize.CanonicalBytes; decide +kernel, second_detail_ingress, second_detail_ingress⟩⟩

theorem example_projected_codecs :
    DomainRelationalJsonSize.TypedCodec (projection.meaning (.pair firstLink firstDocument)) ∧
    DomainRelationalJsonSize.TypedCodec (projection.meaning (.pair secondLink secondDocument)) :=
  ⟨projected_typedCodec _ example_source_ingress.1 example_source_invariants.1,
   projected_typedCodec _ example_source_ingress.2 example_source_invariants.2⟩

theorem example_source_byte_equations :
    FixedWord.value 64 (DomainRelationalJsonSize.typedClient.val.meaning
      (projection.meaning (.pair firstLink firstDocument))) = 127 ∧
    FixedWord.value 64 (DomainRelationalJsonSize.typedClient.val.meaning
      (projection.meaning (.pair secondLink secondDocument))) = 178 :=
  ⟨(typedProjectedSizeExact _ example_source_ingress.1 example_source_invariants.1).trans
      DomainRelationalJsonSize.unicode_pending_size,
   (typedProjectedSizeExact _ example_source_ingress.2 example_source_invariants.2).trans
      DomainRelationalJsonSize.ready_size⟩

end Ral.DomainRelationalSourceExamples
