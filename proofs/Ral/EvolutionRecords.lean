import Ral.DomainEvolution

namespace Ral.EvolutionRecords

open PureTerm Library SnapshotData EvolutionData

/-- Exact scalar field order of examples/evolution.ral. The source names are
    owner_id, units, expires_absolute, hold_flag, LegacyStatus; the target names
    are owner_id, units, expires_at, legal_hold, Status. Signed ingress must reject
    negatives before this representation is admitted (DomainEvolution.checkedId).
    This module is the source-specific row component, not a SQLite adapter. -/
abbrev Payload := Ty.product Number (.product Number (.product Number (.product Number Number)))

def owner (r : Checked Payload) := r.parts.1
def units (r : Checked Payload) := r.parts.2.parts.1
def expiry (r : Checked Payload) := r.parts.2.parts.2.parts.1
def hold (r : Checked Payload) := r.parts.2.parts.2.parts.2.parts.1
def status (r : Checked Payload) := r.parts.2.parts.2.parts.2.parts.2

def row (owner units expiry hold status : Checked Number) : Checked Payload :=
  .pair owner (.pair units (.pair expiry (.pair hold status)))

/-- Both enums have exactly two cases, but their case-name/ordinal functions
    differ. Reordering therefore is an explicit source map, not numeric copying. -/
def convert (r : Checked Payload) : Checked Payload :=
  row (owner r) (units r) (expiry r) (hold r)
    (BinaryNatural.encode (if BinaryNatural.value (status r) = 0 then 1 else 0))

def valid (r : Checked Payload) : Bool :=
  decide (BinaryNatural.value (owner r) ≤ 1000000) &&
    (decide (BinaryNatural.value (units r) ≤ 1000000) &&
      (decide (BinaryNatural.value (expiry r) ≤ 4102444800) &&
        (decide (BinaryNatural.value (hold r) ≤ 1) && decide (BinaryNatural.value (status r) ≤ 1))))

private def ownerCode : PureFunction Payload Number := fst _ _
private def unitsCode : PureFunction Payload Number := (first (second (ref .zero))).toFunction
private def expiryCode : PureFunction Payload Number := (first (second (second (ref .zero)))).toFunction
private def holdCode : PureFunction Payload Number := (first (second (second (second (ref .zero))))).toFunction
private def statusCode : PureFunction Payload Number := (second (second (second (second (ref .zero))))).toFunction

private def mappedStatus : PureFunction Number Number :=
  choose ((fork (PureFunction.identity _) (constant BinaryNatural.zero)).compose BinaryNatural.equal)
    (constant (BinaryNatural.encode 1)) (constant BinaryNatural.zero)
private theorem mappedStatus_spec (n : Checked Number) :
    mappedStatus.meaning n = BinaryNatural.encode (if BinaryNatural.value n = 0 then 1 else 0) := by
  simp only [mappedStatus, choose_spec, PureFunction.compose_meaning, fork_spec,
    constant_spec, BinaryNatural.equal_values, BinaryNatural.value_zero, DomainAuthority.truth_boolean]
  change (if decide (BinaryNatural.value n = 0) then BinaryNatural.encode 1 else BinaryNatural.zero) = _
  by_cases h : BinaryNatural.value n = 0 <;> simp only [h, decide_true, decide_false, ↓reduceIte] <;> rfl

def mapper : PureFunction Payload Payload :=
  fork ownerCode (fork unitsCode (fork expiryCode (fork holdCode (statusCode.compose mappedStatus))))
theorem mapper_spec (r : Checked Payload) : mapper.meaning r = convert r := by
  simp only [mapper, fork_spec, PureFunction.compose_meaning, mappedStatus_spec]
  rfl

private def bounded (field : PureFunction Payload Number) (upper : Nat) : PureFunction Payload .boolean :=
  (fork field (constant (BinaryNatural.encode upper))).compose BinaryNatural.lessEqual
private theorem bounded_spec (field : PureFunction Payload Number) (upper : Nat) (r : Checked Payload) :
    (bounded field upper).meaning r = boolean (decide (BinaryNatural.value (field.meaning r) ≤ upper)) := by
  simp only [bounded, PureFunction.compose_meaning, fork_spec, constant_spec,
    BinaryNatural.lessEqual_checked, BinaryNatural.value_encode]

def validator : PureFunction Payload .boolean :=
  conjunction (bounded ownerCode 1000000)
    (conjunction (bounded unitsCode 1000000)
      (conjunction (bounded expiryCode 4102444800)
        (conjunction (bounded holdCode 1) (bounded statusCode 1))))
theorem validator_spec (r : Checked Payload) : validator.meaning r = boolean (valid r) := by
  simp only [validator, conjunction_spec, bounded_spec, DomainAuthority.truth_boolean]
  rfl

theorem owner_preserved (r : Checked Payload) : owner (convert r) = owner r := rfl
theorem units_preserved (r : Checked Payload) : units (convert r) = units r := rfl
theorem expiry_preserved (r : Checked Payload) : expiry (convert r) = expiry r := rfl
theorem hold_preserved (r : Checked Payload) : hold (convert r) = hold r := rfl

theorem named_status_preserved (o u e h : Checked Number) (name : DomainEvolution.RecordsCase) :
    status (convert (row o u e h (BinaryNatural.encode (DomainEvolution.oldRecordsOrdinal name)))) =
      BinaryNatural.encode (DomainEvolution.newRecordsOrdinal name) := by
  cases name <;>
    simp [convert, status, row, DomainEvolution.oldRecordsOrdinal,
      DomainEvolution.newRecordsOrdinal, Checked.parts_pair, BinaryNatural.value_encode]

theorem conversion_valid (r : Checked Payload) (accepted : valid r = true) : valid (convert r) = true := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at accepted ⊢
  refine ⟨accepted.1, accepted.2.1, accepted.2.2.1, accepted.2.2.2.1, ?_⟩
  change BinaryNatural.value (BinaryNatural.encode (if BinaryNatural.value (status r) = 0 then 1 else 0)) ≤ 1
  rw [BinaryNatural.value_encode]
  split <;> omega

def mapperDefinition : Module.Definition (PureFunction Payload Payload) :=
  ⟨⟨"evolution.records.named-row-map", 1⟩, mapper⟩
def mapperSpecification : Module.Specification (PureFunction Payload Payload) :=
  ⟨⟨"evolution.records.source-conversion", 1⟩, fun f => ∀ r, f.meaning r = convert r⟩
theorem mapperCertificate : Module.Certificate True mapperSpecification mapperDefinition := ⟨fun _ => mapper_spec⟩
def mapperClient : PureFunction Payload Payload :=
  (Module.importDefinition mapperDefinition mapperSpecification mapperCertificate True.intro).val
theorem mapperClient_spec (r : Checked Payload) : mapperClient.meaning r = convert r :=
  Module.import_sound mapperDefinition mapperSpecification mapperCertificate True.intro r

def validatorDefinition : Module.Definition (PureFunction Payload .boolean) :=
  ⟨⟨"evolution.records.validate", 1⟩, validator⟩
def validatorSpecification : Module.Specification (PureFunction Payload .boolean) :=
  ⟨⟨"evolution.records.exact-field-bounds", 1⟩, fun f => ∀ r, f.meaning r = boolean (valid r)⟩
theorem validatorCertificate : Module.Certificate True validatorSpecification validatorDefinition := ⟨fun _ => validator_spec⟩
def validatorClient : PureFunction Payload .boolean :=
  (Module.importDefinition validatorDefinition validatorSpecification validatorCertificate True.intro).val
theorem validatorClient_spec (r : Checked Payload) : validatorClient.meaning r = boolean (valid r) :=
  Module.import_sound validatorDefinition validatorSpecification validatorCertificate True.intro r

/-- Instantiate the generic engine without changing any primitive or whitelisting
    this table's name. The remaining context obligations are source-specific
    catalog and old keyed-argument checks, not caller-supplied Boolean authority.
    The Records declaration has no UNIQUE/FK constraints beyond its row ID;
    the generic engine checks ID uniqueness independently at cutover. -/
structure ContextPolicy (context : Ty) where
  signature : Checked Identity
  initialSchema : Checked Identity
  activeSchema : Checked Identity
  currentSchema : Checked Identity
  keysOK : Checked context → Bool
  keysCheck : PureFunction context .boolean
  keys_correct : ∀ ctx, keysCheck.meaning ctx = boolean (keysOK ctx)
  catalogOK : Checked context → Bool
  catalogCheck : PureFunction context .boolean
  catalog_correct : ∀ ctx, catalogCheck.meaning ctx = boolean (catalogOK ctx)

private def pairEquality {left right : Ty} (a : Equality left) (b : Equality right) :
    Equality (.product left right) where
  compare := conjunction
    ((fork ((fst _ _).compose (fst _ _)) ((snd _ _).compose (fst _ _))).compose a.compare)
    ((fork ((fst _ _).compose (snd _ _)) ((snd _ _).compose (snd _ _))).compose b.compare)
  correct x y := by
    simp only [conjunction_spec, PureFunction.compose_meaning, fork_spec, fst_spec, snd_spec,
      Checked.parts_pair, a.correct, b.correct, DomainAuthority.truth_boolean]
    change boolean (decide (x.parts.1 = y.parts.1) && decide (x.parts.2 = y.parts.2)) =
      boolean (decide (x = y))
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨left, right⟩
      rw [← pair_eta x, ← pair_eta y, left, right]
    · intro same; subst y; exact ⟨rfl, rfl⟩

def payloadEquality : Equality Payload :=
  pairEquality BinaryNatural.equality (pairEquality BinaryNatural.equality
    (pairEquality BinaryNatural.equality (pairEquality BinaryNatural.equality BinaryNatural.equality)))

def policy (ctx : ContextPolicy context) : EvolutionData.Policy Payload Payload context where
  signature := ctx.signature
  initialSchema := ctx.initialSchema
  activeSchema := ctx.activeSchema
  cutoverSchema := ctx.currentSchema
  finishedSchema := ctx.currentSchema
  previousVersion := BinaryNatural.zero
  targetVersion := BinaryNatural.zero
  lastTable := true
  oldEquality := payloadEquality
  newEquality := payloadEquality
  convert := convert
  mapper := mapperClient
  mapper_correct := mapperClient_spec
  sourceOK := valid
  sourceCheck := validatorClient
  source_correct := validatorClient_spec
  targetOK := valid
  targetCheck := validatorClient
  target_correct := validatorClient_spec
  keysOK := ctx.keysOK
  keysCheck := ctx.keysCheck
  keys_correct := ctx.keys_correct
  catalogOK := ctx.catalogOK
  catalogCheck := ctx.catalogCheck
  catalog_correct := ctx.catalog_correct
  constraints := fun _ _ => true
  constraintCheck := constant (boolean true)
  constraint_correct := by intros; rfl

def client (ctx : ContextPolicy context) : PureFunction (Input Payload Payload context) (Result Payload Payload context) :=
  DomainEvolution.client (policy ctx)
theorem client_spec (ctx : ContextPolicy context) (x : Checked (Input Payload Payload context)) :
    (client ctx).meaning x = prepare (policy ctx) x := DomainEvolution.client_spec _ _

end Ral.EvolutionRecords
