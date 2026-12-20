import Ral.EvolutionRecords
import Ral.RetentionRecords
import Ral.LibraryRunner

namespace Ral.EvolutionFixture
open PureTerm Library SnapshotData EvolutionData

set_option backward.isDefEq.respectTransparency.types false

/-- Identities contain complete values, never digests. A schema object is encoded
    by four length-prefixed strings (kind/name/owner/DDL), in name order. The
    external adapter must obtain the complete object set under its writer lock. -/
def text (s : String) : Checked Identity := sequence (s.toList.map (fun c => Checked.nat c.toNat))
def frame (s : String) : List Nat := s.length :: s.toList.map Char.toNat
def object (name ddl : String) : List Nat :=
  frame "table" ++ frame name ++ frame name ++ frame ddl

def scalarSql (name : String) (maximum : Nat) : String :=
  ", \"" ++ name ++ "\" INTEGER NOT NULL CHECK (typeof(\"" ++ name ++
    "\") = 'integer' AND \"" ++ name ++ "\" >= 0 AND \"" ++ name ++
    "\" <= " ++ toString maximum ++ ")"
def recordsSql (old : Bool) : String :=
  "CREATE TABLE \"Records\" (\"id\" INTEGER PRIMARY KEY CHECK (\"id\" >= 0)" ++
    scalarSql "owner_id" 1000000 ++ scalarSql "units" 1000000 ++
    scalarSql (if old then "expires_absolute" else "expires_at") 4102444800 ++
    scalarSql (if old then "hold_flag" else "legal_hold") 1 ++ scalarSql "status" 1 ++ ")"
def operationsSql : String :=
  "CREATE TABLE \"ral_internal_operations\" (\"key\" TEXT PRIMARY KEY CHECK (typeof(\"key\") = 'text' AND length(CAST(\"key\" AS BLOB)) BETWEEN 1 AND 128), \"table_name\" TEXT NOT NULL CHECK (typeof(\"table_name\") = 'text'), \"row_id\" INTEGER NOT NULL CHECK (typeof(\"row_id\") = 'integer' AND \"row_id\" >= 0), \"transition_name\" TEXT NOT NULL CHECK (typeof(\"transition_name\") = 'text'), \"params\" BLOB NOT NULL CHECK (typeof(\"params\") = 'blob'), \"output\" TEXT NOT NULL CHECK (typeof(\"output\") = 'text')) WITHOUT ROWID"
def migrationsSql : String :=
  "CREATE TABLE \"ral_internal_migrations\" (\"table_name\" TEXT PRIMARY KEY, \"signature\" TEXT NOT NULL, \"phase\" INTEGER NOT NULL CHECK (\"phase\" IN (0, 1)), \"cursor\" INTEGER NOT NULL) WITHOUT ROWID"
def backfillSql : String :=
  "CREATE TABLE \"ral_internal_backfill\" (\"table_name\" TEXT NOT NULL, \"id\" INTEGER NOT NULL, \"old\" BLOB NOT NULL, \"new\" BLOB NOT NULL, PRIMARY KEY (\"table_name\", \"id\")) WITHOUT ROWID"
def tombstonesSql : String :=
  "CREATE TABLE \"ral_internal_retained_ids\" (\"table_name\" TEXT NOT NULL, \"id\" INTEGER NOT NULL, PRIMARY KEY (\"table_name\", \"id\")) WITHOUT ROWID"
def legacyOutboxSql : String :=
  "CREATE TABLE \"ral_internal_outbox\" (\"event_id\" TEXT PRIMARY KEY CHECK (typeof(\"event_id\") = 'text' AND length(CAST(\"event_id\" AS BLOB)) BETWEEN 1 AND 128), \"payload\" TEXT NOT NULL CHECK (typeof(\"payload\") = 'text'), \"delivered\" INTEGER NOT NULL CHECK (\"delivered\" IN (0, 1))) WITHOUT ROWID"
def currentOutboxSql : String :=
  "CREATE TABLE \"ral_internal_outbox\" (\"event_id\" TEXT PRIMARY KEY CHECK (typeof(\"event_id\") = 'text' AND length(CAST(\"event_id\" AS BLOB)) BETWEEN 1 AND 128), \"payload\" TEXT NOT NULL CHECK (typeof(\"payload\") = 'text'), \"delivered\" INTEGER NOT NULL CHECK (\"delivered\" IN (0, 1)), \"producer_subject\" INTEGER NOT NULL CHECK (\"producer_subject\" >= -1), \"producer_tenant\" INTEGER NOT NULL CHECK (\"producer_tenant\" >= -1), \"source_rows\" TEXT NOT NULL CHECK (length(\"source_rows\") > 0)) WITHOUT ROWID"
def identity (values : List Nat) : Checked Identity := sequence (values.map Checked.nat)
def schema (old metadata : Bool) : Checked Identity := identity (
  object "Records" (recordsSql old) ++
  (if metadata then object "ral_internal_backfill" backfillSql ++
    object "ral_internal_migrations" migrationsSql else []) ++
  object "ral_internal_operations" operationsSql ++
  (if metadata then object "ral_internal_retained_ids" tombstonesSql else []))
/-- Complete source declaration semantics, including the keyed signature and
    named enum mapping. This is a lossless source binding, NOT an assertion that
    an arbitrary caller's string authenticates the deployed SQLite program. -/
def declaration : String :=
  "Records;Units=Int[0,1000000];SubjectId=Int[0,1000000];UnixSecond=Int[0,4102444800];LegacyStatus={Active,Archived};Status={Archived,Active};previous_owner=owner_id;owner=owner_id;previous_tenant=None;tenant=None;previous_version=0;target_version=0;previous_policies=[];policies=[];previous_unique=[];unique=[];previous_index=[];index=[];previous_fk=[];fk=[];map={owner_id:owner_id,units:units,expires_absolute:expires_at,hold_flag:legal_hold,status:{Active:Active,Archived:Archived}};keyed=take(q:Units){require active:status=Active;require enough:units>=q;set units=units-q};retention={expires_at,legal_hold}"
def signature : Checked Identity := identity (frame declaration ++ frame (recordsSql true) ++ frame (recordsSql false))

private def eq (e : Equality b) (f g : PureFunction a b) : PureFunction a .boolean :=
  (fork f g).compose e.compare
private theorem eq_spec (e : Equality b) (f g : PureFunction a b) (x : Checked a) :
    (eq e f g).meaning x = boolean (decide (f.meaning x = g.meaning x)) := by
  simp only [eq, PureFunction.compose_meaning, fork_spec, e.correct]
private def pairEquality {left right : Ty} (a : Equality left) (b : Equality right) :
    Equality (.product left right) where
  compare := conjunction
    (eq a ((fst _ _).compose (fst _ _)) ((snd _ _).compose (fst _ _)))
    (eq b ((fst _ _).compose (snd _ _)) ((snd _ _).compose (snd _ _)))
  correct x y := by
    simp only [conjunction_spec, eq_spec, PureFunction.compose_meaning, fst_spec, snd_spec,
      Checked.parts_pair, DomainAuthority.truth_boolean]
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨a, b⟩
      rw [← pair_eta x, ← pair_eta y, a, b]
    · intro h; subst y
      exact ⟨rfl, rfl⟩
private theorem cursorCases (c : Checked Cursor) :
    c = Checked.left Checked.unit ∨ ∃ n, c = Checked.right n := by
  obtain ⟨raw, typed⟩ := c
  cases typed with
  | left h => cases h; exact .inl rfl
  | right h => exact .inr ⟨⟨_, h⟩, rfl⟩
private def cursorEquality : Equality Cursor where
  compare := (cases (first (ref .zero))
    (cases (second (ref (.successor .zero))) (literal (boolean true)) (literal (boolean false)))
    (cases (second (ref (.successor .zero))) (literal (boolean false))
      (call BinaryNatural.equality.compare (pair (ref (.successor .zero)) (ref .zero))))).toFunction
  correct x y := by
    rcases cursorCases x with hx | ⟨a, hx⟩ <;>
      rcases cursorCases y with hy | ⟨b, hy⟩ <;> subst x <;> subst y
    · rfl
    · rfl
    · rfl
    · dsimp only [Cursor, Ty.option]
      simp only [toFunction_meaning, cases_value, first_value, second_value, ref_value,
        Environment.cons, Checked.parts_pair, Checked.branch_right, call_value, pair_value]
      rw [BinaryNatural.equality.correct]
      have h : (Checked.right a : Checked Cursor) = Checked.right b ↔ a = b := by
        constructor
        · intro same
          have branches := congrArg Checked.branch same
          simpa only [Checked.branch_right, Sum.inr.injEq] using branches
        · intro same; cases same; rfl
      simp only [h]
private def metadataEquality : Equality Metadata :=
  pairEquality BinaryNatural.equality (pairEquality (sequenceEquality natEquality)
    (pairEquality BinaryNatural.equality cursorEquality))

/-- Full immutable key/result bytes are retained in the final Identity. The
    signed decoded parameter vector must come from those exact bytes; decoding
    and completeness are adapter premises, not authoritative wire flags. -/
abbrev Key := Ty.product Identity (.product Identity (.product (.list RetentionData.Signed) Identity))
abbrev Context := Ty.product (.product Metadata (.list Metadata)) (.list Key)
def keyValid (k : Checked Key) : Bool :=
  decide (k.parts.1 = text "Records") && (decide (k.parts.2.parts.1 = text "take") &&
    match sequenceValues k.parts.2.parts.2.parts.1 with
    | [q] => RetentionRecords.bounded 1000000 q
    | _ => false)
private def argumentCheck : PureFunction (.list RetentionData.Signed) .boolean :=
  (cases (unroll (ref .zero)) (literal (boolean false))
    (cases (unroll (second (ref .zero)))
      (call (RetentionRecords.boundCode 1000000) (first (ref (.successor .zero))))
      (literal (boolean false)))).toFunction
private theorem argumentCheck_spec (xs : List (Checked RetentionData.Signed)) :
    argumentCheck.meaning (sequence xs) = boolean (match xs with
      | [q] => RetentionRecords.bounded 1000000 q | _ => false) := by
  cases xs with
  | nil => rfl
  | cons q tail =>
    cases tail with
    | nil => exact RetentionRecords.boundCode_spec 1000000 q
    | cons _ _ => rfl

def keyCheck : PureFunction Key .boolean :=
  conjunction (eq (sequenceEquality natEquality) (fst _ _) (constant (text "Records")))
    (conjunction (eq (sequenceEquality natEquality) ((snd _ _).compose (fst _ _)) (constant (text "take")))
      (((snd _ _).compose ((snd _ _).compose (fst _ _))).compose argumentCheck))
theorem keyCheck_spec (k : Checked Key) : keyCheck.meaning k = boolean (keyValid k) := by
  simp only [keyCheck, conjunction_spec, eq_spec, PureFunction.compose_meaning,
    fst_spec, snd_spec, constant_spec, DomainAuthority.truth_boolean]
  have arguments := argumentCheck_spec (sequenceValues k.parts.2.parts.2.parts.1)
  rw [sequence_sequenceValues] at arguments
  rw [arguments, DomainAuthority.truth_boolean]
  rfl
private def allKeys : PureFunction (.list Key) .boolean :=
  (fork (constant Checked.unit) (PureFunction.identity _)).compose
    (RetentionData.allWith ((snd _ _).compose keyCheck))
private theorem identity_spec (x : Checked a) : (PureFunction.identity a).meaning x = x := rfl
private theorem allKeys_spec (xs : Checked (.list Key)) :
    allKeys.meaning xs = boolean ((sequenceValues xs).all keyValid) := by
  have h : ∀ (c : Checked Ty.unit) k,
      (((snd _ _).compose keyCheck)).meaning (.pair c k) = boolean (keyValid k) := by
    intro c k; simp only [PureFunction.compose_meaning, snd_spec, Checked.parts_pair, keyCheck_spec]
  simp only [allKeys, PureFunction.compose_meaning, fork_spec, constant_spec,
    identity_spec,
    RetentionData.allWith_spec ((snd _ _).compose keyCheck) (fun _ k => keyValid k) h,
    Checked.parts_pair]

/-- Catalog coherence includes exact cardinality and full metadata, cursor
    included. The checked metadata is inserted by bindContext from the SAME
    top-level input, never independently supplied as a purported authority. -/
def catalogValid (ctx : Checked Context) : Bool :=
  let m := ctx.parts.1.parts.1
  decide (ctx.parts.1.parts.2 = sequence (if presence m = 0 then [] else [m]))
private def expectedCatalog : PureFunction Metadata (.list Metadata) :=
  choose (eq BinaryNatural.equality (fst _ _) (constant BinaryNatural.zero))
    (constant (sequence []))
    ((roll (right (pair (ref .zero) (literal (sequence []))))).toFunction)
private theorem expectedCatalog_spec (m : Checked Metadata) :
    expectedCatalog.meaning m = sequence (if presence m = 0 then [] else [m]) := by
  simp only [expectedCatalog, choose_spec, eq_spec, fst_spec, constant_spec,
    DomainAuthority.truth_boolean, decide_eq_true_eq]
  have h : m.parts.1 = BinaryNatural.zero ↔ presence m = 0 := by
    constructor
    · intro h; simp only [presence, h, BinaryNatural.value_zero]
    · intro h; apply BinaryNatural.value_injective; simpa only [presence, BinaryNatural.value_zero] using h
  simp only [h]
  split <;> rfl

def catalogCheck : PureFunction Context .boolean :=
  eq (sequenceEquality metadataEquality) ((fst _ _).compose (snd _ _))
    (((fst _ _).compose (fst _ _)).compose expectedCatalog)
theorem catalogCheck_spec (ctx : Checked Context) : catalogCheck.meaning ctx = boolean (catalogValid ctx) := by
  simp only [catalogCheck, eq_spec, PureFunction.compose_meaning, fst_spec, snd_spec, expectedCatalog_spec]
  rfl

def contextPolicy : EvolutionRecords.ContextPolicy Context where
  signature := signature
  initialSchema := schema true false
  activeSchema := schema true true
  currentSchema := schema false true
  keysOK ctx := (sequenceValues ctx.parts.2).all keyValid
  keysCheck := (snd _ _).compose allKeys
  keys_correct ctx := by simp only [PureFunction.compose_meaning, snd_spec, allKeys_spec]
  catalogOK := catalogValid
  catalogCheck := catalogCheck
  catalog_correct := catalogCheck_spec

abbrev RawContext := Ty.product (.list Metadata) (.list Key)
abbrev RawInput := Input EvolutionRecords.Payload EvolutionRecords.Payload RawContext
abbrev BoundInput := Input EvolutionRecords.Payload EvolutionRecords.Payload Context
private def inputMetadata : PureFunction RawInput Metadata :=
  (first (second (second (ref .zero)))).toFunction
private def inputContext : PureFunction RawInput RawContext :=
  (first (second (second (second (second (ref .zero)))))).toFunction
private def inputRows : PureFunction RawInput
    (.product (.list (Row EvolutionRecords.Payload))
      (.list (Stage EvolutionRecords.Payload EvolutionRecords.Payload))) :=
  (first (second (second (second (ref .zero))))).toFunction
private def inputBox : PureFunction RawInput Outbox :=
  (second (second (second (second (second (ref .zero)))))).toFunction
/-- Rebuild only the context; all supplied data including historical bytes is
    retained. The expected singleton metadata comes from the outer input. -/
def bindContext : PureFunction RawInput BoundInput :=
  fork (fst _ _) (fork ((snd _ _).compose (fst _ _))
    (fork inputMetadata (fork inputRows
      (fork (fork (fork inputMetadata (inputContext.compose (fst _ _)))
        (inputContext.compose (snd _ _))) inputBox))))

theorem bindContext_metadata (x : Checked RawInput) :
    metadata (bindContext.meaning x) = metadata x := rfl
theorem bindContext_catalog (x : Checked RawInput) :
    (durable (bindContext.meaning x)).parts.1 =
      .pair (metadata x) (durable x).parts.1 := rfl
theorem bindContext_keys (x : Checked RawInput) :
    (durable (bindContext.meaning x)).parts.2 = (durable x).parts.2 := rfl

/-- The Records source declares no outbox. A supplied legacy/current event store
    cannot be smuggled into this source's catalog under its no-outbox schema. -/
def absentOutbox : Checked Outbox := .pair BinaryNatural.zero (sequence [])
private def outboxEquality : Equality Outbox :=
  pairEquality BinaryNatural.equality (sequenceEquality (sequenceEquality natEquality))
def prepareRecords (x : Checked RawInput) : Checked (Result EvolutionRecords.Payload EvolutionRecords.Payload Context) :=
  if outbox x = absentOutbox then
    EvolutionData.prepare (EvolutionRecords.policy contextPolicy) (bindContext.meaning x)
  else .left (.nat 2)
def constructor : PureFunction RawInput (Result EvolutionRecords.Payload EvolutionRecords.Payload Context) :=
  choose (eq outboxEquality inputBox (constant absentOutbox))
    (bindContext.compose (EvolutionRecords.client contextPolicy)) (constant (.left (.nat 2)))
theorem constructor_spec (x : Checked RawInput) : constructor.meaning x = prepareRecords x := by
  rw [constructor, choose_spec, eq_spec, constant_spec, DomainAuthority.truth_boolean]
  rw [PureFunction.compose_meaning, EvolutionRecords.client_spec, constant_spec]
  change (if decide (outbox x = absentOutbox) then
    EvolutionData.prepare (EvolutionRecords.policy contextPolicy) (bindContext.meaning x)
    else .left (.nat 2)) = prepareRecords x
  simp only [decide_eq_true_eq, prepareRecords]
def definition : Module.Definition (PureFunction RawInput (Result EvolutionRecords.Payload EvolutionRecords.Payload Context)) :=
  ⟨⟨"evolution.records.complete-context", 1⟩, constructor⟩
def specification : Module.Specification (PureFunction RawInput (Result EvolutionRecords.Payload EvolutionRecords.Payload Context)) :=
  ⟨⟨"evolution.records.prepare", 1⟩, fun f => ∀ x, f.meaning x = prepareRecords x⟩
theorem certificate : Module.Certificate True specification definition :=
  ⟨fun _ => constructor_spec⟩
def client := (Module.importDefinition definition specification certificate True.intro).val
theorem client_spec (x : Checked RawInput) : client.meaning x = prepareRecords x :=
  Module.import_sound definition specification certificate True.intro x

/-- Separate outbox-only fixture; Records has a table evolution and MUST NOT
    use this policy. Schema identities include the entire outbox DDL. -/
def outboxPolicy (declared noTables : Bool) : OutboxPolicy where
  declared := declared
  noTableEvolution := noTables
  legacySchema := identity (object "ral_internal_outbox" legacyOutboxSql)
  currentSchema := identity (object "ral_internal_outbox" currentOutboxSql)
  version := BinaryNatural.zero

end Ral.EvolutionFixture

namespace Ral.EvolutionCli
open LibraryCli EvolutionFixture

def select (name : String) : Except String Program :=
  match name with
  | "prepare" => LibraryCli.prepare client
  | "validate" => LibraryCli.prepare EvolutionRecords.validatorClient
  | "map" => LibraryCli.prepare EvolutionRecords.mapperClient
  | "checkedId" => LibraryCli.prepare DomainEvolution.checkedId
  | "completed" => LibraryCli.prepare (DomainEvolution.completedClient (stage := EvolutionData.Stage EvolutionRecords.Payload EvolutionRecords.Payload)
      (schema false true) Library.BinaryNatural.zero [signature])
  | "completedTwo" => LibraryCli.prepare (DomainEvolution.completedClient (stage := Ty.unit)
      (text "generic-two-table-complete-schema") Library.BinaryNatural.zero [signature, text "second-table-full-declaration"])
  | "install" => LibraryCli.prepare (DomainEvolution.installCatalog [signature] false)
  | "installCompleted" => LibraryCli.prepare (DomainEvolution.installCatalog [signature] true)
  | "installTwo" => LibraryCli.prepare (DomainEvolution.installCatalog [signature, text "second-table-full-declaration"] false)
  | "outbox" => LibraryCli.prepare (DomainEvolution.outboxClient (outboxPolicy true true))
  | "outboxWithTables" => LibraryCli.prepare (DomainEvolution.outboxClient (outboxPolicy true false))
  | "outboxUndeclared" => LibraryCli.prepare (DomainEvolution.outboxClient (outboxPolicy false true))
  | "resolve" => LibraryCli.prepare DomainEvolution.resolve
  | _ => .error "unknown evolution acceptance client"
end Ral.EvolutionCli

def main (args : List String) : IO UInt32 := do
  try
    let result ← match args with
      | ["--emit", name] => pure (do
        Ral.LibraryCli.emit (← Ral.EvolutionCli.select name))
      | ["--cost", name, worldPath] => do
        let world ← IO.FS.readFile worldPath
        pure (do
          let input ← Ral.Surface.Cli.inputOf (← Lean.Json.parse world)
          Ral.LibraryCli.costs (← Ral.EvolutionCli.select name) input)
      | ["--batch", name, worldPath, budgetsPath] => do
        let world ← IO.FS.readFile worldPath
        let budgets ← IO.FS.readFile budgetsPath
        pure (do
          let input ← Ral.Surface.Cli.inputOf (← Lean.Json.parse world)
          Ral.LibraryCli.batch (← Ral.EvolutionCli.select name) input (← Lean.Json.parse budgets))
      | [name, worldPath, stepsText, cellsText] => do
        let world ← IO.FS.readFile worldPath
        pure (do
          let some steps := stepsText.toNat? | .error "invalid step budget"
          let some cells := cellsText.toNat? | .error "invalid cell budget"
          let input ← Ral.Surface.Cli.inputOf (← Lean.Json.parse world)
          Ral.LibraryCli.run (← Ral.EvolutionCli.select name) input steps cells)
      | _ => pure (.error "usage: --emit CLIENT | --cost CLIENT WORLD | --batch CLIENT WORLD BUDGETS | CLIENT WORLD STEPS CELLS")
    match result with
    | .ok value => IO.println value.compress; return 0
    | .error reason =>
      IO.println ((Lean.Json.mkObj [("status", .str "adapter_error"), ("reason", .str reason)]).compress)
      return 1
  catch error =>
    IO.eprintln error.toString
    return 2
