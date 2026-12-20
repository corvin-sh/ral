import Ral.DomainRetention

namespace Ral.EvolutionData

open PureTerm Library SnapshotData

abbrev Number := BinaryNatural.type
abbrev Identity := RetentionData.Identity
/-- None is exactly the initial SQL cursor -1, not truncated zero. -/
abbrev Cursor := Ty.option Number
abbrev Row (payload : Ty) := Ty.product Number payload
abbrev Stage (old new : Ty) := Ty.product Number (.product old new)
/-- Presence (0 absent, 1 present), signature, phase, cursor. Invalid presence and
    phase values remain representable and are rejected, not coerced. -/
abbrev Metadata := Ty.product Number (.product Identity (.product Number Cursor))
abbrev Header := Ty.product Identity Number
abbrev History := Ty.product Identity Identity
/-- 0 absent, 1 exact legacy ABI, 2 exact current ABI; complete event encodings. -/
abbrev Outbox := Ty.product Number (.list Identity)
abbrev Input (old new context : Ty) := Ty.product Header (.product History
  (.product Metadata (.product (.product (.list (Row old)) (.list (Stage old new)))
    (.product context Outbox))))
/-- Action, replacement metadata, staged inserts/upserts, staged deletions,
    cutover rows, replacement schema/version, unchanged durable context, outbox.
    Actions: 0 initialize, 1 backfill, 2 prune, 3 refresh, 4 cutover,
    5 table already completed, 6 outbox-only replacement.
    This is ONE atomic proposal, not an acknowledgement of a database commit. -/
abbrev Proposal (old new context : Ty) := Ty.product .nat (.product Metadata
  (.product (.list (Stage old new)) (.product (.list Number)
    (.product (.list (Row new)) (.product Header (.product context Outbox))))))
abbrev Result (old new context : Ty) := Ty.sum .nat (Proposal old new context)

/-- Source-time policy, never an authoritative wire Boolean. The concrete source
    instantiation proves the map (including enum CASE NAMES, owner and tenant),
    source/target bounds, old keyed transition names/arity/scalar bounds and refusal
    of unattested keyed enum arguments. Context includes unchanged operation keys,
    argument bytes, historical result bytes and all referenced tables. catalogOK
    checks the COMPLETE metadata vector in source order, including signatures,
    phases, exact mixed-schema object set and preceding completed tables; schemas
    below encode exact object type/name/owner/DDL and optional history-table DDL.
    constraints checks target UNIQUE and all database FK constraints on proposed
    rows plus context. These obligations cannot be discharged by a supplied Bool.
    Neither these proofs nor byte equality prove that SQLite supplied a complete
    snapshot: snapshot completeness, writer lock, decoding and atomic commit are
    separately stated external refinement obligations. -/
structure Policy (old new context : Ty) where
  signature : Checked Identity
  initialSchema : Checked Identity
  activeSchema : Checked Identity
  cutoverSchema : Checked Identity
  finishedSchema : Checked Identity
  previousVersion : Checked Number
  targetVersion : Checked Number
  lastTable : Bool
  oldEquality : Equality old
  newEquality : Equality new
  convert : Checked old → Checked new
  mapper : PureFunction old new
  mapper_correct : ∀ row, mapper.meaning row = convert row
  sourceOK : Checked old → Bool
  sourceCheck : PureFunction old .boolean
  source_correct : ∀ row, sourceCheck.meaning row = boolean (sourceOK row)
  targetOK : Checked new → Bool
  targetCheck : PureFunction new .boolean
  target_correct : ∀ row, targetCheck.meaning row = boolean (targetOK row)
  keysOK : Checked context → Bool
  keysCheck : PureFunction context .boolean
  keys_correct : ∀ ctx, keysCheck.meaning ctx = boolean (keysOK ctx)
  catalogOK : Checked context → Bool
  catalogCheck : PureFunction context .boolean
  catalog_correct : ∀ ctx, catalogCheck.meaning ctx = boolean (catalogOK ctx)
  constraints : Checked context → List (Checked (Row new)) → Bool
  constraintCheck : PureFunction (.product context (.list (Row new))) .boolean
  constraint_correct : ∀ ctx rows,
    constraintCheck.meaning (.pair ctx (sequence rows)) = boolean (constraints ctx rows)

def header (x : Checked (Input old new context)) := x.parts.1
def histories (x : Checked (Input old new context)) := x.parts.2.parts.1
def metadata (x : Checked (Input old new context)) := x.parts.2.parts.2.parts.1
def source (x : Checked (Input old new context)) :=
  sequenceValues x.parts.2.parts.2.parts.2.parts.1.parts.1
def staged (x : Checked (Input old new context)) :=
  sequenceValues x.parts.2.parts.2.parts.2.parts.1.parts.2
def durable (x : Checked (Input old new context)) := x.parts.2.parts.2.parts.2.parts.2.parts.1
def outbox (x : Checked (Input old new context)) := x.parts.2.parts.2.parts.2.parts.2.parts.2

def presence (m : Checked Metadata) := BinaryNatural.value m.parts.1
def signature (m : Checked Metadata) := m.parts.2.parts.1
def phase (m : Checked Metadata) := BinaryNatural.value m.parts.2.parts.2.parts.1
def cursor (m : Checked Metadata) := m.parts.2.parts.2.parts.2
def rowId (r : Checked (Row item)) := BinaryNatural.value r.parts.1
def stageId (r : Checked (Stage old new)) := BinaryNatural.value r.parts.1

def makeMetadata (sig : Checked Identity) (p : Checked Number) (c : Checked Cursor) : Checked Metadata :=
  .pair (BinaryNatural.encode 1) (.pair sig (.pair p c))
def initialMetadata (p : Policy old new context) : Checked Metadata :=
  makeMetadata p.signature BinaryNatural.zero (.left .unit)
def completedMetadata (p : Policy old new context) (x : Checked (Input old new context)) : Checked Metadata :=
  makeMetadata p.signature (BinaryNatural.encode 1) (cursor (metadata x))

def beyond (c : Checked Cursor) (row : Checked (Row old)) : Bool :=
  match c.branch with
  | .inl _ => true
  | .inr n => decide (BinaryNatural.value n < rowId row)

def rowCompare : PureFunction (.product (Row item) (Row item)) .boolean :=
  (call BinaryNatural.lessEqual (pair (first (first (ref .zero)))
    (first (second (ref .zero))))).toFunction

def rowOrder (item : Ty) : Order (Row item) where
  compare := rowCompare
  le a b := decide (rowId a ≤ rowId b)
  compare_spec a b := BinaryNatural.lessEqual_checked _ _
  transitive := by intro a b c ab bc; simp only [decide_eq_true_eq] at *; omega
  total := by intro a b; simp only [decide_eq_true_eq]; omega

def backfill (x : Checked (Input old new context)) : List (Checked (Row old)) :=
  (sortModel (rowOrder old) ((source x).filter (beyond (cursor (metadata x))))).take 128

def obsolete (x : Checked (Input old new context)) : List (Checked (Stage old new)) :=
  ((staged x).filter (fun s => (source x).all (fun r => decide (stageId s ≠ rowId r)))).take 128

def unchanged (row : Checked (Row old)) (s : Checked (Stage old new)) : Bool :=
  decide (rowId row = stageId s) && decide (row.parts.2 = s.parts.2.parts.1)

def changed (x : Checked (Input old new context)) (row : Checked (Row old)) : Bool :=
  !((staged x).any (unchanged row))

def refresh (x : Checked (Input old new context)) : List (Checked (Row old)) :=
  (sortModel (rowOrder old) ((source x).filter (changed x))).take 128

def converted (p : Policy old new context) (row : Checked (Row old)) : Checked (Stage old new) :=
  .pair row.parts.1 (.pair row.parts.2 (p.convert row.parts.2))
def convertedOK (p : Policy old new context) (row : Checked (Row old)) : Bool :=
  p.sourceOK row.parts.2 && p.targetOK (p.convert row.parts.2)
def targetRow (s : Checked (Stage old new)) : Checked (Row new) := .pair s.parts.1 s.parts.2.parts.2

def stagedOK (p : Policy old new context) (s : Checked (Stage old new)) : Bool :=
  p.sourceOK s.parts.2.parts.1 &&
    (p.targetOK s.parts.2.parts.2 && decide (s.parts.2.parts.2 = p.convert s.parts.2.parts.1))

/-- Full matched payloads/keyset, not merely equal row counts or an empty tail. -/
def reconciled (x : Checked (Input old new context)) : Bool :=
  (source x).all (fun r => (staged x).any (unchanged r)) &&
    (staged x).all (fun s => (source x).any (fun r => unchanged r s))

def uniqueIds (rows : List (Checked (Row item))) : Bool :=
  rows.all (fun r => (rows.filter (fun s => decide (rowId r = rowId s))).length == 1)

def lastCursor : List (Checked (Row item)) → Checked Cursor
  | [] => .left .unit
  | head :: tail =>
    match (lastCursor tail).branch with
    | .inl _ => .right head.parts.1
    | .inr n => .right n

def outboxOK (box : Checked Outbox) : Bool :=
  decide (BinaryNatural.value box.parts.1 = 0) ||
    (decide (BinaryNatural.value box.parts.1 = 2) ||
      (decide (BinaryNatural.value box.parts.1 = 1) && (sequenceValues box.parts.2).isEmpty))
def upgradedOutbox (box : Checked Outbox) : Checked Outbox :=
  if BinaryNatural.value box.parts.1 = 1 then
    .pair (BinaryNatural.encode 2) box.parts.2 else box

def proposal (action : Nat) (m : Checked Metadata) (inserts : List (Checked (Stage old new)))
    (deletes : List (Checked Number)) (rows : List (Checked (Row new)))
    (h : Checked Header) (ctx : Checked context) (box : Checked Outbox) : Checked (Proposal old new context) :=
  .pair (.nat action) (.pair m (.pair (sequence inserts) (.pair (sequence deletes)
    (.pair (sequence rows) (.pair h (.pair ctx box))))))

def batchProposal (p : Policy old new context) (x : Checked (Input old new context))
    (action : Nat) (rows : List (Checked (Row old))) : Checked (Proposal old new context) :=
  proposal action
    (if action = 1 then makeMetadata p.signature BinaryNatural.zero (lastCursor rows) else metadata x)
    (rows.map (converted p)) [] [] (header x) (durable x) (outbox x)

def cutoverProposal (p : Policy old new context) (x : Checked (Input old new context)) :
    Checked (Proposal old new context) :=
  proposal 4 (completedMetadata p x) [] [] ((staged x).map targetRow)
    (.pair p.cutoverSchema (if p.lastTable then p.targetVersion else (header x).parts.2))
    (durable x) (if p.lastTable then upgradedOutbox (outbox x) else outbox x)

def cutoverOK (p : Policy old new context) (x : Checked (Input old new context)) : Bool :=
  reconciled x && ((staged x).all (stagedOK p) &&
    (uniqueIds (source x) && (uniqueIds ((staged x).map targetRow) &&
      (p.keysOK (durable x) && (p.constraints (durable x) ((staged x).map targetRow) &&
        (if p.lastTable then outboxOK (outbox x) else true))))))

def active (p : Policy old new context) (x : Checked (Input old new context)) : Checked (Result old new context) :=
  if !(backfill x).isEmpty then
    if (backfill x).all (convertedOK p) then .right (batchProposal p x 1 (backfill x)) else .left (.nat 7)
  else if !(obsolete x).isEmpty then
    .right (proposal 2 (metadata x) [] ((obsolete x).map (fun s => s.parts.1)) []
      (header x) (durable x) (outbox x))
  else if !(refresh x).isEmpty then
    if (refresh x).all (convertedOK p) then .right (batchProposal p x 3 (refresh x)) else .left (.nat 7)
  else if cutoverOK p x then .right (cutoverProposal p x) else .left (.nat 8)

/-- Codes: 1 history, 2 catalog/keys, 3 presence, 4 schema/version,
    5 signature, 6 phase, 7 conversion, 8 cutover constraints/keyset/outbox,
    9 completed metadata with leftover staging. -/
def prepare (p : Policy old new context) (x : Checked (Input old new context)) : Checked (Result old new context) :=
  if (histories x).parts.1 = (histories x).parts.2 then
    if p.catalogOK (durable x) then
      if presence (metadata x) = 0 then
        if (header x).parts.1 = p.initialSchema ∧ (header x).parts.2 = p.previousVersion then
          if p.keysOK (durable x) then
            .right (proposal 0 (initialMetadata p) [] [] []
              (.pair p.activeSchema (header x).parts.2) (durable x) (outbox x))
          else .left (.nat 2)
        else .left (.nat 4)
      else if presence (metadata x) = 1 then
        if signature (metadata x) = p.signature then
          if phase (metadata x) = 0 then
            if (header x).parts.1 = p.activeSchema ∧ (header x).parts.2 = p.previousVersion then
              active p x else .left (.nat 4)
          else if phase (metadata x) = 1 then
            if (header x).parts.1 = p.finishedSchema ∧
                (header x).parts.2 = (if p.lastTable then p.targetVersion else p.previousVersion) then
              if (staged x).isEmpty then
                .right (proposal 5 (metadata x) [] [] [] (header x) (durable x) (outbox x))
              else .left (.nat 9)
            else .left (.nat 4)
          else .left (.nat 6)
        else .left (.nat 5)
      else .left (.nat 3)
    else .left (.nat 2)
  else .left (.nat 1)

theorem backfill_bounded (x : Checked (Input old new context)) : (backfill x).length ≤ 128 := by
  simp only [backfill, List.length_take]; exact Nat.min_le_left _ _
theorem obsolete_bounded (x : Checked (Input old new context)) : (obsolete x).length ≤ 128 := by
  simp only [obsolete, List.length_take]; exact Nat.min_le_left _ _
theorem refresh_bounded (x : Checked (Input old new context)) : (refresh x).length ≤ 128 := by
  simp only [refresh, List.length_take]; exact Nat.min_le_left _ _
theorem backfill_ordered (x : Checked (Input old new context)) :
    (backfill x).Pairwise (fun a b => rowId a ≤ rowId b) := by
  have h := (sortModel_sorted (rowOrder old)
    ((source x).filter (beyond (cursor (metadata x))))).take (i := 128)
  simpa only [backfill, rowOrder, decide_eq_true_eq] using h

theorem backfill_beyond (x : Checked (Input old new context)) (r : Checked (Row old))
    (member : r ∈ backfill x) : r ∈ source x ∧ beyond (cursor (metadata x)) r = true := by
  exact List.mem_filter.mp ((sortModel_perm (rowOrder old)
    ((source x).filter (beyond (cursor (metadata x))))).mem_iff.mp (List.mem_of_mem_take member))

theorem initial_includes_zero (payload : Checked old) :
    beyond (.left .unit) (.pair BinaryNatural.zero payload) = true := rfl

private theorem and_parts {a b : Bool} (h : a && b = true) : a = true ∧ b = true := by
  simpa only [Bool.and_eq_true, decide_eq_true_eq] using h

theorem cutover_requires_full_match (p : Policy old new context) (x : Checked (Input old new context))
    (h : cutoverOK p x = true) : reconciled x = true := (and_parts h).1

theorem cutover_payloads_valid (p : Policy old new context) (x : Checked (Input old new context))
    (h : cutoverOK p x = true) (s : Checked (Stage old new)) (member : s ∈ staged x) :
    p.sourceOK s.parts.2.parts.1 = true ∧ p.targetOK s.parts.2.parts.2 = true ∧
      s.parts.2.parts.2 = p.convert s.parts.2.parts.1 := by
  have all := (and_parts (and_parts h).2).1
  have one := List.all_eq_true.mp all s member
  simpa only [stagedOK, Bool.and_eq_true, decide_eq_true_eq] using one

theorem converted_preserves_id (p : Policy old new context) (row : Checked (Row old)) :
    (converted p row).parts.1 = row.parts.1 := rfl

theorem proposal_preserves_context (action : Nat) (m : Checked Metadata)
    (inserts : List (Checked (Stage old new))) (deletes : List (Checked Number))
    (rows : List (Checked (Row new))) (h : Checked Header) (ctx : Checked context) (box : Checked Outbox) :
    (proposal action m inserts deletes rows h ctx box).parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.1 = ctx := rfl

/-- Complete actual data and a single writer-locked snapshot are propositions,
    not P0 input flags. Instantiating this relation requires the production adapter
    to account for every table, key/result record, schema object and event. -/
structure SnapshotEvidence (actual : database) (x : Checked (Input old new context))
    (represents : database → Checked (Input old new context) → Prop)
    (writerLocked : database → Prop) : Prop where
  complete : represents actual x
  locked : writerLocked actual

/-- All proposal components, including schema/version/phase and outbox, are
    applied in the same transaction. An unknown or failed commit is not success. -/
abbrev CommitEvidence := @DomainRetention.CommitEvidence

theorem acknowledged_atomic (before after actual : state) (observation : Nat)
    (evidence : DomainRetention.CommitEvidence before after actual observation)
    (acknowledged : observation = 1) : actual = after := evidence.acknowledged acknowledged

/-- The catalog vector is decoded in source declaration order, with exact table
    names and no missing/extra/duplicate metadata rows. Signature encodings include
    table identity. Runtime SQL row order is not an authority or a proof of this. -/
abbrev CompletedInput (stage : Ty) := Ty.product Header (.product (.list Metadata) (.list stage))

def catalogMetadata (signatures : List (Checked Identity)) (completed : Bool) : List (Checked Metadata) :=
  signatures.map (fun sig => makeMetadata sig (if completed then BinaryNatural.encode 1 else BinaryNatural.zero) (.left .unit))

def completed (schema : Checked Identity) (version : Checked Number)
    (signatures : List (Checked Identity)) (x : Checked (CompletedInput stage)) : Bool :=
  decide (x.parts.1.parts.1 = schema) &&
    (decide (x.parts.1.parts.2 = version) &&
      (decide ((sequenceValues x.parts.2.parts.1).map signature = signatures) &&
        ((sequenceValues x.parts.2.parts.1).all (fun m => decide (presence m = 1) && decide (phase m = 1)) &&
          (sequenceValues x.parts.2.parts.2).isEmpty)))

abbrev OutboxInput := Ty.product Header (.product History Outbox)
abbrev OutboxResult := Ty.sum .nat OutboxInput

structure OutboxPolicy where
  declared : Bool
  noTableEvolution : Bool
  legacySchema : Checked Identity
  currentSchema : Checked Identity
  version : Checked Number

/-- Returns the full atomic replacement state; history and event encodings are
    never rewritten. Even delivered legacy events are refused: no producer/source
    authority can be reconstructed from their target rows or the current caller. -/
def prepareOutbox (p : OutboxPolicy) (x : Checked OutboxInput) : Checked OutboxResult :=
  if p.declared && p.noTableEvolution then
    if x.parts.2.parts.1.parts.1 = x.parts.2.parts.1.parts.2 then
      if x.parts.1.parts.2 = p.version then
        if x.parts.1.parts.1 = p.currentSchema ∧ BinaryNatural.value x.parts.2.parts.2.parts.1 = 2 then
          .right x
        else if x.parts.1.parts.1 = p.legacySchema ∧ BinaryNatural.value x.parts.2.parts.2.parts.1 = 1 then
          if (sequenceValues x.parts.2.parts.2.parts.2).isEmpty then
            .right (.pair (.pair p.currentSchema p.version)
              (.pair x.parts.2.parts.1 (upgradedOutbox x.parts.2.parts.2)))
          else .left (.nat 8)
        else .left (.nat 4)
      else .left (.nat 4)
    else .left (.nat 1)
  else .left (.nat 10)

theorem legacy_events_refused (p : OutboxPolicy) (x : Checked OutboxInput)
    (declared : p.declared = true) (noTables : p.noTableEvolution = true)
    (history : x.parts.2.parts.1.parts.1 = x.parts.2.parts.1.parts.2)
    (version : x.parts.1.parts.2 = p.version) (schema : x.parts.1.parts.1 = p.legacySchema)
    (layout : BinaryNatural.value x.parts.2.parts.2.parts.1 = 1)
    (events : (sequenceValues x.parts.2.parts.2.parts.2).isEmpty = false) :
    prepareOutbox p x = .left (.nat 8) := by
  simp [prepareOutbox, declared, noTables, history, version, schema, layout, events]

theorem refresh_ordered (x : Checked (Input old new context)) :
    (refresh x).Pairwise (fun a b => rowId a ≤ rowId b) := by
  have h := (sortModel_sorted (rowOrder old) ((source x).filter (changed x))).take (i := 128)
  simpa only [refresh, rowOrder, decide_eq_true_eq] using h

theorem obsolete_absent (x : Checked (Input old new context)) (s : Checked (Stage old new))
    (member : s ∈ obsolete x) (r : Checked (Row old)) (present : r ∈ source x) :
    stageId s ≠ rowId r := by
  have h := (List.mem_filter.mp (List.mem_of_mem_take member)).2
  exact of_decide_eq_true (List.all_eq_true.mp h r present)

theorem matched_source_exists (x : Checked (Input old new context))
    (matched : reconciled x = true) (r : Checked (Row old)) (member : r ∈ source x) :
    ∃ s ∈ staged x, rowId r = stageId s ∧ r.parts.2 = s.parts.2.parts.1 := by
  have h := List.all_eq_true.mp (and_parts matched).1 r member
  obtain ⟨s, present, same⟩ := List.any_eq_true.mp h
  exact ⟨s, present, by simpa only [unchanged, Bool.and_eq_true, decide_eq_true_eq] using same⟩

theorem matched_stage_exists (x : Checked (Input old new context))
    (matched : reconciled x = true) (s : Checked (Stage old new)) (member : s ∈ staged x) :
    ∃ r ∈ source x, rowId r = stageId s ∧ r.parts.2 = s.parts.2.parts.1 := by
  have h := List.all_eq_true.mp (and_parts matched).2 s member
  obtain ⟨r, present, same⟩ := List.any_eq_true.mp h
  exact ⟨r, present, by simpa only [unchanged, Bool.and_eq_true, decide_eq_true_eq] using same⟩

end Ral.EvolutionData
