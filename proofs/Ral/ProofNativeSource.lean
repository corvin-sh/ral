namespace Ral.ProofNative.Source

abbrev Files := List (String × String)

def Origin (files : Files) (u : UnitSource) : Prop :=
  ∃ path text tokens, files.lookup path = some text ∧ lex text = .ok tokens ∧
    LexScan text.toByteArray text.toByteArray.size tokens ∧ parseTokens tokens = .ok (u,tokens.size)

private def parseFile (files : Files) (path : String) : Except String {u // Origin files u} :=
  match hf : files.lookup path with
  | none => .error s!"missing source module: {path}"
  | some text =>
    match hl : lex text with
    | .error msg => .error (path ++ ": " ++ msg)
    | .ok tokens =>
      match hp : parseTokens tokens with
      | .error msg => .error (path ++ ": " ++ msg)
      | .ok (u,last) =>
        if consumed : last = tokens.size then
          .ok ⟨u, path, text, tokens, hf, hl, lex_scan_complete text tokens hl, by rw [← consumed]; exact hp⟩
        else .error s!"{path}: incomplete parse"

private structure Loaded (files : Files) where
  seen : List String := []
  units : List {u // Origin files u} := []

-- Import paths are keys in the pinned snapshot, never IO requests.
private def loadUnit (files : Files) : Nat → String → Loaded files → Except String (Loaded files)
  | 0, _, _ => .error "source import depth"
  | n+1, path, state => do
    if state.seen.contains path then return state
    let parsed ← parseFile files path
    let unit := parsed.val
    unless (path.splitOn "/").getLast?.map String.toLower == some (unit.owner.toLower ++ ".ral") do
      throw s!"module name mismatch: {path}"
    let mut next := {state with seen := path :: state.seen}
    for dep in unit.imports do
      let key := String.intercalate "/" ((dep.splitOn "/").filter (· != ""))
      next ← loadUnit files n key next
    if next.units.any (·.val.owner == unit.owner) then throw s!"duplicate module {unit.owner}"
    return {next with units := parsed :: next.units}

def readWorld (entry : String) (files : Files) : Except String (List {u // Origin files u}) := do
  let world ← loadUnit files (files.length + 1) entry {}
  unless world.units.length == files.length do throw "extra source modules"
  return world.units.reverse

def declarations (units : List UnitSource) : List (String × Decl) :=
  units.flatMap fun u => u.functions.map fun d => (u.owner,d)

/-- One complete derivation per declaration in source/import order, including
functions with no events. No front-end inventory or compiler AST is a premise. -/
inductive Covers (units : List UnitSource) : List (String × Decl) → List Row → Prop where
  | nil : Covers units [] []
  | cons {owner d ds r rs} (head : Matches units owner d r) (tail : Covers units ds rs) :
      Covers units ((owner,d) :: ds) (r :: rs)

private def checkRows (units : List UnitSource) : List (String × Decl) → List Row → Except String Unit
  | [], [] => .ok ()
  | (owner,d) :: ds, r :: rs =>
    match checkDecl units owner d r with
    | .error msg => .error (owner ++ "." ++ d.name ++ ": " ++ msg)
    | .ok () => checkRows units ds rs
  | _, _ => .error "source function coverage mismatch"

private theorem checkRows_sound {units ds rows} (ok : checkRows units ds rows = .ok ()) : Covers units ds rows := by
  induction ds generalizing rows with
  | nil => cases rows with
    | nil => exact .nil
    | cons => simp [checkRows] at ok
  | cons pair ds ih =>
    obtain ⟨owner,d⟩ := pair
    cases rows with
    | nil => simp [checkRows] at ok
    | cons r rs =>
      cases h : checkDecl units owner d r with
      | error => simp [checkRows, h] at ok
      | ok => exact .cons (checkDecl_sound _ _ _ _ h) (ih (by simpa [checkRows, h] using ok))

def WellFormed (units : List UnitSource) : Prop :=
  WorldOK units ∧ ∀ p ∈ declarations units, StaticDecl units p.1 p.2

def certifyStatic (units : List UnitSource) : Except String (PLift (WellFormed units)) := do
  let ⟨world⟩ ← certifyWorld units
  let ⟨decls⟩ ← certifyDecls units (declarations units)
  return ⟨world,decls⟩

private def checkProgram (units : List UnitSource) (rows : List Row) : Except String Unit :=
  match certifyStatic units with
  | .error msg => .error ("static: " ++ msg)
  | .ok _ => checkRows units (declarations units) rows

private theorem program_sound {units rows} (h : checkProgram units rows = .ok ()) :
    WellFormed units ∧ Covers units (declarations units) rows := by
  cases hs : certifyStatic units with
  | error => simp [checkProgram,hs] at h
  | ok cert => exact ⟨cert.down,checkRows_sound (by simpa [checkProgram,hs] using h)⟩

private def mismatch (expected actual : String) : String := Id.run do
  let a := expected.toUTF8
  let b := actual.toUTF8
  let mut i := 0
  for j in [0:min a.size b.size] do
    if a[j]? != b[j]? then break
    i := j + 1
  let fragment := fun s : ByteArray =>
    (String.fromUTF8? (s.extract (i-32) (min s.size (i+64)))).getD "<bytes>"
  return s!"target Rust differs at byte {i}: expected {repr (fragment a)}, got {repr (fragment b)}"

private def checkTarget (units : List UnitSource) (rows : List Row) (rust : String) : Except String Unit :=
  match checkProgram units rows with
  | .error msg => .error msg
  | .ok () =>
    match renderProgram units with
    | .error msg => .error ("target rendering: " ++ msg)
    | .ok expected => if expected = rust then .ok () else .error (mismatch expected rust)

private theorem target_sound {units rows rust} (h : checkTarget units rows rust = .ok ()) :
    checkProgram units rows = .ok () ∧ renderProgram units = .ok rust := by
  cases hc : checkProgram units rows with
  | error => simp [checkTarget,hc] at h
  | ok =>
    cases hr : renderProgram units with
    | error => simp [checkTarget,hc,hr] at h
    | ok expected =>
      by_cases eq : expected = rust
      · exact ⟨rfl,by rw [eq]⟩
      · simp [checkTarget,hc,hr,eq] at h

def checkSource (entry : String) (files : Files) (rows : List Row) (rust : String) : Except String Unit :=
  match readWorld entry files with
  | .error msg => .error msg
  | .ok parsed => checkTarget (parsed.map Subtype.val) rows rust

theorem checkSource_sound (entry : String) (files : Files) (rows : List Row) (rust : String)
    (ok : checkSource entry files rows rust = .ok ()) :
    ∃ parsed, readWorld entry files = .ok parsed ∧
      let units := parsed.map Subtype.val
      (∀ u ∈ units, Origin files u) ∧ renderProgram units = .ok rust ∧
        WellFormed units ∧ Covers units (declarations units) rows := by
  cases h : readWorld entry files with
  | error => simp [checkSource,h] at ok
  | ok parsed =>
    have target : checkTarget (parsed.map Subtype.val) rows rust = .ok () := by
      simpa only [checkSource,h] using ok
    obtain ⟨program,rendered⟩ := target_sound target
    refine ⟨parsed,rfl,?_,rendered,program_sound program⟩
    intro u hu
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hu
    exact p.property

private theorem checkRows_unique {units ds left right}
    (a : checkRows units ds left = .ok ()) (b : checkRows units ds right = .ok ()) : left = right := by
  induction ds generalizing left right with
  | nil => cases left <;> cases right <;> simp_all [checkRows]
  | cons pair ds ih =>
    obtain ⟨owner,d⟩ := pair
    cases left with
    | nil => simp [checkRows] at a
    | cons l ls =>
      cases right with
      | nil => simp [checkRows] at b
      | cons r rs =>
        cases hl : checkDecl units owner d l with
        | error => simp [checkRows,hl] at a
        | ok =>
          cases hr : checkDecl units owner d r with
          | error => simp [checkRows,hr] at b
          | ok =>
            have tail : ls = rs := ih (by simpa [checkRows,hl] using a) (by simpa [checkRows,hr] using b)
            rw [checkDecl_unique hl hr, tail]

theorem checkSource_unique {entry files left right rust rust'}
    (a : checkSource entry files left rust = .ok ()) (b : checkSource entry files right rust' = .ok ()) :
    left = right ∧ rust = rust' := by
  cases h : readWorld entry files with
  | error => simp [checkSource,h] at a
  | ok units =>
    simp only [checkSource,h] at a b
    obtain ⟨pa,ra⟩ := target_sound a
    obtain ⟨pb,rb⟩ := target_sound b
    refine ⟨?_, Except.ok.inj (ra.symm.trans rb)⟩
    cases hs : certifyStatic (units.map Subtype.val) with
    | error => simp [checkProgram,hs] at pa
    | ok =>
      simp only [checkProgram,hs] at pa pb
      exact checkRows_unique pa pb

/-- All functions in the *same* independently reconstructed Rust unit have
a typed VM entry and safe ownership prefixes. No invocation of the seed,
saved boolean or abstract caller inventory occurs in these premises. -/
theorem emitted_execution {entry files rows rust}
    (h : checkSource entry files rows rust = .ok ()) :
    ∃ parsed, readWorld entry files = .ok parsed ∧
      renderProgram (parsed.map Subtype.val) = .ok rust ∧
      ∀ p ∈ declarations (parsed.map Subtype.val), Control.Executable p.2 ∧
        Atomic.Refines (parsed.map Subtype.val) p.1 p.2 ∧
        ∃ v, Typed ⟨parsed.map Subtype.val,p.1,p.2.result,p.2.params,none⟩ p.2.body v ∧
          ∃ ownership : Owned v.flow, ∀ events (m : LoanMachine none), LoanSteps (.run ownership) events m →
            ((∃ kind, m = .exit kind ∨ m = .earlyExit kind) ∨ ∃ event next, LoanStep m event next) ∧
              (∀ a, some a ∈ events → a.Safe) := by
  obtain ⟨parsed,hw,_,hr,⟨_,all⟩,_⟩ := checkSource_sound _ _ _ _ h
  refine ⟨parsed,hw,hr,?_⟩
  intro p hp
  obtain ⟨v,typed,owned,code,atoms⟩ := all p hp
  exact ⟨code,Atomic.entry_agrees _ _ _ atoms,v,typed,owned,owned_safe v.flow owned⟩

open Lean (Json)

private def actualOf (j : Json) : Except String Actual := do
  return ⟨← j.getObjValAs? String "type", ← j.getObjValAs? String "access",
    ← j.getObjValAs? (Option String) "place", ← j.getObjValAs? Span "events"⟩

private def eventOf (j : Json) : Except String Event := do
  let str := j.getObjValAs? String
  match ← str "kind" with
  | "write" => return .write (← str "op") (← str "target")
  | "collection" => return .collection (← str "op") (← j.getObjValAs? Nat "line") (← str "type")
  | "call" =>
    let args ← j.getObjValAs? (List Json) "arguments"
    return .call (← str "callee") (← j.getObjValAs? Nat "line") (← args.mapM actualOf) (← str "result")
  | "mutation" =>
    return .mutation (← str "op") (← j.getObjValAs? Nat "line") (← str "target") (← str "item_type")
      (← j.getObjValAs? Span "index_events") (← j.getObjValAs? Span "item_events")
      (← j.getObjValAs? (List Nat) "steps")
  | _ => throw "unknown source event"

private def rowOf (j : Json) : Except String Row := do
  let ps ← j.getObjValAs? (List Json) "parameters"
  let params ← ps.mapM fun p => do
    return (⟨← p.getObjValAs? String "name", ← p.getObjValAs? String "type",
      ← p.getObjValAs? String "access"⟩ : Parameter)
  let events ← j.getObjValAs? (List Json) "events"
  return ⟨← j.getObjValAs? String "function", params, ← j.getObjValAs? String "result", ← events.mapM eventOf⟩

private def verifiedUnits (entry : String) (files : Files) (rows : List Row) (rust : String) :
    Except String {parsed // readWorld entry files = .ok parsed ∧ checkSource entry files rows rust = .ok ()} :=
  match h : readWorld entry files with
  | .error msg => .error msg
  | .ok parsed =>
    match ht : checkTarget (parsed.map Subtype.val) rows rust with
    | .error msg => .error msg
    | .ok () => .ok ⟨parsed,rfl,by simpa only [checkSource,h] using ht⟩

def PatchClaim (units : List UnitSource) (rows : List Row) (rust : String) : Prop :=
  WellFormed units ∧ Covers units (declarations units) rows ∧ renderProgram units = .ok rust ∧
  ∀ (input : List UInt8) (deny : Option Nat),
    (BytePatch.project units).map (fun p => BytePatch.run p (input.map UInt8.toNat) deny) =
      some (BytePatch.spec (input.map UInt8.toNat) deny)

/-- The contract concerns exactly the source closure from the successful
translation check. It quantifies over inputs, not over recorded samples. -/
theorem patch_contract (entry : String) (files : Files) (rows : List Row) (rust : String)
    (parsed : List {u // Origin files u})
    (loaded : readWorld entry files = .ok parsed)
    (checked : checkSource entry files rows rust = .ok ())
    (accepted : BytePatch.project (parsed.map Subtype.val) = some BytePatch.expected) :
    PatchClaim (parsed.map Subtype.val) rows rust := by
  obtain ⟨other,parsed',_,rendered,wf,covered⟩ := checkSource_sound _ _ _ _ checked
  have eq := Except.ok.inj (parsed'.symm.trans loaded)
  subst other
  refine ⟨wf,covered,rendered,?_⟩
  intro input deny
  rw [accepted,Option.map_some,BytePatch.all_inputs]

private def certifyPatch {entry : String} {files : Files} {rows : List Row} {rust : String}
    (parsed : {parsed // readWorld entry files = .ok parsed ∧ checkSource entry files rows rust = .ok ()}) :
    Except String (PLift (PatchClaim (parsed.val.map Subtype.val) rows rust)) :=
  if h : BytePatch.project (parsed.val.map Subtype.val) = some BytePatch.expected then
    .ok ⟨patch_contract _ _ _ _ _ parsed.property.1 parsed.property.2 h⟩
  else .error "contract: byte-patch source does not match the proven pipeline"

def checkInput (sources packet rust : String) (inputs : List ByteArray := []) (abi : String := "") :
    Except String String := do
  let original ← Json.parse sources
  let entry ← original.getObjValAs? String "entry"
  let files ← original.getObjValAs? Files "files"
  let functions ← (← Json.parse packet).getObjValAs? (List Json) "functions"
  let rows ← functions.mapM rowOf
  let parsed ← verifiedUnits entry files rows rust
  let units := parsed.val.map Subtype.val
  let evidence ← Json.parse abi
  let rowsABI ← evidence.getObjValAs? ABI.Rows "rows"
  let layouts ← ABI.check units rowsABI
  let failGrowth ← evidence.getObjValAs? (Option Nat) "fail_growth"
  let requested ← evidence.getObjValAs? (Option String) "contract"
  if let some profile := requested then
    unless profile == "ral.byte-patch.v1" do throw "contract: unsupported application profile"
    let ⟨_⟩ ← certifyPatch parsed
    pure ()
  let runs ← inputs.mapM fun input => do
    let obs ← Atomic.observe units layouts failGrowth input
    if requested.isSome then BytePatch.checkRun input failGrowth obs
    return obs
  let count := rows.foldl (fun n row => n + row.events.length) 0
  let summary := s!"source execution and target accepted: {files.length} {rows.length} {count} {rust.utf8ByteSize}"
  return "application: " ++ (requested.getD "none") ++ "\nmodel runs: " ++ (Json.arr runs.toArray).compress ++ "\n" ++ summary

end Ral.ProofNative.Source

#print axioms Ral.ProofNative.Source.BytePatch.all_inputs
#print axioms Ral.ProofNative.Source.BytePatch.replacement
#print axioms Ral.ProofNative.Source.BytePatch.silent_failure
#print axioms Ral.ProofNative.Source.patch_contract
#print axioms Ral.ProofNative.Source.checkSource_sound
#print axioms Ral.ProofNative.Source.checkSource_unique
#print axioms Ral.ProofNative.Source.checkDecl_sound
#print axioms Ral.ProofNative.Source.child_interval
#print axioms Ral.ProofNative.Source.local_typed
#print axioms Ral.ProofNative.Source.call_typed
#print axioms Ral.ProofNative.Source.return_typed
#print axioms Ral.ProofNative.Source.resolveFn_sound
#print axioms Ral.ProofNative.Source.builtinSig_sound
#print axioms Ral.ProofNative.Source.loan_disjoint
#print axioms Ral.ProofNative.Source.emitted_execution
#print axioms Ral.ProofNative.Source.Arithmetic.agreement
#print axioms Ral.ProofNative.Source.Arithmetic.machine_success_iff
#print axioms Ral.ProofNative.Source.Arithmetic.i64_division_success_iff
#print axioms Ral.ProofNative.Source.Arithmetic.i64_remainder_success_iff
#print axioms Ral.ProofNative.Source.Access.load_success_bound
#print axioms Ral.ProofNative.Source.Access.get_success_bound
#print axioms Ral.ProofNative.Source.Access.store_load_back
#print axioms Ral.ProofNative.Source.Access.store_other
#print axioms Ral.ProofNative.Source.Access.store_failure_atomic
#print axioms Ral.ProofNative.Source.Access.slice_exact
#print axioms Ral.ProofNative.Source.Access.slice_range_failure
#print axioms Ral.ProofNative.Source.Access.pop_failure_atomic
#print axioms Ral.ProofNative.Source.Access.truncate_failure_atomic
#print axioms Ral.ProofNative.Source.Access.agreement
#print axioms Ral.ProofNative.Source.Access.store_agreement
#print axioms Ral.ProofNative.Source.Invocation.agreement
#print axioms Ral.ProofNative.Source.Invocation.machine_steps
#print axioms Ral.ProofNative.Source.Invocation.lookup_parameter
#print axioms Ral.ProofNative.Source.Invocation.nested_calls
#print axioms Ral.ProofNative.Source.Atomic.read_after_replace
#print axioms Ral.ProofNative.Source.Atomic.sibling_preserved
#print axioms Ral.ProofNative.Source.Atomic.activation_restores
#print axioms Ral.ProofNative.Source.Layout.valid_accepted
#print axioms Ral.ProofNative.Source.Layout.record_accepted
#print axioms Ral.ProofNative.Source.Layout.variant_accepted
#print axioms Ral.ProofNative.Source.Layout.array_field_in_allocation
#print axioms Ral.ProofNative.Source.Layout.nested_array_fields_disjoint
#print axioms Ral.ProofNative.Source.Layout.subfield_array_aligned
#print axioms Ral.ProofNative.Source.Allocator.preflight_success
#print axioms Ral.ProofNative.Source.Allocator.offer_reserves
#print axioms Ral.ProofNative.Source.Allocator.step_failure_atomic
#print axioms Ral.ProofNative.Source.Allocator.trace_safe
#print axioms Ral.ProofNative.Source.Physical.store_represents
#print axioms Ral.ProofNative.Source.Physical.store_read_sibling
#print axioms Ral.ProofNative.Source.Physical.store_zst_read_updated
#print axioms Ral.ProofNative.Source.Physical.disjoint_footprints
#print axioms Ral.ProofNative.Source.Physical.spare_unreadable
#print axioms Ral.ProofNative.Source.Physical.stride_aligned
#print axioms Ral.ProofNative.Source.Storage.store_agrees
#print axioms Ral.ProofNative.Source.Words.readInt_int
#print axioms Ral.ProofNative.Source.Words.readFlag_invalid
#print axioms Ral.ProofNative.Source.Words.readText_text
#print axioms Ral.ProofNative.Source.Words.readCount_count
#print axioms Ral.ProofNative.Source.Atomic.Image.roundtrip
#print axioms Ral.ProofNative.Source.Atomic.Image.unique
#print axioms Ral.ProofNative.Source.Atomic.Image.decode_written
#print axioms Ral.ProofNative.Source.Pool.initial_wellFormed
#print axioms Ral.ProofNative.Source.Words.readInt_short
#print axioms Ral.ProofNative.Source.Pool.alloc_preserves_wellFormed
#print axioms Ral.ProofNative.Source.Pool.release_preserves_wellFormed
#print axioms Ral.ProofNative.Source.Pool.live_separate
#print axioms Ral.ProofNative.Source.Pool.alloc_reuses
#print axioms Ral.ProofNative.Source.Pool.released_handle_stays_dead
#print axioms Ral.ProofNative.Source.Pool.alloc_preserves_live
#print axioms Ral.ProofNative.Source.Storage.grow_safe
#print axioms Ral.ProofNative.Source.Pool.alloc_aligned_bounded
#print axioms Ral.ProofNative.Source.Pool.alloc_fresh_generation
#print axioms Ral.ProofNative.Source.Pool.release_dead
#print axioms Ral.ProofNative.Source.Pool.release_double_free
#print axioms Ral.ProofNative.Source.Pool.alloc_old_handle_dead
#print axioms Ral.ProofNative.Source.Atomic.Lifetime.stale_place
#print axioms Ral.ProofNative.Source.Atomic.Lifetime.stale_after_reuse
#print axioms Ral.ProofNative.Source.Atomic.Lifetime.store_read
#print axioms Ral.ProofNative.Source.Atomic.Lifetime.checkedRead_sound
#print axioms Ral.ProofNative.Source.Atomic.Lifetime.sweep_live
#print axioms Ral.ProofNative.Source.Atomic.Lifetime.sweep_safe
#print axioms Ral.ProofNative.Source.Atomic.Lifetime.sweep_balance
#print axioms Ral.ProofNative.Source.Atomic.Lifetime.protected_live
#print axioms Ral.ProofNative.Source.Atomic.Lifetime.finish_empty
#print axioms Ral.ProofNative.Source.Storage.failure_atomic
#print axioms Ral.ProofNative.Source.Storage.relocated
#print axioms Ral.ProofNative.Source.Storage.live_inside
#print axioms Ral.ProofNative.Source.Storage.growth_preserves_reads
#print axioms Ral.ProofNative.Source.Atomic.entry_agrees
#print axioms Ral.ProofNative.Source.Atomic.execution_agrees
#print axioms Ral.ProofNative.Source.Control.preservation
#print axioms Ral.ProofNative.Source.Control.progress
#print axioms Ral.ProofNative.Source.Control.entry_refines
#print axioms Ral.ProofNative.Source.Control.refinement
#print axioms Ral.ProofNative.Source.loan_steps_preservation
#print axioms Ral.ProofNative.Source.loan_join_contains
#print axioms Ral.ProofNative.Source.loan_loop_outer_live
#print axioms Ral.ProofNative.Source.owned_safe

def main (args : List String) : IO UInt32 := do
  let sources :: packet :: target :: abi :: paths := args | return 2
  let some rust := String.fromUTF8? (← IO.FS.readBinFile target) | return 2
  let inputs ← paths.mapM (fun (path : String) => IO.FS.readBinFile path)
  match Ral.ProofNative.Source.checkInput (← IO.FS.readFile sources) (← IO.FS.readFile packet) rust inputs
      (← IO.FS.readFile abi) with
  | .error msg => IO.eprintln s!"source extraction rejected: {msg}"; return 1
  | .ok summary => IO.println summary; return 0
