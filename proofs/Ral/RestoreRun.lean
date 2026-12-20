import Ral.DomainRestore
import Ral.LibraryRunner

namespace Ral.RestoreCli
open LibraryCli DomainRestore DomainWorkLifecycle

/-- The concrete acceptance payload holds complete application/keyed/inbox/
outbox/audit records as exact bytes. The library itself is payload-polymorphic. -/
def select (name : String) : Except String Program :=
  match name with
  | "prepare" => LibraryCli.prepare (DomainRestore.client (immutable := .list DomainRestore.Bytes) {})
  | "prepare_plain" => LibraryCli.prepare (DomainRestore.client (immutable := .list DomainRestore.Bytes)
      { queue := false, jobs := false, security := false, snapshots := false, fences := false })
  | "migrate_accounts" => LibraryCli.prepare (Migration.client (extras := .list DomainRestore.Bytes) false)
  | "migrate_reservations" => LibraryCli.prepare (Migration.client (extras := .list DomainRestore.Bytes) true)
  | "commit" => LibraryCli.prepare (DomainRestore.advance .commit).code
  | "checkpoint" => LibraryCli.prepare (DomainRestore.advance .checkpoint).code
  | "validate" => LibraryCli.prepare (DomainRestore.advance .validate).code
  | "sync_file" => LibraryCli.prepare (DomainRestore.advance .syncFile).code
  | "link" => LibraryCli.prepare (DomainRestore.advance .link).code
  | "sync_parent" => LibraryCli.prepare (DomainRestore.advance .syncParent).code
  | "validate_image" => LibraryCli.prepare validateImage.code
  | "checkpoint_image" => LibraryCli.prepare checkpointImage.code
  | "work_ack" => LibraryCli.prepare (finalizationClient .ack true)
  | "work_finish" => LibraryCli.prepare (finalizationClient .finish true)
  | "work_compensate" => LibraryCli.prepare (finalizationClient .compensate true)
  | "snapshot_continue" => LibraryCli.prepare (DomainSnapshot.continueSnapshot SnapshotData.production .nat .nat)
  | "authority_auth" => LibraryCli.prepare AuthorityLifecycle.authenticate.code
  | "coordinator_resource" => LibraryCli.prepare (DomainCoordination.client .resource)
  | "history_current" => LibraryCli.prepare
      (Computation.equalBytes (Computation.first : Computation (.product DomainRestore.Bytes DomainRestore.Bytes) DomainRestore.Bytes)
        Computation.second).code
  | _ => .error "unknown restore client"

open Lean
abbrev Payload := Ty.list DomainRestore.Bytes
def publicationCode : Except String Native.Code :=
  if allowed : Native.Effects.codeAllowed PureWorld.permissions
      (Native.compile (DomainRestore.client (immutable := Payload) {}).code) = true then
    .ok (Native.compile (stagingPublication (immutable := Payload) (event := .unit) {} allowed))
  else .error "restore preparation has nonempty external effects"

def emit (name : String) : Except String Json := do
  if name != "prepare_publish" then return ← LibraryCli.emit (← select name)
  let code ← publicationCode
  let native := Native.Rust.prepare code
  let text := Native.Rust.render native
  if !Native.Rust.checkText native text then throw "restore publication renderer rejected"
  pure (Json.mkObj [("status", .str "compiled"), ("renderer_checked", .bool true),
    ("program", .str text), ("schema", Json.mkObj [
      ("store", .arr #[Surface.Text.typeJson (Image Payload), Surface.Text.typeJson DomainRestore.Request]),
      ("event", Surface.Text.typeJson .unit), ("result", Surface.Text.typeJson .nat)])])

def costs (name : String) (input : Surface.Cli.Input) : Except String Json := do
  if name != "prepare_publish" then return ← LibraryCli.costs (← select name) input
  if input.store != [Image Payload, DomainRestore.Request] || input.event != .unit then
    throw "restore staging publication schema mismatch"
  match (Native.eraseWorld input.world).memory with
  | [old, request] =>
    let some old := validateValue old (Image Payload) | .error "invalid restore image"
    let some request := validateValue request DomainRestore.Request | .error "invalid restore request"
    let x := Checked.pair old request
    let steps := (DomainRestore.client (immutable := Payload) {}).steps x
    let cells := (DomainRestore.client (immutable := Payload) {}).cells x
    pure (Json.mkObj [("steps", toJson (steps + 19)), ("cells", toJson (cells + 14)),
      ("before_put_steps", toJson (steps + 14)), ("after_put_steps", toJson (steps + 15)),
      ("publication_cells", toJson (cells + 11))])
  | _ => .error "expected copied image and restore request"

def run (name : String) (input : Surface.Cli.Input) (steps cells : Nat) : Except String Json := do
  if name != "prepare_publish" then return ← LibraryCli.run (← select name) input steps cells
  if input.store != [Image Payload, DomainRestore.Request] || input.event != .unit then
    throw "restore staging publication schema mismatch"
  pure (LibraryCli.observation .nat
    (Native.evaluate steps cells (← publicationCode) [] (Native.eraseWorld input.world)))

def batch (name : String) (input : Surface.Cli.Input) (budgets : Json) : Except String Json := do
  let rows ← budgets.getArr?
  let observations ← rows.mapM fun row => do
    let pair ← row.getArr?
    if pair.size != 2 then throw "expected step/cell budget pair"
    run name input (← pair[0]!.getNat?) (← pair[1]!.getNat?)
  pure (Json.mkObj [("observations", .arr observations)])

end Ral.RestoreCli

def main (args : List String) : IO UInt32 := do
  try
    let result ← match args with
      | ["--emit", name] => pure (Ral.RestoreCli.emit name)
      | ["--cost", name, worldPath] => do
        let world ← IO.FS.readFile worldPath
        pure (do
          Ral.RestoreCli.costs name
            (← Ral.Surface.Cli.inputOf (← Lean.Json.parse world)))
      | ["--batch", name, worldPath, budgetsPath] => do
        let world ← IO.FS.readFile worldPath
        let budgets ← IO.FS.readFile budgetsPath
        pure (do
          Ral.RestoreCli.batch name
            (← Ral.Surface.Cli.inputOf (← Lean.Json.parse world)) (← Lean.Json.parse budgets))
      | [name, worldPath, stepsText, cellsText] => do
        let world ← IO.FS.readFile worldPath
        pure (do
          let some steps := stepsText.toNat? | .error "invalid step budget"
          let some cells := cellsText.toNat? | .error "invalid cell budget"
          Ral.RestoreCli.run name
            (← Ral.Surface.Cli.inputOf (← Lean.Json.parse world)) steps cells)
      | _ => pure (.error "usage: --emit CLIENT | --cost CLIENT WORLD | --batch CLIENT WORLD BUDGETS | CLIENT WORLD STEPS CELLS")
    match result with
    | .ok value => IO.println value.compress; return 0
    | .error reason =>
      IO.println ((Lean.Json.mkObj [("status", .str "adapter_error"), ("reason", .str reason)]).compress)
      return 1
  catch error =>
    IO.eprintln error.toString
    return 2
