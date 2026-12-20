import Ral.AuthorityLifecycle
import Ral.LibraryRunner

namespace Ral.AuthorityLifecycleCli
open Lean AuthorityLifecycle

def program (name : String) : Except String LibraryCli.Program :=
  match name with
  | "authenticate" => LibraryCli.prepare authenticate.code
  | "invalidate_after_restore" => LibraryCli.prepare invalidateAfterRestore
  | "derive_authority" => LibraryCli.prepare deriveAuthority.code
  | "disclose_after_history" => LibraryCli.prepare discloseAfterHistory.code
  | "authorize" => LibraryCli.prepare (client .authorize)
  | "authorize_row" => LibraryCli.prepare (client .authorizeRow)
  | "authorize_named" => LibraryCli.prepare (client .authorizeNamed)
  | "create_session" => LibraryCli.prepare (client .createSession)
  | "end_session" => LibraryCli.prepare (client .endSession)
  | "revoke_all" => LibraryCli.prepare (client .revokeAll)
  | "challenge" => LibraryCli.prepare (client .challenge)
  | "consume_challenge" => LibraryCli.prepare (client .consumeChallenge)
  | "delegate_row" => LibraryCli.prepare (client .delegateRow)
  | "delegate_named" => LibraryCli.prepare (client .delegateNamed)
  | "revoke_capability" => LibraryCli.prepare (client .revokeCapability)
  | "rotate_credential" => LibraryCli.prepare (client .rotateCredential)
  | _ => .error "unknown authority lifecycle client"
end Ral.AuthorityLifecycleCli

open Ral

def main (args : List String) : IO UInt32 := do
  try
    let answer ← match args with
      | ["--emit", name] => pure (do LibraryCli.emit (← AuthorityLifecycleCli.program name))
      | ["--cost", name, path] => do
        let text ← IO.FS.readFile path
        pure (do
          LibraryCli.costs (← AuthorityLifecycleCli.program name)
            (← Surface.Cli.inputOf (← Lean.Json.parse text)))
      | ["--batch", name, path, budgetsPath] => do
        let text ← IO.FS.readFile path
        let budgets ← IO.FS.readFile budgetsPath
        pure (do
          LibraryCli.batch (← AuthorityLifecycleCli.program name)
            (← Surface.Cli.inputOf (← Lean.Json.parse text)) (← Lean.Json.parse budgets))
      | [name, path, stepsText, cellsText] => do
        let text ← IO.FS.readFile path
        pure (do
          let some steps := stepsText.toNat? | .error "invalid step budget"
          let some cells := cellsText.toNat? | .error "invalid cell budget"
          LibraryCli.run (← AuthorityLifecycleCli.program name)
            (← Surface.Cli.inputOf (← Lean.Json.parse text)) steps cells)
      | _ => pure (.error "usage: --emit CLIENT | --cost CLIENT WORLD | --batch CLIENT WORLD BUDGETS | CLIENT WORLD STEPS CELLS")
    match answer with
    | .ok value => IO.println value.compress; return 0
    | .error error =>
      IO.println ((Lean.Json.mkObj [("status", .str "adapter_error"), ("reason", .str error)]).compress)
      return 1
  catch error => IO.eprintln error.toString; return 2
