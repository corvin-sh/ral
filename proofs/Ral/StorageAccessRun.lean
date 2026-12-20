import Ral.DomainStorageAccess
import Ral.LibraryRunner

namespace Ral.StorageAccessCli
open LibraryCli

def select (name : String) : Except String Program :=
  match name with
  | "linkIssue" => prepare (DomainStorageAccess.client .linkIssue)
  | "linkOpen" => prepare (DomainStorageAccess.client .linkOpen)
  | "cacheGet" => prepare (DomainStorageAccess.client .cacheGet)
  | "cacheFetch" => prepare (DomainStorageAccess.client .cacheFetch)
  | "cachePut" => prepare (DomainStorageAccess.client .cachePut)
  | "cacheCas" => prepare (DomainStorageAccess.client .cacheCas)
  | "cacheDelete" => prepare (DomainStorageAccess.client .cacheDelete)
  | "cacheInvalidate" => prepare (DomainStorageAccess.client .cacheInvalidate)
  | "flightClaim" => prepare (DomainStorageAccess.client .flightClaim)
  | "flightRelease" => prepare (DomainStorageAccess.client .flightRelease)
  | "rate" => prepare (DomainStorageAccess.client .rate)
  | _ => .error "unknown storage access client"
end Ral.StorageAccessCli

def main (args : List String) : IO UInt32 := do
  try
    let result ← match args with
      | ["--emit", name] => pure (do
        Ral.LibraryCli.emit (← Ral.StorageAccessCli.select name))
      | ["--cost", name, worldPath] => do
        let world ← IO.FS.readFile worldPath
        pure (do
          let input ← Ral.Surface.Cli.inputOf (← Lean.Json.parse world)
          Ral.LibraryCli.costs (← Ral.StorageAccessCli.select name) input)
      | [name, worldPath, stepsText, cellsText] => do
        let world ← IO.FS.readFile worldPath
        pure (do
          let some steps := stepsText.toNat? | .error "invalid step budget"
          let some cells := cellsText.toNat? | .error "invalid cell budget"
          let input ← Ral.Surface.Cli.inputOf (← Lean.Json.parse world)
          Ral.LibraryCli.run (← Ral.StorageAccessCli.select name) input steps cells)
      | _ => pure (.error "usage: --emit CLIENT | --cost CLIENT WORLD | CLIENT WORLD STEPS CELLS")
    match result with
    | .ok value => IO.println value.compress; return 0
    | .error reason =>
      IO.println ((Lean.Json.mkObj [("status", .str "adapter_error"), ("reason", .str reason)]).compress)
      return 1
  catch error =>
    IO.eprintln error.toString
    return 2
