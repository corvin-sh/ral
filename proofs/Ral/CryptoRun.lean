import Ral.DomainCrypto
import Ral.LibraryRunner

namespace Ral.CryptoCli
open LibraryCli

/-- Every executable selector uses the certified imported implementation. -/
def select (name : String) : Except String Program :=
  match name with
  | "format-random" => prepare (DomainCrypto.client.format .random)
  | "format-signingSeed" => prepare (DomainCrypto.client.format .signingSeed)
  | "format-publicKey" => prepare (DomainCrypto.client.format .publicKey)
  | "format-signature" => prepare (DomainCrypto.client.format .signature)
  | "format-digest" => prepare (DomainCrypto.client.format .digest)
  | "format-mac" => prepare (DomainCrypto.client.format .mac)
  | "format-aesKey" => prepare (DomainCrypto.client.format .aesKey)
  | "format-nonce" => prepare (DomainCrypto.client.format .nonce)
  | "format-tag" => prepare (DomainCrypto.client.format .tag)
  | "format-passwordSalt" => prepare (DomainCrypto.client.format .passwordSalt)
  | "format-passwordDerived" => prepare (DomainCrypto.client.format .passwordDerived)
  | "format-passwordRecord" => prepare (DomainCrypto.client.format .passwordRecord)
  | "format-passwordIterations" => prepare (DomainCrypto.client.format .passwordIterations)
  | "format-ciphertext" => prepare (DomainCrypto.client.format .ciphertext)
  | "inputBound" => prepare DomainCrypto.client.inputBound
  | "inputBounds" => prepare DomainCrypto.client.inputBounds
  | "sealedLength" => prepare DomainCrypto.client.sealedLength
  | "publish" => prepare DomainCrypto.client.publish
  | "guarded" => prepare DomainCrypto.client.guarded
  | "request" => prepare DomainCrypto.client.request
  | _ => .error "unknown crypto acceptance client"

private def errorOf : Nat → Except String CryptoData.Error
  | 0 => .ok .keyMissing | 1 => .ok .invalidKey | 2 => .ok .invalidCiphertext
  | 3 => .ok .authenticationFailed | 4 => .ok .rngUnavailable
  | 5 => .ok .operationFailed | 6 => .ok .outputViolation
  | 7 => .ok .forbidden | 8 => .ok .staleBinding | 9 => .ok .inputTooLarge
  | _ => .error "unknown classified backend error"

/-- Exercise the real result encoder, not a fake cryptographic backend. A supplied
    Except result is NOT evidence of an actual backend call or authenticity. -/
def encodeOpen (kind text : String) : Except String Lean.Json := do
  let some n := text.toNat? | .error "invalid open result number"
  let result : Except CryptoData.Error Nat ← match kind with
    | "--encode-open-error" => pure (.error (← errorOf n))
    | "--encode-open-handle" => pure (.ok n)
    | _ => .error "unknown open result encoding"
  let reply := CryptoData.encodeOpen Library.BinaryNatural.encode result
  pure (Lean.Json.mkObj [("reply", Surface.Text.valueJson reply.val)])

end Ral.CryptoCli

/-- Isolated acceptance entry point; never imported by another executable. -/
def main (args : List String) : IO UInt32 := do
  try
    let result ← match args with
      | ["--emit", name] => pure (do
        Ral.LibraryCli.emit (← Ral.CryptoCli.select name))
      | ["--encode-open-error", code] => pure (Ral.CryptoCli.encodeOpen "--encode-open-error" code)
      | ["--encode-open-handle", handle] => pure (Ral.CryptoCli.encodeOpen "--encode-open-handle" handle)
      | ["--cost", name, worldPath] => do
        let world ← IO.FS.readFile worldPath
        pure (do
          let input ← Ral.Surface.Cli.inputOf (← Lean.Json.parse world)
          Ral.LibraryCli.costs (← Ral.CryptoCli.select name) input)
      | ["--batch", name, worldPath, budgetsPath] => do
        let world ← IO.FS.readFile worldPath
        let budgets ← IO.FS.readFile budgetsPath
        pure (do
          let input ← Ral.Surface.Cli.inputOf (← Lean.Json.parse world)
          Ral.LibraryCli.batch (← Ral.CryptoCli.select name) input (← Lean.Json.parse budgets))
      | [name, worldPath, stepsText, cellsText] => do
        let world ← IO.FS.readFile worldPath
        pure (do
          let some steps := stepsText.toNat? | .error "invalid step budget"
          let some cells := cellsText.toNat? | .error "invalid cell budget"
          let input ← Ral.Surface.Cli.inputOf (← Lean.Json.parse world)
          Ral.LibraryCli.run (← Ral.CryptoCli.select name) input steps cells)
      | _ => pure (.error "usage: --emit CLIENT | --cost CLIENT WORLD | --batch CLIENT WORLD BUDGETS | CLIENT WORLD STEPS CELLS | --encode-open-error CODE | --encode-open-handle HANDLE")
    match result with
    | .ok value => IO.println value.compress; return 0
    | .error reason =>
      IO.println ((Lean.Json.mkObj [("status", .str "adapter_error"), ("reason", .str reason)]).compress)
      return 1
  catch error =>
    IO.eprintln error.toString
    return 2
