module
import all Lake.CLI.Check
import all Lake.Check.Axioms

/-!
Data-only admission using the pinned toolchain's existing comparator, axiom
walker, NDJSON parser and fresh kernel replay. No project configuration, source
file or candidate .olean is loaded. The challenge and target list are trusted
inputs selected by the caller, never taken from the candidate certificate.
Fixed declarations include data types as well as definitions; they are comparison
roots, never Lake's definition holes. Their complete dependency closures must match.

This is not an OS sandbox: the trusted parser/checker binaries execute on the
host. In particular this entry point is not permission to build hostile Lean
metaprograms. It has no build/export mode and accepts only proof data.
-/

open Lean Lake.Check

private def context (theorems : Array Name) : IO Context := do
  let sysroot ← findSysroot
  return {
    projectDir := ← IO.currentDir
    challengeModule := .anonymous
    solutionModule := .anonymous
    theoremNames := theorems
    definitionNames := #[]
    legalAxioms := #[`propext, `Quot.sound, `Classical.choice]
    leanPrefix := sysroot
    leanPath := ""
    binPath := ""
    whichSandbox := .noSandbox
    whichLake := sysroot / "bin/lake"
    lakeHome := sysroot / "lib/lean"
    whichLean4Export := sysroot / "bin/leanexport"
    whichLeanChecker := sysroot / "bin/leanchecker"
    whichEnvBin := "/usr/bin/env"
    externalKernels := {}
    bundledKernels := #[]
    moduleStore := {}
  }

private def targetsFrom (path : System.FilePath) : IO (Array Name × Array Name) := do
  let text ← IO.FS.readFile path
  let json ← IO.ofExcept (Json.parse text)
  let theoremStrings ← IO.ofExcept (json.getObjValAs? (Array String) "theorems")
  let definitionStrings ← IO.ofExcept (json.getObjValAs? (Array String) "fixed_definitions")
  let theorems := theoremStrings.map String.toName
  let definitions := definitionStrings.map String.toName
  let targets := theorems ++ definitions
  if targets.isEmpty || targets.any Name.isAnonymous then
    throw (IO.userError "a nonempty trusted declaration target set is required")
  if (Std.HashSet.ofArray targets).size != targets.size then
    throw (IO.userError "duplicate declaration target")
  return (theorems, definitions)

/-- A caller can state a new obligation as a closed `def Specification : Prop`.
No placeholder proof or challenge axiom is required. Each candidate theorem must
have exactly that named specification as its type. -/
private def specificationsFrom (path : System.FilePath) :
    IO (Array (Name × Name) × Array Name) := do
  let json ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let entries ← IO.ofExcept (json.getObjValAs? (Array Json) "requirements")
  let definitions ← IO.ofExcept (json.getObjValAs? (Array String) "fixed_definitions")
  let requirements ← entries.mapM fun entry => do
    let specification ← IO.ofExcept (entry.getObjValAs? String "specification")
    let certificate ← IO.ofExcept (entry.getObjValAs? String "theorem")
    return (specification.toName, certificate.toName)
  let roots := definitions.map String.toName
  let names := requirements.flatMap (fun (specification, certificate) => #[specification, certificate]) ++ roots
  if requirements.isEmpty || names.any Name.isAnonymous then
    throw (IO.userError "nonempty trusted specification requirements are required")
  if (Std.HashSet.ofArray names).size != names.size then
    throw (IO.userError "duplicate specification, certificate or fixed definition")
  return (requirements, roots)

private def admit (challenge solution : System.FilePath) (theorems definitions : Array Name)
    (requirements : Array (Name × Name) := #[]) : IO Unit := do
  let ctx ← context theorems
  let challengeEnv ← LeanExport.parseStream <| .ofHandle (← IO.FS.Handle.mk challenge .read)
  let solutionEnv ← LeanExport.parseStream <| .ofHandle (← IO.FS.Handle.mk solution .read)
  for (specification, certificate) in requirements do
    let some (.defnInfo spec) := challengeEnv.constMap[specification]?
      | throw (IO.userError s!"specification is not a caller-owned definition: {specification}")
    unless spec.type == .sort .zero && spec.levelParams.isEmpty && spec.safety == .safe do
      throw (IO.userError s!"specification must be a safe closed Prop definition: {specification}")
    let some (.thmInfo proof) := solutionEnv.constMap[certificate]?
      | throw (IO.userError s!"required theorem absent: {certificate}")
    unless proof.type == mkConst specification && proof.levelParams.isEmpty do
      throw (IO.userError s!"certificate does not prove the required specification: {certificate}")
  let primitive ← primitiveTargets.run ctx
  let comparisonTheorems := if requirements.isEmpty then theorems else #[]
  IO.ofExcept <| compareAt challengeEnv solutionEnv (comparisonTheorems ++ ctx.legalAxioms) #[]
    (primitive ++ definitions)
  -- Lake's checkAxioms wrapper only admits def roots. Reuse its same pinned
  -- traversal for fixed inductive/constructor roots too, without omitting them.
  for target in theorems do
    let some (.thmInfo _) := solutionEnv.constMap[target]?
      | throw (IO.userError s!"required theorem absent: {target}")
  IO.ofExcept <| Axioms.loop.run {
    solution := solutionEnv, legalAxioms := Std.HashSet.ofArray ctx.legalAxioms
  } |>.run' { worklist := theorems ++ definitions, checked := {} }
  runKernels solution |>.run ctx
  IO.println (Json.mkObj [("status", toJson "accepted"), ("theorems", toJson theorems.size),
    ("fixed_definitions", toJson definitions.size)]).compress

public def main (args : List String) : IO UInt32 := do
  try
    match args with
    | ["--roots"] =>
      let ctx ← context #[]
      let primitive ← primitiveTargets.run ctx
      let quotient ← builtinTargets.run ctx
      IO.println (toJson ((primitive ++ quotient ++ ctx.legalAxioms).map Name.toString)).compress
      return 0
    | [challenge, solution, targetsFile] =>
      let (theorems, definitions) ← targetsFrom targetsFile
      admit challenge solution theorems definitions
      return 0
    | ["--specifications", challenge, solution, specificationsFile] =>
      let (requirements, definitions) ← specificationsFrom specificationsFile
      admit challenge solution (requirements.map Prod.snd)
        (definitions ++ requirements.map Prod.fst) requirements
      return 0
    | _ =>
      IO.eprintln "usage: Admit CHALLENGE.ndjson CERTIFICATE.ndjson TRUSTED-TARGETS.json | --specifications CHALLENGE.ndjson CERTIFICATE.ndjson TRUSTED-SPECIFICATIONS.json | --roots"
      return 2
  catch error =>
    IO.eprintln s!"certificate rejected: {error}"
    return 1
