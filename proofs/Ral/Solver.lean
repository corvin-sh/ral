import Lean
import Lean.Elab.Tactic.Omega

/-! Untrusted search front-end. A clean Z3 UNSAT is only permission to try
`omega` on the ORIGINAL Lean goal. Exported proof data still requires separate
admission; neither this tactic nor the SMT serialization is an axiom. -/
namespace Ral.Solver
open Lean Meta Elab Tactic

register_option ral.smt.bridge : String := {
  defValue := "", descr := "Absolute path to the retained solver transport" }
register_option ral.smt.output : String := {
  defValue := "", descr := "Evidence directory for this fresh proof construction" }
register_option ral.smt.solver : String := {
  defValue := "z3", descr := "External Z3 executable" }
register_option ral.smt.python : String := {
  defValue := "python3", descr := "Python executable for solver transport" }
register_option ral.smt.timeout : Nat := {
  defValue := 5, descr := "External solver deadline in seconds" }

private structure Atom where
  expression : Expr
  symbol : String
  natural : Bool

private abbrev Reify := StateRefT (Array Atom) MetaM

private def atom (expression : Expr) (natural : Bool) : Reify String := do
  let atoms ← get
  if let some known := atoms.find? (fun a => a.expression == expression) then
    return known.symbol
  -- Library aliases can survive in implicit type arguments after vcgen/simp.
  -- Definitionally equal scalar expressions must not become independent atoms.
  for known in atoms do
    if ← isDefEq known.expression expression then return known.symbol
  let symbol := s!"x{atoms.size}"
  modify (·.push ⟨expression, symbol, natural⟩)
  return symbol

private def integerLiteral (expression : Expr) : MetaM (Option String) := do
  if let some n ← getIntValue? expression then
    return some (if n < 0 then s!"(- {n.natAbs})" else toString n)
  if let some n ← getNatValue? expression then return some (toString n)
  return none

/-- Linear Nat/Int terms; other scalar terms are shared opaque atoms. Nonlinear
multiplication, division and remainder are explicitly unsupported. Nat
subtraction retains its truncated semantics, not integer subtraction. -/
private partial def arithmetic (input : Expr) : Reify (Option String) := do
  let expression := (← instantiateMVars input).consumeMData
  if expression.hasMVar then return none
  let type ← whnf (← inferType expression)
  let natural := type.isConstOf ``Nat
  unless natural || type.isConstOf ``Int do return none
  if let some literal ← integerLiteral expression then return some literal
  let name := expression.getAppFn.constName?
  let args := expression.getAppArgs
  if name == some ``Nat.succ && args.size == 1 then
    let some a ← arithmetic args[0]! | return none
    return some s!"(+ {a} 1)"
  if (name == some ``Neg.neg || name == some ``Int.neg) && !args.isEmpty then
    let some a ← arithmetic args.back! | return none
    return some s!"(- {a})"
  let operation :=
    if name == some ``HAdd.hAdd || name == some ``Nat.add || name == some ``Int.add then some "+"
    else if name == some ``HSub.hSub || name == some ``Nat.sub || name == some ``Int.sub then some "-"
    else if name == some ``HMul.hMul || name == some ``Nat.mul || name == some ``Int.mul then some "*"
    else none
  if let some operation := operation then
    if args.size < 2 then return none
    let left := args[args.size - 2]!
    let right := args[args.size - 1]!
    if operation == "*" then
      if (← integerLiteral left).isNone && (← integerLiteral right).isNone then return none
    let some a ← arithmetic left | return none
    let some b ← arithmetic right | return none
    if natural && operation == "-" then
      return some s!"(ite (>= {a} {b}) (- {a} {b}) 0)"
    return some s!"({operation} {a} {b})"
  if [``HDiv.hDiv, ``HMod.hMod, ``Nat.div, ``Nat.mod, ``Int.ediv, ``Int.emod].any
      (fun forbidden => name == some forbidden) then return none
  return some (← atom expression natural)

private partial def proposition (input : Expr) : Reify (Option String) := do
  let expression := (← instantiateMVars input).consumeMData
  if expression.isConstOf ``True then return some "true"
  if expression.isConstOf ``False then return some "false"
  if let .forallE _ premise conclusion _ := expression then
    if conclusion.hasLooseBVars || !(← isProp premise) then return none
    let some a ← proposition premise | return none
    let some b ← proposition conclusion | return none
    return some s!"(=> {a} {b})"
  let name := expression.getAppFn.constName?
  let args := expression.getAppArgs
  if name == some ``Not && args.size == 1 then
    let some a ← proposition args[0]! | return none
    return some s!"(not {a})"
  if [``And, ``Or, ``Iff].any (fun n => name == some n) && args.size == 2 then
    let some a ← proposition args[0]! | return none
    let some b ← proposition args[1]! | return none
    let op := if name == some ``And then "and" else if name == some ``Or then "or" else "="
    return some s!"({op} {a} {b})"
  let op := if name == some ``LE.le || name == some ``Nat.le || name == some ``Int.le then some "<="
    else if name == some ``LT.lt || name == some ``Nat.lt || name == some ``Int.lt then some "<"
    else if name == some ``GE.ge then some ">="
    else if name == some ``GT.gt then some ">"
    else if name == some ``Eq then some "="
    else if name == some ``Ne then some "distinct"
    else none
  if let some op := op then
    if args.size < 2 then return none
    let some a ← arithmetic args[args.size - 2]! | return none
    let some b ← arithmetic args[args.size - 1]! | return none
    return some s!"({op} {a} {b})"
  return none

private def obligation (target : Expr) : Reify (String × Array String × Array String) := do
  let some conclusion ← proposition target
    | throwError "ral_smt: goal is outside the supported propositional linear Nat/Int fragment"
  let mut premises := #[]
  let mut omitted := #[]
  for declaration in ← getLCtx do
    unless declaration.isImplementationDetail do
      if ← isProp declaration.type then
        match ← proposition declaration.type with
        | some premise => premises := premises.push premise
        | none => omitted := omitted.push (toString (← ppExpr declaration.type))
  return (conclusion, premises, omitted)

private def construct : TacticM Unit := withMainContext do
  let goal ← getMainGoal
  let target ← goal.getType
  let ((conclusion, premises, omitted), atoms) ← (obligation target).run #[]
  let options ← getOptions
  let bridge := ral.smt.bridge.get options
  let root := ral.smt.output.get options
  if bridge.isEmpty || root.isEmpty then
    throwError "ral_smt: ral.smt.bridge and ral.smt.output must identify the transport and fresh evidence root"
  let timeout := ral.smt.timeout.get options
  let mut script := s!"(set-logic QF_LIA)\n(set-option :timeout {timeout * 1000})\n"
  for a in atoms do
    script := script ++ s!"(declare-const {a.symbol} Int)\n"
    if a.natural then script := script ++ s!"(assert (>= {a.symbol} 0))\n"
  for premise in premises do script := script ++ s!"(assert {premise})\n"
  script := script ++ s!"(assert (not {conclusion}))\n(check-sat)\n(exit)\n"
  let directory : System.FilePath := System.FilePath.mk root /
    s!"goal-{← IO.monoNanosNow}-{goal.name.hash.toNat}"
  IO.FS.createDirAll (System.FilePath.mk root)
  IO.FS.createDir directory
  let request := Json.mkObj [("smt2", toJson script), ("solver", toJson (ral.smt.solver.get options)),
    ("timeout_seconds", toJson timeout)]
  IO.FS.writeFile (directory / "request.json") request.compress
  let descriptions ← atoms.mapM fun a => do
    return Json.mkObj [("symbol", toJson a.symbol), ("natural", toJson a.natural),
      ("expression", toJson (toString (← ppExpr a.expression)))]
  IO.FS.writeFile (directory / "obligation.json") (Json.mkObj [
    ("goal", toJson (toString (← ppExpr target))), ("atoms", Json.arr descriptions),
    ("omitted_hypotheses", toJson omitted), ("proof_authority", toJson "none: original Lean goal must be reconstructed and independently admitted")]).compress
  let response ← IO.Process.output {
    cmd := ral.smt.python.get options
    args := #[bridge, (directory / "request.json").toString, (directory / "solver").toString]
  }
  IO.FS.writeFile (directory / "transport.stdout") response.stdout
  IO.FS.writeFile (directory / "transport.stderr") response.stderr
  let json ← IO.ofExcept (Json.parse response.stdout)
  let status ← IO.ofExcept (json.getObjValAs? String "status")
  unless response.exitCode == 0 && response.stderr.trimAscii.toString.isEmpty && status == "unsat" do
    throwError "ral_smt: solver did not authorize reconstruction ({status}); evidence: {directory}"
  let started ← IO.monoNanosNow
  try
    evalTactic (← `(tactic| omega))
    unless ← goal.isAssigned do throwError "ral_smt: reconstruction left the original obligation open"
    IO.FS.writeFile (directory / "reconstruction.json") (Json.mkObj [
      ("status", toJson "constructed_not_yet_independently_admitted"),
      ("method", toJson "Lean omega on original goal, not trust in SMT response"),
      ("elapsed_nanoseconds", toJson ((← IO.monoNanosNow) - started))]).compress
  catch error =>
    IO.FS.writeFile (directory / "reconstruction.json") (Json.mkObj [
      ("status", toJson "rejected"), ("error", toJson (← error.toMessageData.toString)),
      ("elapsed_nanoseconds", toJson ((← IO.monoNanosNow) - started))]).compress
    throw error

elab "ral_smt" : tactic => construct
end Ral.Solver
