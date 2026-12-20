namespace Ral.ProofNative.Source

/-- Loop labels belong to a function, not a lexical block: disjoint arms still
consume distinct `_ral_done_` numbers in emission order. -/
private structure RustStmtState where
  nextLoop : Nat := 0
  loops : List (Option String) := []

private def renderedValue (c : Typing) (t : Tree) : Except String Rendered := do
  let v ← renderExpr c t false
  if v.borrowed then throw "borrowed expression cannot be used by value"
  return v

private def sameRendered (v : Rendered) (ty : String) : Except String Unit :=
  unless v.ty == ty do throw s!"expected {ty}, got {v.ty}"

private def rustParam (p : Parameter) : String :=
  let t := rustType p.ty
  let arg := if p.access == "shared" then
      if p.ty == "Bytes" then "&[u8]" else "&" ++ t
    else if p.access == "exclusive" then "&mut " ++ t else t
  (if p.access == "shared" || p.access == "exclusive" then "" else "mut ") ++
    "v_" ++ p.name ++ ": " ++ arg

/-- Every recursive call descends into a child statement/block; the fuel caps
nesting without imposing a limit on the number of siblings in a block. -/
private def renderStmtNode : Nat → Typing → RustStmtState → Tree →
    Except String (String × Bool × RustStmtState)
  | 0, _, _, _ => .error "Rust statement nesting exceeded"
  | fuel + 1, c, state, tree => do
    match tree with
    | .block statements =>
      let mut current := c
      let mut next := state
      let mut chunks : List String := []
      let mut terminated := false
      for stmt in statements do
        if terminated then throw "unreachable statement after return or break"
        let (text, ends, after) ← renderStmtNode fuel current next stmt
        chunks := text :: chunks
        terminated := ends
        next := after
        if let .decl n ty _ := stmt then
          if current.locals.any (·.name == n) then throw s!"duplicate local {n}"
          current := {current with locals := ⟨n, ty, "move"⟩ :: current.locals}
      return (String.join chunks.reverse, terminated, next)
    | .decl n ty value =>
      if c.locals.any (·.name == n) then throw s!"duplicate local {n}"
      let v ← renderedValue c value
      sameRendered v ty
      return ("let mut v_" ++ n ++ ": " ++ rustType ty ++ " = " ++ v.code ++ ";\n", false, state)
    | .assign (.name n) value =>
      let some p := c.locals.find? (·.name == n) | throw s!"unknown variable {n}"
      if p.access == "shared" || p.access == "exclusive" then
        throw "cannot assign to borrowed binding"
      let v ← renderedValue c value
      sameRendered v p.ty
      return ("v_" ++ n ++ " = " ++ v.code ++ ";\n", false, state)
    | .assign target value =>
      let .field _ _ := target | throw "field assignment requires a named record field"
      let ⟨place, _⟩ ← inferTree 4096 c target
      let root :: fields := place.path | throw "field assignment requires a named record field"
      if fields.isEmpty || !place.direct || !place.writable then
        throw "field assignment requires a writable record field"
      if place.ty != "Int" && place.ty != "Bool" then
        throw "field assignment requires Int or Bool"
      let v ← renderedValue c value
      sameRendered v place.ty
      return ("v_" ++ root ++ String.join (fields.map (".f_" ++ ·)) ++
        " = " ++ v.code ++ ";\n", false, state)
    | .discard value =>
      let v ← renderedValue c value
      return ("let _ = " ++ v.code ++ ";\n", false, state)
    | .ret value =>
      let v ← renderedValue c value
      sameRendered v c.result
      return ("return Ok(" ++ v.code ++ ");\n", true, state)
    | .jump kind =>
      let some flag := state.loops.head? | throw "jump outside bounded loop"
      if kind == "continue" then return ("continue;\n", true, state)
      if kind != "break" then throw s!"unknown loop jump {kind}"
      return (flag.getD "" ++ (if flag.isSome then "=true;" else "") ++ "break;\n", true, state)
    | .cond test yes no =>
      let v ← renderedValue c test
      sameRendered v "Bool"
      let (a, ar, afterYes) ← renderStmtNode fuel c state yes
      let (b, br, afterNo) ← renderStmtNode fuel c afterYes no
      return ("if " ++ v.code ++ " { " ++ a ++ " } else { " ++ b ++ " }\n",
        ar && br, afterNo)
    | .bounded binder limit body =>
      let v ← renderedValue c limit
      sameRendered v "Int"
      match binder with
      | some n =>
        if c.locals.any (·.name == n) then throw s!"duplicate loop binding {n}"
        let inside := {c with locals := ⟨n, "Int", "copy"⟩ :: c.locals}
        let (b, _, afterBody) ← renderStmtNode fuel inside
          {state with loops := none :: state.loops} body
        let after := {afterBody with loops := state.loops}
        return ("for v_" ++ n ++ " in host::count(" ++ v.code ++
          ")? { host::tick()?; let v_" ++ n ++ " = v_" ++ n ++ " as i64; " ++ b ++
          " }\n", false, after)
      | none =>
        let flag := "_ral_done_" ++ toString state.nextLoop
        let nested := {state with nextLoop := state.nextLoop + 1, loops := some flag :: state.loops}
        let (b, _, afterBody) ← renderStmtNode fuel c nested body
        let after := {afterBody with loops := state.loops}
        return ("let mut " ++ flag ++ "=false; for _ral_step in host::count(" ++ v.code ++
          ")? { host::tick()?; " ++ b ++ " } if !" ++ flag ++
          " { return Err(\"resource: loop iteration limit exhausted\".into()); }\n", false, after)
    | .branch scrutinee arms =>
      let borrow := match scrutinee with
        | .field _ _ => true
        | .name n => (c.locals.find? (·.name == n)).any
            (fun p => p.access == "shared" || p.access == "exclusive")
        | _ => false
      let scrut ← renderExpr c scrutinee borrow
      let mut rustArms : List String := []
      let mut allReturn := true
      let mut next := state
      let armContext := {c with subject := some {ty := scrut.ty, borrowed := scrut.borrowed}}
      for arm in arms do
        let .arm pattern binder body := arm | throw "malformed match arm"
        let inner ← enterArm armContext pattern binder
        let (text, returns, afterArm) ← renderStmtNode fuel inner next body
        next := afterArm
        allReturn := allReturn && returns
        let (_, tag) := splitLast pattern
        let pat := if scrut.ty.startsWith "Option[" || scrut.ty.startsWith "Result[" then tag
          else rustType scrut.ty ++ "::c_" ++ tag
        let bound := binder.map (fun n =>
          "(" ++ (if scrut.borrowed then "" else "mut ") ++ "v_" ++ n ++ ")") |>.getD ""
        rustArms := (pat ++ bound ++ " => { " ++ text ++ " }") :: rustArms
      return ("match " ++ scrut.code ++ " { " ++
        String.intercalate "," rustArms.reverse ++ " }\n", allReturn, next)
    | _ => throw "malformed Core statement"

def renderProgram (units : List UnitSource) : Except String String := do
  let some root := units.getLast? | throw "missing root module"
  let mut modules : List String := []
  for u in units do
    let mut pieces : List String := ["mod m_" ++ u.owner ++ " { use crate::host;\n"]
    for (name, fields) in u.records do
      let body := String.join (fields.map fun (field, ty) =>
        "pub f_" ++ field ++ ": " ++ rustType ty ++ ",")
      pieces := ("pub struct t_" ++ name ++ " {" ++ body ++ "}\n") :: pieces
    for (name, cases) in u.variants do
      let body := String.join (cases.map fun (tag, payload) =>
        "c_" ++ tag ++ (payload.map (fun ty => "(" ++ rustType ty ++ ")")).getD "" ++ ",")
      pieces := ("#[allow(non_camel_case_types)] pub enum t_" ++ name ++
        " {" ++ body ++ "}\n") :: pieces
    for f in u.functions do
      let c : Typing := ⟨units, u.owner, f.result, f.params, none⟩
      let (body, returns, _) ← match renderStmtNode 4096 c {} f.body with
        | .ok rendered => pure rendered
        | .error reason => throw s!"{u.owner}.{f.name}: {reason}"
      if !returns then throw s!"function {u.owner}.{f.name} can end without return"
      pieces := ("pub(super) fn fn_" ++ f.name ++ "(" ++
        String.intercalate "," (f.params.map rustParam) ++ ") -> host::R<" ++
        rustType f.result ++ "> { host::tick()?; " ++ body ++ " }\n") :: pieces
    modules := (String.join pieces.reverse ++ "}\n") :: modules
  unless root.functions.any (fun f => f.name == "main" && f.isPublic &&
      f.params.isEmpty && f.result == "Int") do
    throw "root module requires `pub fn main() -> Int`"
  return String.join modules.reverse ++ "fn main() { match m_" ++ root.owner ++
    "::fn_main() { Ok(code) if (0..=255).contains(&code) => std::process::exit(code as i32), Ok(_) => { eprintln!(\"resource: exit code out of range\"); std::process::exit(1); }, Err(e) => { eprintln!(\"{e}\"); std::process::exit(1); } } }\n"

end Ral.ProofNative.Source
