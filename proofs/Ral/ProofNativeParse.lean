namespace Ral.ProofNative.Source

private abbrev P := StateT Nat (Except String)

private def current (ts : Array Token) : P (Option Token) := do
  return ts[← get]?

private def tokenIs (t : Token) (s : String) : Bool :=
  t.text == s && (if s == "0" then t.kind == 2
    else if s == "module" || s == "import" || s == "pub" || s == "record" ||
            s == "variant" || s == "fn" || s == "let" || s == "return" ||
            s == "for" || s == "in" || s == "loop" || s == "break" ||
            s == "continue" || s == "if" || s == "else" || s == "match" ||
            s == "mut" then t.kind == 1 else t.kind == 0)

private def tokenAt (ts : Array Token) (s : String) : P Bool := do
  return (← current ts).any (tokenIs · s)

private def eat (ts : Array Token) (s : String) : P Bool := do
  if ← tokenAt ts s then
    modify (· + 1)
    return true
  return false

private def need (ts : Array Token) (s : String) : P Unit := do
  unless ← eat ts s do
    let t ← current ts
    throw s!"line {t.map (·.line) |>.getD 0}: expected `{s}`, found `{t.map (·.text) |>.getD "<eof>"}`"

private def ident (ts : Array Token) : P String := do
  let some t ← current ts | throw "expected identifier at end of input"
  if t.kind != 1 || ["module", "import", "fn", "pub", "let", "return", "for", "loop",
      "break", "continue", "in", "if", "else", "match", "mut", "true", "false"].contains t.text then
    throw s!"line {t.line}: expected identifier"
  modify (· + 1)
  return t.text

private def dotted (ts : Array Token) : P String := do
  let mut n ← ident ts
  if ← eat ts "." then
    n := n ++ "." ++ (← ident ts)
  return n

private def ty (ts : Array Token) (owner : String) (fuel : Nat) : P String :=
  match fuel with | 0 => throw "source nesting exceeds core limit" | fuel + 1 => do
  let n ← dotted ts
  if n == "Seq" || n == "Option" then
    need ts "["
    let a ← ty ts owner fuel
    need ts "]"
    return n ++ "[" ++ a ++ "]"
  if n == "Result" then
    need ts "["
    let a ← ty ts owner fuel
    need ts ","
    let b ← ty ts owner fuel
    need ts "]"
    return "Result[" ++ a ++ "," ++ b ++ "]"
  if ["Int", "Bool", "Bytes", "Process"].contains n then return n
  return qualify owner n
termination_by fuel
decreasing_by all_goals exact Nat.lt_succ_self _

private def precedence (t : Option Token) : Nat :=
  match t with
  | some t => if t.kind != 0 then 0 else
      match t.text with
      | "||" => 1
      | "&&" => 2
      | "==" | "!=" => 3
      | "<" | "<=" | ">" | ">=" => 4
      | "+" | "-" => 5
      | "*" | "/" | "%" => 6
      | _ => 0
  | none => 0

private def treePath (name : String) : Tree :=
  match name.splitOn "." with
  | [] => .name name
  | root :: fields => fields.foldl Tree.field (.name root)

private def upperStart (s : String) : Bool :=
  s.toList.head?.any Char.isUpper

private def expr (ts : Array Token) (owner : String) (fuel minPrec : Nat) : P Tree :=
  match fuel with | 0 => throw "source nesting exceeds core limit" | fuel + 1 => do
  -- `←` in a nested if-expression can be lifted before the branch is
  -- selected. Dispatch once and consume only inside the chosen `do` block.
  let first ← current ts
  let mut e ← if first.any (tokenIs · "&") then do
      modify (· + 1)
      let mutable ← eat ts "mut"
      pure (Tree.borrow mutable (← expr ts owner fuel 7))
    else if first.any (tokenIs · "-") then do
      modify (· + 1)
      let t ← current ts
      if t.any (fun t => t.kind == 2 && t.text == "9223372036854775808") then
        modify (· + 1)
        pure (Tree.atom "Int" "-9223372036854775808")
      else
        pure (Tree.operator "-" [← expr ts owner fuel 7])
    else if first.any (tokenIs · "!") then do
      modify (· + 1)
      pure (Tree.operator "!" [← expr ts owner fuel 7])
    else if first.any (tokenIs · "(") then do
      modify (· + 1)
      let e ← expr ts owner fuel 0
      need ts ")"
      pure e
    else do
      let some t ← current ts | throw "expected expression at end of input"
      modify (· + 1)
      if t.kind == 2 then
        if t.text.toNat? |>.any (· > 9223372036854775807) then
          throw s!"line {t.line}: integer overflow"
        if t.text.toNat?.isNone then throw s!"line {t.line}: invalid integer"
        pure (Tree.atom "Int" t.text)
      else if t.kind == 3 then pure (Tree.atom "Bytes" t.text)
      else if t.kind == 1 && (t.text == "true" || t.text == "false") then
        pure (Tree.atom "Bool" t.text)
      else if t.kind == 1 then
        if ["module", "import", "fn", "pub", "let", "return", "for", "loop",
            "break", "continue", "in", "if", "else", "match", "mut"].contains t.text then
          throw s!"line {t.line}: expected expression"
        let mut n := t.text
        for _ in [0:ts.size+1] do
          let pos ← get
          let next := ts[pos + 1]?
          let after := ts[pos + 2]?
          if !(← tokenAt ts ".") || !(next.any (·.kind == 1)) ||
             !(upperStart n || after.any (fun t => tokenIs t "(" || tokenIs t "{")) then break
          need ts "."
          n := n ++ "." ++ (← ident ts)
        if (← tokenAt ts "{") && upperStart ((n.splitOn ".").getLast?.getD "") then
          need ts "{"
          let mut fields : List Tree := []
          let mut labels : List String := []
          unless ← eat ts "}" do
            for _ in [0:ts.size+1] do
              labels := (← ident ts) :: labels
              need ts ":"
              fields := (← expr ts owner fuel 0) :: fields
              if ← eat ts "}" then break
              need ts ","
          pure (Tree.construct (qualify owner n) labels.reverse fields.reverse)
        else
          let mut types : List String := []
          if ← eat ts "[" then
            for _ in [0:ts.size+1] do
              types := (← ty ts owner fuel) :: types
              if ← eat ts "]" then break
              need ts ","
          if ← eat ts "(" then
            let mut args : List Tree := []
            unless ← eat ts ")" do
              for _ in [0:ts.size+1] do
                args := (← expr ts owner fuel 0) :: args
                if ← eat ts ")" then break
                need ts ","
            pure (Tree.call n t.line types.reverse args.reverse)
          else
            unless types.isEmpty do throw "type arguments require a call"
            pure (treePath n)
      else throw s!"line {t.line}: expected expression"
  for _ in [0:ts.size+1] do
    if ← eat ts "." then
      e := .field e (← ident ts)
      continue
    let op ← current ts
    let prec := precedence op
    if prec == 0 || prec < minPrec then break
    modify (· + 1)
    let rhs ← expr ts owner fuel (prec + 1)
    e := .operator (op.map (·.text) |>.getD "") [e, rhs]
  return e
termination_by fuel
decreasing_by all_goals exact Nat.lt_succ_self _

mutual
private def block (ts : Array Token) (owner : String) (fuel : Nat) : P Tree :=
  match fuel with | 0 => throw "source nesting exceeds core limit" | fuel + 1 => do
  need ts "{"
  let mut statements : List Tree := []
  for _ in [0:ts.size+1] do
    if ← eat ts "}" then break
    let some first ← current ts | throw "unterminated block"
    let stmt ← if tokenIs first "let" then do
        modify (· + 1)
        let n ← ident ts
        need ts ":"
        let t ← ty ts owner fuel
        need ts "="
        let value ← expr ts owner fuel 0
        need ts ";"
        pure (Tree.decl n t value)
      else if tokenIs first "return" then do
        modify (· + 1)
        let value ← expr ts owner fuel 0
        need ts ";"
        pure (Tree.ret value)
      else if tokenIs first "if" then do
        modify (· + 1)
        conditional ts owner fuel
      else if tokenIs first "for" then do
        modify (· + 1)
        let n ← ident ts
        need ts "in"
        need ts "0"
        need ts ".."
        let limit ← expr ts owner fuel 0
        let body ← block ts owner fuel
        pure (Tree.bounded (some n) limit body)
      else if tokenIs first "loop" then do
        modify (· + 1)
        let limit ← expr ts owner fuel 0
        let body ← block ts owner fuel
        pure (Tree.bounded none limit body)
      else if tokenIs first "break" || tokenIs first "continue" then do
        modify (· + 1)
        need ts ";"
        pure (Tree.jump first.text)
      else if tokenIs first "match" then do
        modify (· + 1)
        let scrutinee ← expr ts owner fuel 0
        need ts "{"
        let mut arms : List Tree := []
        for _ in [0:ts.size+1] do
          if ← eat ts "}" then break
          let mut pattern ← ident ts
          need ts "."
          pattern := pattern ++ "." ++ (← ident ts)
          if ← eat ts "." then pattern := pattern ++ "." ++ (← ident ts)
          let binder ← if ← eat ts "(" then do
              let n ← ident ts
              need ts ")"
              pure (some n)
            else pure none
          need ts "=>"
          let body ← block ts owner fuel
          let _ ← eat ts ","
          arms := Tree.arm pattern binder body :: arms
        pure (Tree.branch scrutinee arms.reverse)
      else do
        let pos ← get
        let target ← if (← current ts).any (·.kind == 1) &&
            (ts[pos + 1]?.any (tokenIs · "=")) then do
              let n ← ident ts
              pure (Tree.name n)
          else expr ts owner fuel 0
        if ← eat ts "=" then
          let value ← expr ts owner fuel 0
          need ts ";"
          match target with
          | .field _ _ => pure (Tree.assign target value)
          | .name _ => pure (Tree.assign target value)
          | _ => throw "field assignment requires a named record field"
        else
          need ts ";"
          pure (Tree.discard target)
    statements := stmt :: statements
  return .block statements.reverse
termination_by fuel
decreasing_by all_goals exact Nat.lt_succ_self _

private def conditional (ts : Array Token) (owner : String) (fuel : Nat) : P Tree :=
  match fuel with | 0 => throw "source nesting exceeds core limit" | fuel + 1 => do
    let cond ← expr ts owner fuel 0
    let yes ← block ts owner fuel
    let no ← if ← eat ts "else" then do
        if ← eat ts "if" then conditional ts owner fuel
        else block ts owner fuel
      else pure (Tree.block [])
    return Tree.cond cond yes no
termination_by fuel
decreasing_by all_goals exact Nat.lt_succ_self _
end

/-- Each continuation of a syntactic loop consumes at least one token.
The extra iteration allows the terminating delimiter or EOF check. -/
def parseTokens (tokens : Array Token) : Except String (UnitSource × Nat) :=
  let parse : P UnitSource := do
    need tokens "module"
    let owner ← ident tokens
    need tokens ";"
    let mut imports : List String := []
    let mut records : List (String × List (String × String)) := []
    let mut variants : List (String × List (String × Option String)) := []
    let mut functions : List Decl := []
    let mut exports : List String := []
    for _ in [0:tokens.size+1] do
      if (← current tokens).isNone then break
      if ← eat tokens "import" then
        let some t ← current tokens | throw "import requires quoted relative path"
        if t.kind != 3 then throw "import requires quoted relative path"
        modify (· + 1)
        need tokens ";"
        imports := t.text :: imports
      else
        let visible ← eat tokens "pub"
        if ← eat tokens "record" then
          let n ← ident tokens
          if visible then exports := n :: exports
          need tokens "{"
          let mut fields : List (String × String) := []
          for _ in [0:tokens.size+1] do
            if ← eat tokens "}" then break
            let f ← ident tokens
            if fields.any (fun p => p.1 == f) then throw s!"duplicate field {f}"
            need tokens ":"
            let t ← ty tokens owner 128
            need tokens ";"
            fields := (f, t) :: fields
          records := (n, fields.reverse) :: records
        else if ← eat tokens "variant" then
          let n ← ident tokens
          if visible then exports := n :: exports
          need tokens "{"
          let mut cases : List (String × Option String) := []
          for _ in [0:tokens.size+1] do
            if ← eat tokens "}" then break
            let c ← ident tokens
            let t ← if ← eat tokens "(" then do
                let t ← ty tokens owner 128
                need tokens ")"
                pure (some t)
              else pure none
            cases := (c, t) :: cases
            if ← eat tokens "}" then break
            need tokens ","
          variants := (n, cases.reverse) :: variants
        else
          need tokens "fn"
          let n ← ident tokens
          need tokens "("
          let mut params : List Parameter := []
          unless ← eat tokens ")" do
            for _ in [0:tokens.size+1] do
              let arg ← ident tokens
              need tokens ":"
              let mode ← if ← eat tokens "&" then do
                  if ← eat tokens "mut" then pure "exclusive" else pure "shared"
                else pure ""
              let t ← ty tokens owner 128
              let access := if mode != "" then mode else if t == "Int" || t == "Bool" then "copy" else "move"
              params := ⟨arg, t, access⟩ :: params
              if ← eat tokens ")" then break
              need tokens ","
          need tokens "->"
          let result ← ty tokens owner 128
          let body ← block tokens owner 128
          functions := ⟨n, params.reverse, result, body, visible⟩ :: functions
    return ⟨owner, imports.reverse, records.reverse, variants.reverse, functions.reverse, exports.reverse⟩
  parse.run 0

end Ral.ProofNative.Source
