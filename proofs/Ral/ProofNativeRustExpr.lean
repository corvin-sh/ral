namespace Ral.ProofNative.Source

structure Rendered where
  code : String
  ty : String
  borrowed : Bool := false
  deriving Repr

private def rustIdentifier (s : String) : String := s.replace "." "__"

private def rustTypeChars : Nat → List Char → String × List Char
  | 0, cs => (String.ofList cs, [])
  | fuel + 1, 'S'::'e'::'q'::'['::cs =>
    let (inner, rest) := rustTypeChars fuel cs
    ("host::Buffer<" ++ inner ++ ">", rest.drop 1)
  | fuel + 1, 'O'::'p'::'t'::'i'::'o'::'n'::'['::cs =>
    let (inner, rest) := rustTypeChars fuel cs
    ("Option<" ++ inner ++ ">", rest.drop 1)
  | fuel + 1, 'R'::'e'::'s'::'u'::'l'::'t'::'['::cs =>
    let (left, rest) := rustTypeChars fuel cs
    let (right, end_) := rustTypeChars fuel (rest.drop 1)
    ("Result<" ++ left ++ "," ++ right ++ ">", end_.drop 1)
  | _, cs =>
    let name := String.ofList (cs.takeWhile (fun c => c != ']' && c != ','))
    let rest := cs.dropWhile (fun c => c != ']' && c != ',')
    (match name with
      | "Int" => "i64"
      | "Bool" => "bool"
      | "Bytes" => "host::Buffer<u8>"
      | "Process" => "host::Process"
      | _ => let (owner, typeName) := splitLast name
             "crate::m_" ++ rustIdentifier owner ++ "::t_" ++ rustIdentifier typeName,
     rest)

def rustType (ty : String) : String := (rustTypeChars (ty.length + 1) ty.toList).1

private def scalarRust (ty : String) : Bool := ty == "Int" || ty == "Bool"
private def rustPlace : Tree → Option (String × List String)
  | .name n => some (n, [])
  | .field t f => do
    let (n, fields) ← rustPlace t
    return (n, fields ++ [f])
  | _ => none

private def fieldSuffix (fields : List String) : String :=
  String.join (fields.map (fun field => ".f_" ++ field))

private def byteList (text : String) : List String :=
  text.toUTF8.data.toList.map (fun b => toString b.toNat)

private def bytesCode (text : String) (borrow : Bool) : String :=
  let bytes := byteList text
  if borrow then
    "(&[" ++ String.intercalate ", " (match bytes with
      | [] => []
      | first :: rest => (first ++ "u8") :: rest) ++ "] as &[u8])"
  else "host::literal(&[" ++ String.intercalate ", " bytes ++ "])?"

private def argumentModes (c : Typing) (id : String) (args : List Tree) : Except String (List String) := do
  if isCase c.scope id then return args.map (fun _ => "move")
  if builtinNames.contains id then
    let modes := match id with
      | "length" | "sha256" | "write" | "host_stderr" | "host_mkdir_new"
      | "host_mkdir_parents" | "host_run_dir" | "host_source_path" | "fail" => ["implicit"]
      | "get" | "at" | "slice" | "host_read" | "host_read_output" =>
        "implicit" :: (args.drop 1).map (fun _ => "copy")
      | "equal" | "compare" | "host_write_new" | "host_install_executable" =>
        ["implicit", "implicit"]
      | "host_run" => ["implicit", "implicit", "copy", "copy"]
      | "append_to" | "set_at" | "push_to" | "pop" | "truncate" =>
        "exclusive" :: (args.drop 1).map (fun _ => "move")
      | "append_bytes_to" => ["exclusive", "implicit", "copy", "copy"]
      | _ => args.map (fun _ => "move")
    return modes
  let declaration ← resolveFn c.units c.owner id
  return declaration.params.map (·.access)

private def renderArguments
    (go : Typing → Tree → Bool → Except String Rendered)
    (c : Typing) : List Tree → List String → Except String (List Rendered × List String)
  | [], [] => .ok ([], [])
  | arg :: rest, mode :: modes => do
    let (value, code) ←
      if mode == "shared" || mode == "implicit" then do
        let inner := match arg with
          | .borrow false e => e
          | .borrow true _ => arg
          | e => e
        if let .borrow true _ := inner then throw "shared borrow requires immutable operand"
        let v ← go c inner true
        if mode == "shared" && !(matchesBorrow arg) && !v.borrowed then
          throw "owned argument requires explicit & immutable borrow"
        pure (v, if v.borrowed then v.code else "&" ++ v.code)
      else if mode == "exclusive" then do
        let inner ← match arg with
          | .borrow true e => pure e
          | .name n =>
            if (c.locals.find? (·.name == n)).any (fun p => p.access == "exclusive") then
              pure arg
            else throw "exclusive argument requires &mut"
          | _ => throw "exclusive argument requires &mut"
        let v ← go c inner true
        let some (root, fields) := rustPlace inner | throw "&mut requires named place"
        let some p := c.locals.find? (·.name == root) | throw s!"unknown variable {root}"
        let prefixCode := if p.access == "exclusive" then "(*v_" ++ root ++ ")" else "v_" ++ root
        let code := if fields.isEmpty && p.access == "exclusive" then "&mut *v_" ++ root
          else "&mut " ++ prefixCode ++ fieldSuffix fields
        pure (v, code)
      else do
        if let .borrow _ _ := arg then throw "borrow syntax is only permitted as a call argument"
        let v ← go c arg false
        if v.borrowed then throw "cannot pass borrowed value by value"
        pure (v, v.code)
    let (vs, codes) ← renderArguments go c rest modes
    return (value :: vs, code :: codes)
  | _, _ => .error "argument count mismatch"
where
  matchesBorrow : Tree → Bool
    | .borrow false _ => true
    | _ => false

private def builtinCode (id : String) (types : List String) (codes : List String) : Except String String := do
  if ["append_to", "set_at", "push_to"].contains id then return ← renderMutation id codes
  if id == "none" then return "None"
  if id == "some" || id == "ok" || id == "err" then
    let ctor := if id == "some" then "Some" else if id == "ok" then "Ok" else "Err"
    return ctor ++ "(" ++ String.intercalate ", " codes ++ ")"
  if id == "arg_count" then return "host::arg_count()?"
  if id == "at" then return "host::at(" ++ String.intercalate ", " codes ++ ")?"
  if id == "seq" then
    return "host::seq::<" ++ rustType ((types.head?).getD "") ++
      ">(" ++ String.intercalate ", " codes ++ ")?"
  let op := match id with
    | "bytes" => "bytes" | "read" => "stdin" | "arg" => "arg"
    | "length" => "length" | "get" => "get"
    | "push" => "push" | "append" => "append" | "replace" => "replace"
    | "pop" => "pop" | "truncate" => "truncate"
    | "append_bytes_to" => "append_bytes_to"
    | "slice" => "slice" | "equal" => "equal" | "compare" => "compare"
    | "sha256" => "sha256" | "write" => "stdout" | "host_stderr" => "stderr"
    | "host_read" => "file_read" | "host_read_output" => "output_read"
    | "host_write_new" => "file_create" | "host_mkdir_new" => "dir_create"
    | "host_mkdir_parents" => "dir_parents" | "host_run_dir" => "run_dir"
    | "host_self_sha256" => "self_sha256" | "host_self_path" => "self_path"
    | "host_stamp" => "stamp" | "host_source_root" => "source_root"
    | "host_output_root" => "output_root" | "host_source_path" => "source_path"
    | "host_install_executable" => "install_executable" | "host_run" => "process"
    | "fail" => "fail::<" ++ rustType ((types.head?).getD "") ++ ">"
    | _ => id
  let separator := if ["truncate", "host_install_executable", "host_run"].contains id then "," else ", "
  return "host::" ++ op ++ "(" ++ String.intercalate separator codes ++ ")" ++
    (if id == "equal" || id == "compare" then "" else "?")

private def renderCall
    (go : Typing → Tree → Bool → Except String Rendered)
    (c : Typing) (id : String) (types : List String) (args : List Tree) : Except String Rendered := do
  let modes ← argumentModes c id args
  let (values, codes) ← renderArguments go c args modes
  let signature ← signatureOf c id types (values.map (·.ty))
  let code ← if isCase c.scope id then do
      let (family, tag) := splitLast id
      pure (rustType (qualify c.owner family) ++ "::c_" ++ tag ++
        (if codes.isEmpty then "" else "(" ++ String.intercalate ", " codes ++ ")"))
    else if builtinNames.contains id then builtinCode id types codes
    else do
      let full := qualify c.owner id
      let (owner, name) := splitLast full
      pure ("crate::m_" ++ rustIdentifier owner ++ "::fn_" ++ rustIdentifier name ++
        "(" ++ String.intercalate ", " codes ++ ")?")
  let borrowed := id == "at" && !scalarRust signature.result
  return ⟨if id == "at" && !borrowed then "*" ++ code else code, signature.result, borrowed⟩

private def renderExprFuel : Nat → Typing → Tree → Bool → Except String Rendered
  | 0, _, _, _ => .error "expression rendering depth exceeded"
  | fuel + 1, c, tree, borrow => do
    let go := renderExprFuel fuel
    match tree with
    | .atom "Int" n =>
      let some i := n.toInt? | throw "invalid signed literal"
      return ⟨if i == -9223372036854775808 then "i64::MIN" else toString i ++ "i64", "Int", false⟩
    | .atom "Bool" b => return ⟨b, "Bool", false⟩
    | .atom "Bytes" b => return ⟨bytesCode b borrow, "Bytes", borrow⟩
    | .atom ty _ => throw s!"unknown literal {ty}"
    | .name n =>
      let some p := c.locals.find? (·.name == n) | throw s!"unknown variable {n}"
      return ⟨if (p.access == "shared" || p.access == "exclusive") && scalarRust p.ty
        then "*v_" ++ n else "v_" ++ n, p.ty,
        (p.access == "shared" || p.access == "exclusive") && !scalarRust p.ty⟩
    | .borrow _ _ => throw "borrow syntax is only permitted as a call argument"
    | .field base field =>
      if let some family := fieldFamily c base then
        let signature ← signatureOf c (family ++ "." ++ field) [] []
        return ⟨rustType signature.result ++ "::c_" ++ field, signature.result, false⟩
      if let some (root, fields) := rustPlace tree then
        if let some binding := c.locals.find? (·.name == root) then
          let ty ← fields.foldlM (fun t f => fieldTy c t f) binding.ty
          let code := "v_" ++ root ++ fieldSuffix fields
          let borrowed := borrow && !scalarRust ty
          return ⟨if borrowed then "&(" ++ code ++ ")" else code, ty, borrowed⟩
      let value ← go c base true
      let ty ← fieldTy c value.ty field
      let borrowed := borrow && !scalarRust ty
      return ⟨if borrowed then "&(" ++ value.code ++ ").f_" ++ field
        else "(" ++ value.code ++ ").f_" ++ field, ty, borrowed⟩
    | .construct ty fields values =>
      let rendered ← values.mapM (fun value => go c value false)
      unless rendered.all (fun value => !value.borrowed) do throw "cannot store borrowed field"
      let names := fields.zip (rendered.map (·.code))
      return ⟨rustType ty ++ " { " ++ String.intercalate ", " (names.map fun (name, code) => "f_" ++ name ++ ": " ++ code) ++ " }", ty, false⟩
    | .operator op args =>
      let rendered ← args.mapM (fun arg => go c arg false)
      let ty ← opType op (rendered.map (·.ty))
      let code ← match rendered with
        | [a] =>
          if op == "-" then pure ("host::neg(" ++ a.code ++ ")?")
          else if op == "!" then pure ("(!" ++ a.code ++ ")")
          else throw s!"unknown unary operator {op}"
        | [a,b] =>
          let f := match op with
            | "+" => "add" | "-" => "sub" | "*" => "mul"
            | "/" => "div" | "%" => "rem" | _ => ""
          if f != "" then pure ("host::" ++ f ++ "(" ++ a.code ++ ", " ++ b.code ++ ")?")
          else pure ("(" ++ a.code ++ " " ++ op ++ " " ++ b.code ++ ")")
        | _ => throw "invalid operator arity"
      return ⟨code, ty, false⟩
    | .call id _ types args => renderCall go c id types args
    | _ => throw "expected Core expression"

def renderExpr (c : Typing) (t : Tree) (borrow : Bool) : Except String Rendered :=
  renderExprFuel 4096 c t borrow

end Ral.ProofNative.Source
