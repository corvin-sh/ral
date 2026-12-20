namespace Ral.ProofNative.Source

abbrev Span := Nat × Nat

structure Actual where
  ty : String
  access : String
  place : Option String
  events : Span
  deriving Repr, DecidableEq

/-- Source-observable part of v2. Backend hashes and dependency digests are
not syntax. In particular a write in v2 has no source line field. -/
inductive Event where
  | call (callee : String) (line : Nat) (args : List Actual) (result : String)
  | write (op target : String)
  | collection (op : String) (line : Nat) (ty : String)
  | mutation (op : String) (line : Nat) (target item : String) (index value : Span) (steps : List Nat)
  deriving Repr, DecidableEq

structure Scope where
  units : List UnitSource
  owner : String
  locals : List (String × String)
  subject : String := ""

private def splitLast (id : String) : String × String :=
  let parts := id.splitOn "."
  (String.intercalate "." parts.dropLast, parts.getLast?.getD "")

private def lookupDecl (s : Scope) (id : String) : Option Decl := do
  let (m, n) := splitLast (qualify s.owner id)
  let u ← s.units.find? (·.owner == m)
  u.functions.find? (·.name == n)

private def variantCases (s : Scope) (ty : String) : Option (List (String × Option String)) := do
  let (m, n) := splitLast ty
  let u ← s.units.find? (·.owner == m)
  u.variants.lookup n

private def fieldType (s : Scope) (ty field : String) : Option String := do
  let (m, n) := splitLast ty
  let u ← s.units.find? (·.owner == m)
  let fields ← u.records.lookup n
  fields.lookup field

private def isCase (s : Scope) (id : String) : Bool :=
  let (base, _) := splitLast id
  !base.isEmpty && (variantCases s (qualify s.owner base)).isSome

private def innerType (ty : String) : String :=
  ((ty.dropWhile (· != '[')).drop 1 |>.dropEnd 1).toString

private def payload (s : Scope) (pattern : String) : String := Id.run do
  let (family, tag) := splitLast pattern
  if family == "Option" then return innerType s.subject
  if family == "Result" then
    let both := innerType s.subject
    let mut depth := 0
    let mut pos := 0
    for c in both.toList do
      if depth == 0 && c == ',' then
        return if tag == "Ok" then (both.take pos).toString else (both.drop (pos+1)).toString
      if c == '[' then depth := depth + 1
      if c == ']' then depth := depth - 1
      pos := pos + 1
    return ""
  return (((variantCases s (qualify s.owner family)).getD []).lookup tag).join.getD ""

/-- Only reconstruct types needed to project sequence reads and case binders.
This is not a second type or ownership checker. Unknowns cannot justify `at`. -/
private def typeOfTree (s : Scope) : Nat → Tree → String
  | 0, _ => ""
  | _, .name n => (s.locals.lookup n).getD ""
  | _, .atom t _ | _, .construct t _ _ => t
  | n+1, .field b f => (fieldType s (typeOfTree s n b) f).getD ""
  | n+1, .borrow _ b => typeOfTree s n b
  | n+1, .call id _ types args =>
    let t := (types.head?).getD ""
    match id, args with
    | "at", a :: _ => innerType (typeOfTree s n a)
    | "seq", _ | "append", _ | "replace", _ => "Seq[" ++ t ++ "]"
    | "pop", _ | "fail", _ => t
    | "some", _ | "none", _ => "Option[" ++ t ++ "]"
    | "ok", _ | "err", _ => "Result[" ++ String.intercalate "," types ++ "]"
    | _, _ => ((lookupDecl s id).map (·.result)).getD ""
  | _, _ => ""

private def place (s : Scope) : Tree → Option String
  | .name id => if (s.locals.lookup id).isSome then some id else none
  | .borrow _ t => place s t
  | .field t f => (place s t).map (· ++ "." ++ f)
  | _ => none

/-- A field of a borrowed indexed element protects the whole sequence, not
an invented disjoint field of that sequence. -/
private def loanRoot (s : Scope) : Nat → Tree → Option String
  | 0, _ => none
  | n+1, .borrow _ b | n+1, .call "at" _ _ (b :: _) => loanRoot s n b
  | n+1, .field b f => (place s (.field b f)).orElse fun _ => loanRoot s n b
  | _, t => place s t

private def arguments (s : Scope) : List Parameter → List Tree → List Span → Except String (List Actual)
  | [], [], [] => .ok []
  | p :: ps, t :: ts, r :: rs => do
    let dst := if p.access == "shared" then loanRoot s 4096 t else place s t
    if p.access == "exclusive" && dst.isNone then throw "exclusive argument without a place"
    return ⟨p.ty, p.access, dst, r⟩ :: (← arguments s ps ts rs)
  | _, _, _ => .error "source call arity mismatch"

private def silent : List String :=
  ["read", "arg", "arg_count", "length", "slice", "equal", "compare", "sha256", "write",
   "host_stderr", "host_read", "host_read_output", "host_write_new", "host_mkdir_new",
   "host_mkdir_parents", "host_run_dir", "host_self_sha256", "host_self_path", "host_stamp",
   "host_source_root", "host_output_root", "host_source_path", "host_install_executable",
   "host_run", "fail", "some", "none", "ok", "err"]

private def destination (s : Scope) (args : List Tree) : Except String String :=
  match args.head?.bind (place s) with
  | some dst => .ok dst
  | none => .error "source write without a place"

/-- Local event rule for one node. No compiler events, callee IDs or operand
counts are inputs. Spans are the exact child intervals from the traversal. -/
def emit (s : Scope) (t : Tree) (ranges : List Span) : Except String (List Event) := do
  match t with
  | .assign (.field b f) _ => return [.write "assign" (← destination s [.field b f])]
  | .call id line types args =>
    if silent.contains id || isCase s id then return []
    let ty := types.head?.getD ""
    match id with
    | "bytes" | "get" | "push" => return [.collection id line "Bytes"]
    | "seq" | "append" | "replace" => return [.collection id line ("Seq[" ++ ty ++ "]")]
    | "at" =>
      let seq := (args.head?.map (typeOfTree s 1024)).getD ""
      unless seq.startsWith "Seq[" do throw s!"line {line}: unresolved sequence type"
      return [.collection id line seq]
    | "pop" | "truncate" | "append_bytes_to" => return [.write id (← destination s args)]
    | "set_at" | "append_to" | "push_to" =>
      let dst ← destination s args
      match id, ranges with
      | "set_at", [_, i, v] => return [.mutation id line dst ty i v [1,2,3,5]]
      | "append_to", [_, v] => return [.mutation id line dst ty (v.1,v.1) v [1,3,4]]
      | "push_to", [_, v] => return [.mutation id line dst "Int" (v.1,v.1) v [1,3,6]]
      | _, _ => throw "source mutation arity mismatch"
    | _ =>
      let some d := lookupDecl s id | throw s!"line {line}: unresolved call {id}"
      return [.call (qualify s.owner id) line (← arguments s d.params args ranges) d.result]
  | _ => return []

def children : Tree → List Tree
  | .atom _ _ | .name _ | .jump _ => []
  | .field b _ | .borrow _ b | .decl _ _ b | .arm _ _ b | .ret b | .discard b => [b]
  | .block ts | .operator _ ts | .construct _ _ ts | .call _ _ _ ts => ts
  | .cond test yes no => [test,yes,no]
  | .bounded _ limit body => [limit,body]
  | .assign lhs rhs => [lhs, rhs]
  | .branch test arms => test :: arms

def inside (s : Scope) : Tree → Scope
  | .branch t _ => { s with subject := typeOfTree s 1024 t }
  | .arm pattern (some id) _ => { s with locals := (id, payload s pattern) :: s.locals }
  | _ => s

def following (s : Scope) : Tree → Scope
  | .decl id ty _ => { s with locals := (id,ty) :: s.locals }
  | _ => s

end Ral.ProofNative.Source
