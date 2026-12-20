namespace Ral.ProofNative.Source

/- Synthesize first, then interpret a value in the context of its consumer.
A field projection is not a read of the entire record. A borrowed element
of `at` is not a new local: it keeps the original sequence loan alive. -/
structure Inferred where
  ty : String
  flow : Flow := .seq []
  path : List String := []
  direct : Bool := false
  borrowed : Bool := false
  -- A byte literal can become either an owned buffer or a static slice.
  byteLiteral : Bool := false
  writable : Bool := false
  projected : Bool := false
  request : Option Bool := none

structure Typing where
  units : List UnitSource
  owner : String
  result : String
  locals : List Parameter
  subject : Option Inferred := none

private def Typing.scope (c : Typing) : Scope :=
  ⟨c.units, c.owner, [], (c.subject.map (·.ty)).getD ""⟩

private def copyTy (ty : String) : Bool := ty == "Int" || ty == "Bool"

private def doneFlow (f : Flow) : Inferred := {ty := "", flow := f}

private def takeValue (v : Inferred) : Except String Flow := do
  if v.request.isSome then throw "borrow outside a borrowed argument"
  if !copyTy v.ty && v.borrowed then throw s!"cannot move borrowed {v.ty}"
  if v.path.isEmpty then return v.flow
  return .seq [v.flow, if copyTy v.ty then .read v.path else .consume v.path]

private def lend (v : Inferred) (mode : String) (body : Flow) : Except String Flow := do
  let exclusive := mode == "exclusive"
  if let some requested := v.request then
    if requested != exclusive then throw "borrow mode mismatch"
  else if exclusive then
    unless v.borrowed && v.path.length == 1 && !v.projected do throw "explicit &mut required"
  else if mode == "shared" && !v.borrowed && !v.projected && !v.byteLiteral then
    throw "explicit & required for owned argument"
  if exclusive && (!v.writable || v.path.isEmpty) then throw "exclusive loan requires writable place"
  return .seq [v.flow, if v.path.isEmpty then body else .hold exclusive v.path body]

private def actualFlow : List Inferred → List (String × String) → Except String Flow
  | [], [] => .ok (.seq [])
  | v :: vs, (_, mode) :: ps => do
    let tail ← actualFlow vs ps
    if mode == "copy" || mode == "move" then return .seq [← takeValue v, tail]
    unless ["shared", "implicit", "exclusive"].contains mode do throw "unknown access mode"
    lend v mode tail
  | _, _ => .error "argument count mismatch"

private def caseSig (c : Typing) (family tag : String) : Except String Signature := do
  let full := qualify c.owner family
  unless validType c.units c.owner full do throw s!"invisible variant {full}"
  let some cases := variantCases c.scope full | throw s!"unknown variant {full}"
  let some param := cases.lookup tag | throw s!"unknown case {tag}"
  return ⟨param.toList.map (fun t => (t, if copyTy t then "copy" else "move")), full⟩

def signatureOf (c : Typing) (id : String) (types args : List String) : Except String Signature := do
  unless types.all (validType c.units c.owner) do throw s!"unresolved type argument to {id}"
  if let some sig := builtinSig id types args then return ← sig
  unless types.isEmpty do throw s!"unexpected type arguments to {id}"
  if isCase c.scope id then
    let (family,tag) := splitLast id
    return ← caseSig c family tag
  let d ← resolveFn c.units c.owner id
  return ⟨d.params.map (fun p => (p.ty,p.access)),d.result⟩

private def callRule (c : Typing) (id : String) (types : List String) (vs : List Inferred) :
    Except String Inferred :=
  let args := vs.map (·.ty)
  match signatureOf c id types args with
  | .error msg => .error msg
  | .ok sig =>
    if sig.params.map Prod.fst = args then
      match actualFlow vs sig.params with
      | .error msg => .error msg
      | .ok f =>
        let ref := id == "at" && !copyTy sig.result
        .ok {ty := sig.result, flow := f, borrowed := ref,
             path := if ref then (vs.head?.map (·.path)).getD [] else []}
    else .error s!"argument types {args} do not match {sig.params.map Prod.fst}"

private def opType (op : String) (args : List String) : Except String String := do
  match args with
  | ["Int"] => if op == "-" then return "Int"
  | ["Bool"] => if op == "!" then return "Bool"
  | ["Int", "Int"] =>
    if ["+", "-", "*", "/", "%"].contains op then return "Int"
    if ["==", "!=", "<", ">", "<=", ">="].contains op then return "Bool"
  | ["Bool", "Bool"] => if ["&&", "||", "==", "!="].contains op then return "Bool"
  | _ => pure ()
  throw s!"invalid operands {args} for {op}"

private def fieldTy (c : Typing) (ty field : String) : Except String String := do
  if ty == "Process" then
    if field == "status" then return "Int"
    if field == "stdout" || field == "stderr" then return "Bytes"
  let some t := fieldType c.scope ty field | throw s!"unknown field {ty}.{field}"
  return t

private def recordRule (c : Typing) (ty : String) (names : List String) (vs : List Inferred) :
    Except String Inferred := do
  unless validType c.units c.owner ty do throw s!"unknown or invisible record {ty}"
  let (m,n) := splitLast ty
  let some u := c.units.find? (·.owner == m) | throw s!"unknown module {m}"
  let some fs := u.records.lookup n | throw s!"not a record: {ty}"
  unless names.length == fs.length && names.length == vs.length && names.Nodup do
    throw s!"missing or duplicate field of {ty}"
  for (field,v) in names.zip vs do
    unless fs.lookup field == some v.ty do throw s!"wrong field {ty}.{field}: {v.ty}"
  return {ty, flow := .seq (← vs.mapM takeValue)}

private def familyOf (ty : String) : String :=
  if ty.startsWith "Option[" then "Option" else if ty.startsWith "Result[" then "Result" else ty

private def tagsOf (c : Typing) (ty : String) : List String :=
  match familyOf ty with
  | "Option" => ["Some", "None"]
  | "Result" => ["Ok", "Err"]
  | _ => ((variantCases c.scope ty).getD []).map Prod.fst

private def subjectLoan (v : Inferred) : Bool := v.borrowed || v.projected

private def bindName (c : Typing) (name ty access : String) : Except String Typing := do
  if c.locals.any (·.name == name) then throw s!"duplicate local {name}"
  return {c with locals := ⟨name,ty,access⟩ :: c.locals}

private def enterArm (c : Typing) (pattern : String) (binder : Option String) : Except String Typing := do
  let some v := c.subject | throw "arm outside match"
  let (family,tag) := splitLast pattern
  let full := if family == "Result" || family == "Option" then family else qualify c.owner family
  unless full == familyOf v.ty && (tagsOf c v.ty).contains tag do throw s!"invalid pattern {pattern} for {v.ty}"
  let t := if full == "Option" && tag == "None" then "" else payload c.scope pattern
  match binder with
  | none =>
    unless t.isEmpty do throw "missing payload binder"
    return c
  | some name =>
    if t.isEmpty then throw "unexpected payload binder"
    bindName c name t (if subjectLoan v then "shared" else "move")

private def matchFlow (c : Typing) (v : Inferred) (arms : List Tree) (vs : List Inferred) : Except String Flow := do
  if v.request.isSome then throw "borrow syntax in match"
  let expected := tagsOf c v.ty
  let present := arms.filterMap fun a => match a with
    | .arm pattern _ _ => some (splitLast pattern).2
    | _ => none
  unless !expected.isEmpty && present.length == expected.length && expected.all present.contains do
    throw s!"non-exhaustive or duplicate match on {v.ty}"
  let body := Flow.choice (vs.map (·.flow))
  if subjectLoan v then return ← lend v "implicit" body
  return .seq [← takeValue v,body]

private def fieldFamily (c : Typing) (base : Tree) : Option String := do
  let (root,family) ← match base with
    | .name n => some (n,n)
    | .field (.name m) n => some (m,m ++ "." ++ n)
    | _ => none
  guard (!c.locals.any (·.name == root))
  guard (variantCases c.scope (qualify c.owner family)).isSome
  return family

/-- The qualifier in `Color.Red` is a type, not a local expression. -/
def operands (c : Typing) (t : Tree) : List Tree :=
  match t with
  | .field b _ => if (fieldFamily c b).isSome then [] else [b]
  | _ => children t

private def assignFlow (lhs rhs : Inferred) : Except String Flow := do
  let root :: rest := lhs.path | throw "assignment requires a local path"
  unless lhs.writable && lhs.ty == rhs.ty do throw "assignment type or permission mismatch"
  if rest.isEmpty then
    if lhs.borrowed then throw "cannot rebind a borrowed parameter"
    return .seq [← takeValue rhs, .reset root]
  unless copyTy lhs.ty do throw "field assignment requires scalar"
  return .seq [.read lhs.path, ← takeValue rhs, .write lhs.path]

private def returnRule (c : Typing) (v : Inferred) : Except String Inferred :=
  if v.ty = c.result then do return doneFlow (.seq [← takeValue v, .stop])
  else .error s!"expected return {c.result}, got {v.ty}"

/-- Start a lexical lifetime at its declaration, not at block entry:
an earlier inner block may already have used and dropped the same name. -/
private def blockFlows : List Tree → List Inferred → Except String (List Flow)
  | [], [] => .ok []
  | t :: ts, v :: vs => do
    let tail ← blockFlows ts vs
    match t with
    | .decl n _ _ => return [v.flow, .scoped [n] (.seq tail)]
    | _ => return v.flow :: tail
  | _, _ => .error "incomplete block derivation"

private def localName (c : Typing) (n : String) : Except String Inferred :=
  match c.locals.find? (·.name == n) with
  | none => .error s!"unbound local {n}"
  | some p => .ok {ty := p.ty, path := [n], direct := true, writable := p.access != "shared",
                   borrowed := p.access == "exclusive" || p.access == "shared"}

/-- Non-recursive rules. No result type, place, mode or flow is read from the packet. -/
private def localRule (c : Typing) (t : Tree) (vs : List Inferred) : Except String Inferred := do
  match t, vs with
  | .atom ty _, [] => return {ty, byteLiteral := ty == "Bytes"}
  | .name n, [] => localName c n
  | .field base tag, [] =>
    let some family := fieldFamily c base | throw "missing field base"
    let sig ← caseSig c family tag
    unless sig.params.isEmpty do throw s!"missing payload for {tag}"
    return {ty := sig.result}
  | .field _ field, [b] =>
    if b.request.isSome then throw "borrowed expression is not a field base"
    let ty ← fieldTy c b.ty field
    let path := if b.direct then b.path ++ [field] else b.path
    return {ty, flow := b.flow, path, direct := b.direct, projected := true,
            writable := b.writable && b.ty != "Process", borrowed := b.borrowed || !b.direct}
  | .borrow mutability _, [v] =>
    if v.request.isSome then throw "nested borrow syntax"
    return {v with request := some mutability}
  | .operator op _, args =>
    let ty ← opType op (args.map (·.ty))
    let fs ← args.mapM takeValue
    if let [a,b] := fs then
      if op == "&&" || op == "||" then return {ty,flow := .seq [a, .choice [b, .seq []]]}
    return {ty,flow := .seq fs}
  | .call id _ types _, args => callRule c id types args
  | .construct ty names _, args => recordRule c ty names args
  | .decl n ty _, [v] =>
    unless validType c.units c.owner ty && ty == v.ty do throw s!"invalid initializer {n}: {ty} from {v.ty}"
    return doneFlow (← takeValue v)
  | .assign _ _, [lhs,rhs] => return doneFlow (← assignFlow lhs rhs)
  | .ret _, [v] => returnRule c v
  | .discard _, [v] => return doneFlow (← takeValue v)
  | .block statements, xs => return doneFlow (.seq (← blockFlows statements xs))
  | .cond _ _ _, [test,yes,no] =>
    unless test.ty == "Bool" do throw "condition requires Bool"
    return doneFlow (.seq [← takeValue test, .choice [yes.flow,no.flow]])
  | .bounded binder _ _, [limit,body] =>
    unless limit.ty == "Int" do throw "loop bound requires Int"
    return doneFlow (.seq [← takeValue limit, .loop (.scoped binder.toList body.flow)])
  | .jump _, [] => return doneFlow .jump
  | .branch _ arms, v :: branches => return doneFlow (← matchFlow c v arms branches)
  | .arm _ binder _, [body] => return doneFlow (.scoped binder.toList body.flow)
  | _, _ => throw "malformed Core node"

private def enterTree (c : Typing) : Tree → Except String Typing
  | .arm pattern binder _ => enterArm c pattern binder
  | _ => .ok c

/-- Only siblings in a block see a declaration. Neither the initializer
nor the bound of a for-loop sees the name it introduces. -/
private def advanceTree (c : Typing) (parent : Tree) (i : Nat) (child : Tree) (v : Inferred) :
    Except String Typing :=
  match parent, i, child with
  | .block _, _, .decl name ty _ => bindName c name ty "move"
  | .bounded (some name) _ _, 0, _ => bindName c name "Int" "copy"
  | .branch _ _, 0, _ => .ok {c with subject := some v}
  | _, _, _ => .ok c

mutual
  inductive Typed : Typing → Tree → Inferred → Prop where
    | node {c t inner vs v}
        (enter : enterTree c t = .ok inner)
        (args : TypedList inner t 0 (operands c t) vs)
        (rule : localRule c t vs = .ok v) : Typed c t v
  inductive TypedList : Typing → Tree → Nat → List Tree → List Inferred → Prop where
    | nil {c parent i} : TypedList c parent i [] []
    | cons {c parent i t ts v vs next}
        (head : Typed c t v)
        (step : advanceTree c parent i t v = .ok next)
        (tail : TypedList next parent (i+1) ts vs) :
        TypedList c parent i (t :: ts) (v :: vs)
end

/-- A local expression cannot synthesize a fresh type or turn a shared
binding into a writable place. Bindings come only from the lexical context. -/
theorem local_typed {c name v} (h : Typed c (.name name) v) :
    ∃ p ∈ c.locals, p.name = name ∧ p.ty = v.ty ∧
      (p.access = "shared" → v.writable = false) := by
  cases h with
  | @node _ _ inner vs _ _ args rule =>
    change TypedList inner (.name name) 0 [] vs at args
    cases args
    change localName c name = .ok v at rule
    cases hp : c.locals.find? (·.name == name) with
    | none => simp [localName,hp] at rule
    | some p =>
      simp only [localName,hp,Except.ok.injEq] at rule
      subst v
      have found := List.find?_some hp
      exact ⟨p,List.mem_of_find?_eq_some hp,beq_iff_eq.mp found,rfl,by intro hx; simp [hx]⟩

/-- Inverting a call yields its declaration/intrinsic signature, the
derivations for the actual arguments and exact pointwise type equality. -/
theorem call_typed {c id line types args v} (h : Typed c (.call id line types args) v) :
    ∃ vs sig, TypedList c (.call id line types args) 0 args vs ∧
      signatureOf c id types (vs.map Inferred.ty) = .ok sig ∧
      sig.params.map Prod.fst = vs.map Inferred.ty ∧ v.ty = sig.result := by
  cases h with
  | @node _ _ inner vs _ enter actuals rule =>
    change Except.ok c = Except.ok inner at enter
    cases enter
    change callRule c id types vs = .ok v at rule
    unfold callRule at rule
    dsimp only at rule
    cases hs : signatureOf c id types (vs.map Inferred.ty) with
    | error => simp [hs] at rule
    | ok sig =>
      by_cases eq : sig.params.map Prod.fst = vs.map Inferred.ty
      · cases hf : actualFlow vs sig.params with
        | error => simp [hs,eq,hf] at rule
        | ok f =>
          simp only [hs,eq,ite_true,hf,Except.ok.injEq] at rule
          exact ⟨vs,sig,actuals,hs,eq,by rw [← rule]⟩
      · simp [hs,eq] at rule

theorem return_typed {c expr v} (h : Typed c (.ret expr) v) :
    ∃ value, Typed c expr value ∧ value.ty = c.result := by
  cases h with
  | @node _ _ inner vs _ enter actuals rule =>
    change Except.ok c = Except.ok inner at enter
    cases enter
    change TypedList c _ 0 [expr] vs at actuals
    cases actuals with
    | @cons _ _ _ _ _ x _ _ typed _ tail =>
      cases tail
      change returnRule c x = .ok v at rule
      by_cases eq : x.ty = c.result
      · exact ⟨x,typed,eq⟩
      · simp [returnRule,eq] at rule

private abbrev Infer := (c : Typing) → (t : Tree) → Except String {v // Typed c t v}

private def inferChildren (go : Infer) (parent : Tree) (c : Typing) (i : Nat) :
    (ts : List Tree) → Except String {vs // TypedList c parent i ts vs}
  | [] => .ok ⟨[], .nil⟩
  | t :: ts => do
    let ⟨v,h⟩ ← go c t
    match ha : advanceTree c parent i t v with
    | .error msg => throw msg
    | .ok next =>
      let ⟨vs,hs⟩ ← inferChildren go parent next (i+1) ts
      return ⟨v :: vs, .cons h ha hs⟩

private def inferTree : Nat → Infer
  | 0 => fun _ _ => .error "type derivation depth exceeded"
  | fuel+1 => fun c t => do
    match he : enterTree c t with
    | .error msg => throw msg
    | .ok inner =>
      let ⟨vs,hs⟩ ← inferChildren (inferTree fuel) t inner 0 (operands c t)
      match hr : localRule c t vs with
      | .error msg =>
        match t with
        | .call id line _ _ => throw s!"line {line}: {id}: {msg}"
        | _ => throw msg
      | .ok v => return ⟨v, .node he hs hr⟩

def StaticDecl (units : List UnitSource) (owner : String) (d : Decl) : Prop :=
  ∃ v, Typed ⟨units,owner,d.result,d.params,none⟩ d.body v ∧ Owned v.flow ∧
    Control.Executable d ∧ Atomic.Admits d

private def certifyDecl (units : List UnitSource) (owner : String) (d : Decl) :
    Except String (PLift (StaticDecl units owner d)) := do
  let ⟨v,typed⟩ ← inferTree 4096 ⟨units,owner,d.result,d.params,none⟩ d.body
  let ⟨owned⟩ ← certifyFlow v.flow
  match hc : Control.entry (Control.ResultOf d) d.body with
  | .error msg => throw s!"control: {msg}"
  | .ok p =>
    match ha : Control.entry Atomic.Val d.body with
    | .error msg => throw s!"atomic entry: {msg}"
    | .ok a => return ⟨⟨v,typed,owned,⟨p,hc⟩,a,ha⟩⟩

def certifyDecls (units : List UnitSource) :
    (ds : List (String × Decl)) →
      Except String (PLift (∀ p ∈ ds, StaticDecl units p.1 p.2))
  | [] => .ok ⟨by simp⟩
  | (owner,d) :: ds => do
    match certifyDecl units owner d with
    | .error msg => throw s!"{owner}.{d.name}: {msg}"
    | .ok ⟨h⟩ =>
      let ⟨tail⟩ ← certifyDecls units ds
      return ⟨by
        intro p hp
        rcases List.mem_cons.mp hp with rfl | rest
        · exact h
        · exact tail p rest⟩

end Ral.ProofNative.Source
