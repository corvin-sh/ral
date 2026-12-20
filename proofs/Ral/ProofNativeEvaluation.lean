namespace Ral.ProofNative.Source.Atomic

abbrev Callee := String → Decl → M Val

private def actual (go : Tree → M Val) (mode : String) (t : Tree) : M Val := do
  if mode == "exclusive" then return .address (← place t)
  if mode == "shared" then
    if let .atom "Bytes" text := t then return staticBytes text
  go t

private def call (p : Primitives) (units : List UnitSource) (owner : String) (run : Callee)
    (go : Tree → M Val) (id : String) (types : List String) (args : List Tree) : M Val := do
  if builtinNames.contains id then
    let mutating := ["append_to","push_to","set_at","append_bytes_to","pop","truncate"].contains id
    let vs ← args.zipIdx.mapM fun (a,i) => do
      if let .atom "Bytes" text := a then
        if id == "equal" || id == "compare" || (id == "append_bytes_to" && i == 1) ||
           (i == 0 && ["length","fail","write","get","slice"].contains id) then
          return staticBytes text
      if mutating && i == 0 then return .address (← place a)
      go a
    return ← builtin p id (if id == "seq" then types.map rustType else types) vs
  if isCase ⟨units,owner,[],""⟩ id then
    return .tag (splitLast id).2 (← args.mapM go).head?
  let d ← checked (resolveFn units owner id)
  unless d.params.length == args.length do throw "model: arity mismatch"
  let evalArgs := (args.zip d.params).map fun (t,param) => toAction (actual go param.access t)
  let target := (splitLast (qualify owner id)).1
  fromAction (p.call (d.params.map Parameter.name) evalArgs fun frame => activate frame (run target d))

private def expr (p : Primitives) (units : List UnitSource) (owner : String) (run : Callee) :
    Nat → Tree → M Val
  | 0, _ => throw "model: expression depth"
  | n+1, t => do
    let go := expr p units owner run n
    match t with
    | .atom "Int" s =>
      let some i := s.toInt? | throw "model: invalid integer"
      if i.toInt64.toInt != i then throw "model: integer outside i64"
      return .int i.toInt64
    | .atom "Bool" s => return .flag (s == "true")
    | .atom "Bytes" s => copyBytes s.utf8ByteSize s.toUTF8
    | .name _ => fetch (← place t)
    | .field base f =>
      if let some (root,fs) := rustPlace base then
        if ((← get).names.lookup root).isNone && isCase ⟨units,owner,[],""⟩ (String.intercalate "." (root :: fs ++ [f])) then
          return .tag f none
      field (← go base) f
    | .borrow false (.atom "Bytes" s) => return staticBytes s
    | .borrow false e => go e
    | .construct _ names ts => return .record (names.zip (← ts.mapM go))
    | .operator "-" [t'] =>
      let .int x ← go t' | throw "model: expected int"
      calculate p "neg" x 0
    | .operator "!" [t'] =>
      let .flag x ← go t' | throw "model: expected bool"
      return .flag (!x)
    | .operator op [l,r] =>
      let a ← go l
      if op == "&&" then
        if let .flag false := a then return .flag false
      if op == "||" then
        if let .flag true := a then return .flag true
      binary p op a (← go r)
    | .call id _ types args => call p units owner run go id types args
    | _ => throw "model: invalid expression"

private def select (v : Val) (arms : List Tree) : M (Fin arms.length) := do
  let .tag tag value := v | throw "model: expected tag"
  for h : i in [:arms.length] do
    if let .arm pattern binder _ := arms[i] then
      if (splitLast pattern).2 == tag then
        if let some name := binder then
          let some x := value | throw "model: missing payload"
          localValue name x
        return ⟨i,h.upper⟩
  throw "model: unmatched constructor"

private def respond (go : Tree → M Val) : (op : Control.Request) → M (Control.Reply Val op)
  | .tick => tick
  | .enterScope => modify fun s => {s with scopes := (s.names,s.cells.size) :: s.scopes}
  | .leaveScope => do
    let (env,size) :: more := (← get).scopes | throw "model: scope underflow"
    modify fun s => {s with names := env, cells := s.cells.shrink size, scopes := more}
  | .index name i => localValue name (length i)
  | .result e => do
    let v ← go e
    modify fun s => {s with returning := some v}
    return v
  | .count e => do
    let .int i ← go e | throw "model: expected signed limit"
    bound i
  | .test e => do
    let .flag b ← go e | throw "model: expected condition"
    return b
  | .select e arms => do select (← go e) arms
  | .statement t => do
    match t with
    | .decl name _ value => localValue name (← go value)
    | .discard e => discard (go e)
    | .assign target value =>
      let x ← go value
      commit (← place target) x
    | _ => throw "model: invalid simple statement"

def host (p : Primitives) (units : List UnitSource) (owner : String) (run : Callee) : Control.Host Val World :=
  fun op => toAction do
    let answer ← respond (expr p units owner run 4096) op
    -- At a request boundary the only pending result containing owners is
    -- recorded in `returning`. A suspended caller's operands are protected.
    match op with
    | .tick | .index .. | .enterScope | .result .. => pure ()
    | _ => set (← checked (Lifetime.collect (← get)))
    return answer

/-- Depth is a model resource, not a Core exception. The driver refuses
an exhausted model rather than treating it as a native failure. -/
def execute (p : Primitives) (units : List UnitSource) : Nat → Callee
  | 0, _, _ => throw "model: call depth"
  | fuel+1, owner, d => do
    let code ← checked (Control.entry Val d.body)
    let h := host p units owner (execute p units fuel)
    let .returned x ← fromAction (Control.eval h code.val) | throw "model: missing return"
    return x

/-- Unlike the general open-host theorem, no agreement of expression or
callee oracles is assumed here. Both sides resolve and run the actual
callee body with the remaining depth. Shared clauses (including IO) are
model definitions, not a specification of the external system. -/
theorem execution_agrees (units : List UnitSource) (fuel : Nat) :
    execute machine units fuel = execute reference units fuel := by
  rw [primitives_agree]

def Refines (units : List UnitSource) (owner : String) (d : Decl) : Prop :=
  ∀ fuel (w : World), ∃ program, Control.entry Val d.body = .ok program ∧
    let src := host reference units owner (execute reference units fuel)
    let dst := host machine units owner (execute machine units fuel)
    (∃ t out, Control.Steps dst ⟨program.val,[],w⟩ t ∧ Control.Terminal t out ∧ Control.Complete out) ∧
    ∀ t out, Control.Steps dst ⟨program.val,[],w⟩ t → Control.Terminal t out →
      Control.eval src program.val w = out

theorem entry_agrees (units : List UnitSource) (owner : String) (d : Decl) (ok : Admits d) :
    Refines units owner d := by
  obtain ⟨p,hp⟩ := ok
  intro fuel w
  refine ⟨p,hp,?_⟩
  dsimp only
  rw [execution_agrees,primitives_agree]
  obtain ⟨t,out,steps,term,done,_⟩ := Control.finishes
    (host reference units owner (execute reference units fuel)) w p.val p.property
  exact ⟨⟨t,out,steps,term,done⟩,fun _ _ h t => Control.refinement h t⟩

open Lean (Json toJson)

def observe (units : List UnitSource) (layouts : Storage.Table) (failGrowth : Option Nat)
    (input : ByteArray) : Except String Json := do
  let some root := units.getLast? | throw "model: missing root"
  let d ← resolveFn units root.owner "main"
  let (r,s) := toAction (execute machine units 256 root.owner d) {input, layouts, arena := {failGrowth}, calls := 1}
  let (value,err) ← match r with
    | .ok (.int x) => pure (toJson x.toInt, Json.null)
    | .error msg => do
      if msg.startsWith "model:" then throw msg
      pure (Json.null, toJson msg)
    | _ => throw "model: non-integer main"
  let exitReleases := (Pool.keys s.arena.pool).length
  let s := Lifetime.finish s
  let pool := s.arena.pool
  unless pool.issued == pool.freed && (Pool.keys pool).isEmpty && s.images.isEmpty do
    throw "model: unbalanced allocation lifetime"
  return Json.mkObj [("result",value),("error",err),("stdout",toJson (s.output.data.toList.map UInt8.toNat)),
    ("ticks",toJson s.ticks),("calls",toJson s.calls),("arithmetic",toJson s.arithmetic),
    ("loads",toJson s.loads),("stores",toJson s.stores),("growth_attempts",toJson s.arena.attempts),
    ("relocations",toJson s.arena.moved),("arena_bytes",toJson (pool.next-8)),
    ("allocations",toJson pool.issued),("releases",toJson pool.freed),("reuses",toJson pool.reused),
    ("exit_releases",toJson exitReleases),("live_blocks",toJson (Pool.keys pool).length),
    ("encoded_bytes",toJson s.encoded),("decoded_bytes",toJson s.decoded)]

end Ral.ProofNative.Source.Atomic
