namespace Ral.ProofNative.Source.Atomic

def Admits (d : Decl) : Prop := ∃ program, Control.entry Val d.body = .ok program

abbrev M := EStateM String World
abbrev Action := Invocation.Action Val World
abbrev Frame := List (String × Val)

/-- The only differences between the two evaluators. The reference uses
mathematical Int, lists and direct calls. The target uses checked i64,
indexed arrays and explicit argument/activation frames. -/
structure Primitives where
  arith : String → Int64 → Int64 → Except String Int64
  load : {α : Type} → Storage.Buffer → Array α → Int64 → Except String α
  store : Storage.Buffer → Array Val → Int64 → Val → Except String Nat × Array Val
  call : List String → List Action → (Frame → Action) → Action

def reference : Primitives where
  arith op a b := (Arithmetic.spec op a.toInt b.toInt).map Int.toInt64
  load _ xs i := Access.read xs.toList i.toInt
  store _ xs i v := let pair := Access.write xs.toList i.toInt v; (pair.1, pair.2.toArray)
  call := Invocation.invoke

def machine : Primitives where
  arith := Arithmetic.machine
  load := Storage.load
  store := Storage.store
  call := Invocation.machine

theorem primitives_agree : machine = reference := by
  have arith : machine.arith = reference.arith := by
    funext op a b
    change Arithmetic.machine op a b = (Arithmetic.spec op a.toInt b.toInt).map Int.toInt64
    rw [← Arithmetic.agreement]
    cases Arithmetic.machine op a b with
    | error => rfl
    | ok x => change (Except.ok x : Except String Int64) = .ok x.toInt.toInt64; simp
  have loads : @machine.load = @reference.load := by
    funext α block xs i
    exact Storage.load_agrees block xs i
  have stores : machine.store = reference.store := by
    funext block xs i v
    exact (Storage.store_agrees block xs i v).trans (Access.store_agreement xs i v)
  have calls : machine.call = reference.call := by
    funext params args body
    exact Invocation.agreement params args body
  change Primitives.mk machine.arith machine.load machine.store machine.call = reference
  rw [arith,loads,stores,calls]

def toAction {α : Type} (m : M α) : Invocation.Action α World := fun w =>
  match m w with
  | .ok x s => (.ok x,s)
  | .error msg s => (.error msg,s)

def fromAction {α : Type} (a : Invocation.Action α World) : M α := fun w =>
  match a w with
  | (.ok x,s) => .ok x s
  | (.error msg,s) => .error msg s

def checked {α : Type} : Except String α → M α
  | .ok x => pure x
  | .error msg => throw msg

private def field (v : Val) (name : String) : M Val := do
  let .record fs := v | throw "model: expected record"
  let some x := fs.lookup name | throw s!"model: unknown field {name}"
  return x

private def place : Tree → M Place
  | .name n => do
    let some p := (← get).names.lookup n | throw s!"model: unknown place {n}"
    return p
  | .field t n => do
    let p ← place t
    return {p with fields := p.fields ++ [n]}
  | .borrow _ t => place t
  | _ => throw "model: expected addressable place"

private def rootCell (p : Place) : M Val := do
  let some x := Lifetime.deref (← get) p | throw "model: dead address"
  return x

def project (v : Val) : List String → Option Val
  | [] => some v
  | f :: fs => do
    let .record fields := v | none
    project (← fields.lookup f) fs

private def updated (fields : List (String × Val)) (f : String) (x : Val) :=
  fields.map fun (name,old) => (name, if name == f then x else old)

def replace (v : Val) : List String → Val → Option Val
  | [], x => some x
  | f :: fs, x => do
    let .record fields := v | none
    let next ← replace (← fields.lookup f) fs x
    return .record (updated fields f next)

private theorem lookup_updated (fields : List (String × Val)) (f g : String) (x : Val) :
    (updated fields f x).lookup g =
    (fields.lookup g).map (fun old => if g == f then x else old) := by
  induction fields with
  | nil => rfl
  | cons pair tail ih =>
    obtain ⟨name,old⟩ := pair
    by_cases h : name = g
    · subst name; simp [updated,List.lookup]
    · have diff : (g == name) = false := by simp [Ne.symm h]
      simpa only [updated,List.map_cons,List.lookup,diff] using ih

theorem read_after_replace (v x result : Val) (path : List String)
    (ok : replace v path x = some result) : project result path = some x := by
  induction path generalizing v result with
  | nil => simp [replace] at ok; subst result; rfl
  | cons f fs ih =>
    cases v <;> try simp [replace] at ok
    rename_i fields
    cases hv : fields.lookup f with
    | none => simp [hv] at ok
    | some child =>
      cases hr : replace child fs x with
      | none => simp [hv,hr] at ok
      | some changed =>
        simp [hv,hr] at ok
        subst result
        simpa [project,lookup_updated,hv] using ih child changed hr

/-- Two paths can share arbitrarily many enclosing record fields, but
neither path may be an ancestor of the other. -/
inductive Apart : List String → List String → Prop where
  | fork (h : f ≠ g) : Apart (f :: fs) (g :: gs)
  | deeper (h : Apart fs gs) : Apart (f :: fs) (f :: gs)

theorem sibling_preserved {left right : List String} (apart : Apart left right)
    (v x result : Val) (ok : replace v left x = some result) :
    project result right = project v right := by
  induction apart generalizing v result with
  | @fork f g fs gs diff =>
    cases v <;> try simp [replace] at ok
    rename_i fields
    cases hv : fields.lookup f with
    | none => simp [hv] at ok
    | some child =>
      cases hr : replace child fs x with
      | none => simp [hv,hr] at ok
      | some changed =>
        simp [hv,hr] at ok
        subst result
        cases he : fields.lookup g <;> simp [project,lookup_updated,he,Ne.symm diff]
  | @deeper fs gs f _ ih =>
    cases v <;> try simp [replace] at ok
    rename_i fields
    cases hv : fields.lookup f with
    | none => simp [hv] at ok
    | some child =>
      cases hr : replace child fs x with
      | none => simp [hv,hr] at ok
      | some changed =>
        simp [hv,hr] at ok
        subst result
        simpa [project,lookup_updated,hv] using ih child changed hr

private def guardBuffer (b : Storage.Buffer) (len : Nat) : M Unit := do
  if len > b.capacity || len > b.limit then throw "model: invalid initialized length"
  if b.generation != 0 && !Pool.live (← get).arena.pool b.key then throw "model: dead allocation"
  if b.generation == 0 && b.shape.size > 0 && b.base != 0 && len > 0 then
    throw "model: missing allocation"

private def guardValue : Val → M Unit
  | .seq b xs => guardBuffer b xs.size
  | .bytes b xs => guardBuffer b xs.size
  | _ => pure ()

private def fetch (p : Place) : M Val := do
  let some x := project (← rootCell p) p.fields | throw "model: invalid field path"
  guardValue x
  return x

private def commit (p : Place) (v : Val) : M Unit := do
  let some root := replace (← rootCell p) p.fields v | throw "model: invalid field destination"
  modify fun s => {s with cells := s.cells.setIfInBounds p.slot (p.generation,root)}

private def localValue (name : String) (v : Val) : M Unit := do
  match v with
  | .address p => modify fun s => {s with names := (name,p) :: s.names}
  | _ => modify fun s =>
      let g := s.serial + 1
      {s with names := (name,⟨s.cells.size,g,[]⟩) :: s.names, cells := s.cells.push (g,v), serial := g}

/-- Discard only the callee's new slots. Mutations of borrowed caller slots,
output, consumption of input and failed ticks remain visible on both exits. -/
private def activate (bindings : Frame) (body : M Val) : Action := fun caller =>
  let run : M Val := do
    for (n,v) in bindings do localValue n v
    body
  let (r,s) := toAction run {caller with
    names := [], scopes := [], calls := caller.calls + 1
    floor := caller.arena.pool.issued, returning := none}
  (r, {s with
    names := caller.names, scopes := caller.scopes, cells := s.cells.shrink caller.cells.size
    floor := caller.floor, returning := caller.returning})

theorem activation_restores (bindings : Frame) (body : M Val) (w : World) :
    (activate bindings body w).2.names = w.names ∧ (activate bindings body w).2.scopes = w.scopes :=
  ⟨rfl,rfl⟩

private def tick : M Unit := do
  let n := (← get).ticks
  modify fun s => {s with ticks := n + 1}
  if n >= 20000000 then throw "resource: step budget exhausted"

private def bound (i : Int64) : M Nat := checked (Access.capacity i)

private def length (n : Nat) : Val := .int (Int64.ofNat n)

private def calculate (p : Primitives) (op : String) (a b : Int64) : M Val := do
  modify fun s => {s with arithmetic := s.arithmetic + 1}
  return .int (← checked (p.arith op a b))

private def binary (p : Primitives) (op : String) (a b : Val) : M Val := do
  match a,b with
  | .int x, .int y =>
    match op with
    | "==" => return .flag (x == y)
    | "!=" => return .flag (x != y)
    | "<" => return .flag (x < y)
    | ">" => return .flag (x > y)
    | "<=" => return .flag (x <= y)
    | ">=" => return .flag (x >= y)
    | _ => calculate p op x y
  | .flag x, .flag y =>
    match op with
    | "==" => return .flag (x == y)
    | "!=" => return .flag (x != y)
    | "&&" => return .flag (x && y)
    | "||" => return .flag (x || y)
    | _ => throw "model: boolean operator"
  | _,_ => throw "model: invalid operator arguments"

private def grow (b : Storage.Buffer) (needed : Nat) : M Storage.Buffer := do
  let (result,arena) := Storage.grow b needed (← get).arena
  modify fun s => {s with arena}
  checked result

private def copyBytes (limit : Nat) (xs : ByteArray) : M Val := do
  return .bytes (← grow (Storage.empty limit Storage.byte) xs.size) xs

-- A borrowed byte literal is emitted as a static Rust slice, not a Vec.
private def staticBytes (text : String) : Val :=
  .bytes ⟨text.utf8ByteSize,Storage.byte,text.utf8ByteSize,0,0⟩ text.toUTF8

private def slotsFor (b : Storage.Buffer) (size : Nat) : M Slots := do
  if b.generation == 0 && size == 0 then return #[]
  let some slots := Lifetime.slots (← get) b | throw "model: missing live image"
  if slots.size != size then throw "model: wrong initialized prefix"
  return slots

private def install (old next : Storage.Buffer) (slots : Slots) : M Unit := do
  guardBuffer next slots.size
  modify fun s => {s with images := (next.key,slots) :: s.images.filter (fun pair => pair.1 != old.key)}

private def encodeSlot (x : Val) : M Image.Octets := do
  let some bs := Image.pack 256 x | throw "model: non-storable value or image depth"
  modify fun s => {s with encoded := s.encoded + bs.length}
  return bs

private def readSlot (b : Storage.Buffer) (size i : Nat) (expected : Val) : M Val := do
  if b.shape.size == 0 then return expected
  let slots ← slotsFor b size
  let some x := Lifetime.read b slots i expected | throw "model: uninitialized or mismatched slot image"
  guardValue x
  if h : i < slots.size then
    modify fun s => {s with decoded := s.decoded + slots[i].length}
  return x

private def mutate (p : Primitives) (op : String) (dst : Val) (rest : List Val) : M (Val × Val) := do
  tick
  match op,dst,rest with
  | "set_at", .seq cap xs, [.int i,x] =>
    let (result,ys) := p.store cap xs i x
    let n ← checked result
    if cap.shape.size != 0 then
      let slots ← slotsFor cap xs.size
      install cap cap (slots.setIfInBounds i.toInt.toNat (← encodeSlot x))
    modify fun s => {s with stores := s.stores + 1}
    return (.seq cap ys,length n)
  | "append_to", .seq cap xs, [x] =>
    if xs.size == cap.limit then throw "resource: sequence capacity exhausted"
    if cap.shape.size == 0 then return (.seq cap (xs.push x),length (xs.size+1))
    let slots ← slotsFor cap xs.size
    let next ← grow cap (xs.size+1)
    install cap next (slots.push (← encodeSlot x))
    return (.seq next (xs.push x),length (xs.size+1))
  | "push_to", .bytes cap xs, [.int x] =>
    if x < 0 || x > 255 then throw "bounds: byte outside 0..255"
    if xs.size == cap.limit then throw "resource: byte builder capacity exhausted"
    return (.bytes (← grow cap (xs.size+1)) (xs.push x.toInt.toNat.toUInt8),length (xs.size+1))
  | "pop", .seq cap xs, [] =>
    let (result,ys) := Access.pop xs.toList
    let x ← checked result
    let out ← readSlot cap xs.size (xs.size-1) x
    if cap.shape.size != 0 then install cap cap (← slotsFor cap xs.size).pop
    return (.seq cap ys.toArray,out)
  | "truncate", .seq cap xs, [.int n] =>
    let (result,ys) := Access.truncate xs.toList n
    let size ← checked result
    if size < xs.size && cap.shape.size != 0 then install cap cap ((← slotsFor cap xs.size).shrink size)
    return (.seq cap ys.toArray,length size)
  | "append_bytes_to", .bytes cap xs, [.bytes _ src,.int i,.int n] =>
    if i < 0 then throw "bounds: negative byte range start"
    if n < 0 then throw "bounds: negative byte range length"
    let a := i.toInt.toNat
    let z := a + n.toInt.toNat
    if z > src.size then throw "bounds: invalid byte range"
    let size := xs.size + n.toInt.toNat
    if size > cap.limit then throw "resource: byte builder capacity exhausted"
    return (.bytes (← grow cap size) (xs ++ src.extract a z),length size)
  | _,_,_ => throw s!"model: invalid mutation {op}"

private def inputBytes (cap : Nat) : M Val := do
  let xs := (← get).input
  let mut b := Storage.empty cap Storage.byte
  for i in [:(xs.size + 8191) / 8192] do
    tick
    let n := min xs.size ((i+1)*8192)
    if n > cap then throw "resource: input too large"
    b ← grow b n
  modify fun s => {s with input := .empty}
  tick
  return .bytes b xs

private def builtin (p : Primitives) (id : String) (types : List String) (args : List Val) : M Val := do
  for x in args do guardValue x
  match id,args with
  | "seq", [.int n] =>
    let cap ← bound n
    let [ty] := types | throw "model: missing element type"
    let some shape := (← get).layouts.lookup ty | throw s!"model: missing layout for {ty}"
    let limit ← checked (Allocator.preflight cap shape.size)
    return .seq (Storage.empty limit shape) #[]
  | "bytes", [.int n] => return .bytes (Storage.empty (← bound n) Storage.byte) .empty
  | "read", [.int n] => inputBytes (← bound n)
  | "write", [.bytes _ xs] =>
    if (← get).output.size + xs.size > 1048576 then throw "model: output limit"
    modify fun s => {s with output := s.output ++ xs}
    return length xs.size
  | "fail", [.bytes _ xs] =>
    let some msg := String.fromUTF8? xs | throw "model: non-UTF8 error"
    throw ("source: " ++ msg)
  | "length", [.bytes _ xs] => return length xs.size
  | "length", [.seq _ xs] => return length xs.size
  | "get", [.bytes b xs,.int i] =>
    modify fun s => {s with loads := s.loads + 1}
    return length (← checked (p.load b xs.data i)).toNat
  | "at", [.seq b xs,.int i] =>
    modify fun s => {s with loads := s.loads + 1}
    let x ← checked (p.load b xs i)
    readSlot b xs.size i.toInt.toNat x
  | "slice", [.bytes _ xs,.int i,.int n,.int c] =>
    let ys ← checked (Access.slice xs.data.toList i n c)
    copyBytes c.toInt.toNat ⟨ys.toArray⟩
  | "equal", [.bytes _ xs,.bytes _ ys] => return .flag (xs == ys)
  | "compare", [.bytes _ xs,.bytes _ ys] =>
    return .int (match compare xs.data.toList ys.data.toList with | .lt => -1 | .eq => 0 | .gt => 1)
  | "some", [x] => return .tag "Some" (some x)
  | "none", [] => return .tag "None" none
  | "ok", [x] => return .tag "Ok" (some x)
  | "err", [x] => return .tag "Err" (some x)
  | _, .address dst :: rest =>
    let (v,result) ← mutate p id (← fetch dst) rest
    commit dst v
    return result
  | _, x :: rest =>
    let some op := [("push","push_to"),("append","append_to"),("replace","set_at")].lookup id
      | throw s!"model: unsupported builtin {id}"
    return (← mutate p op x rest).1
  | _, _ => throw s!"model: unsupported builtin {id}"

end Ral.ProofNative.Source.Atomic
