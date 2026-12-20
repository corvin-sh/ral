import Ral.NativeGraph
import Init.Data.Nat.ToString
import Init.Data.String.Lemmas

namespace Ral.Native.Rust

/-- Rust lexical tokens, with balanced delimiter groups. `decimal` is a quoted,
canonical decimal natural, not a machine-sized Rust integer literal. `node`
is a direct function identifier, spelled `n_` followed by canonical decimal. -/
inductive Token where
  | atom (text : String)
  | decimal (value : Nat)
  | node (value : Nat)
  | paren (contents : List Token)
  | brace (contents : List Token)
  deriving Repr

private abbrev a := Token.atom
private abbrev p := Token.paren
private abbrev b := Token.brace

private def valueHeight : Value → Nat
  | .unit | .nat _ => 1
  | .left v | .right v | .roll v => valueHeight v + 1
  | .pair v w => valueHeight v + valueHeight w + 1
private def valueStatement (id : Nat) (method : String) (args : List Token) : List Token :=
  [a "let", .node id, a "=", a "Value", a "::", a method, p args, a ";"]

private def finishValue (method : String) (args : List Token)
    (state : Nat × List Token) : Nat × List Token :=
  (state.1 + 1, (valueStatement (state.1 + 1) method args).reverse ++ state.2)

/-- Prepend-only construction of reversed shallow statements. Child values are
moved exactly once into their parent; no runtime stack, clones or helper calls. -/
private def emitValue : Value → Nat → List Token → Nat × List Token
  | .unit, next, acc => finishValue "unit" [] (next, acc)
  | .nat n, next, acc => finishValue "nat" [.decimal n] (next, acc)
  | .left v, next, acc =>
    let child := emitValue v next acc
    finishValue "left" [.node child.1] child
  | .right v, next, acc =>
    let child := emitValue v next acc
    finishValue "right" [.node child.1] child
  | .roll v, next, acc =>
    let child := emitValue v next acc
    finishValue "roll" [.node child.1] child
  | .pair v w, next, acc =>
    let left := emitValue v next acc
    let right := emitValue w left.1 left.2
    finishValue "pair" [.node left.1, a ",", .node right.1] right

private def valueTokens (v : Value) : List Token :=
  let result := emitValue v 0 []
  [b ((.node result.1 :: result.2).reverse)]

/-- Proof-only forward specification. Executable rendering uses `emitValue`,
not recursive concatenation of these subtree statement lists. -/
private def valueStatements : Value → Nat → List Token
  | .unit, next => valueStatement (next + 1) "unit" []
  | .nat n, next => valueStatement (next + 1) "nat" [.decimal n]
  | .left v, next =>
    valueStatements v next ++
      valueStatement (next + valueHeight v + 1) "left" [.node (next + valueHeight v)]
  | .right v, next =>
    valueStatements v next ++
      valueStatement (next + valueHeight v + 1) "right" [.node (next + valueHeight v)]
  | .roll v, next =>
    valueStatements v next ++
      valueStatement (next + valueHeight v + 1) "roll" [.node (next + valueHeight v)]
  | .pair v w, next =>
    valueStatements v next ++ valueStatements w (next + valueHeight v) ++
      valueStatement (next + valueHeight v + valueHeight w + 1) "pair"
        [.node (next + valueHeight v), a ",", .node (next + valueHeight v + valueHeight w)]

private theorem emitValue_eq (v : Value) (next : Nat) (acc : List Token) :
    emitValue v next acc =
      (next + valueHeight v, (valueStatements v next).reverse ++ acc) := by
  induction v generalizing next acc <;>
    simp_all [emitValue, finishValue, valueStatements, valueHeight,
      List.reverse_append, List.append_assoc, Nat.add_assoc]

private theorem valueTokens_eq (v : Value) :
    valueTokens v = [b (valueStatements v 0 ++ [.node (valueHeight v)])] := by
  simp [valueTokens, emitValue_eq]

private def shapeTokens : Shape → List Token
  | .constant => [a "&", a "Shape", a "::", a "Constant"]
  | .recursive => [a "&", a "Shape", a "::", a "Recursive"]
  | .sum v w => [a "&", a "Shape", a "::", a "Sum", p (shapeTokens v ++ a "," :: shapeTokens w)]
  | .product v w => [a "&", a "Shape", a "::", a "Product", p (shapeTokens v ++ a "," :: shapeTokens w)]

private def call (method : String) (args : List Token) : List Token :=
  [a "vm", a ".", a method, p args, a ";"]

-- Coerce each noncapturing initializer to a function pointer at the generic
-- argument, sharing OnceLock instantiations without changing static caches.
private def cached (name type method : String) (expr extra : List Token) : List Token :=
  [a "static", a name, a ":", a "std", a "::", a "sync", a "::", a "OnceLock",
   a "<", a type, a ">", a "=", a "std", a "::", a "sync", a "::", a "OnceLock",
   a "::", a "new", p [], a ";"] ++
  call method ([a name, a ".", a "get_or_init", a "::", a "<", a "fn",
    p [], a "->", a "_", a ">", p (a "||" :: expr)] ++ extra)

private def entry (body : List Token) : List Token :=
  [a "pub", a "fn", a "entry", p [a "vm", a ":", a "&", a "mut", a "Vm"], b body]

private def declaration (id : Nat) (body : List Token) : List Token :=
  [a "fn", .node id, p [a "vm", a ":", a "&", a "mut", a "Vm"], b body]

/-- The compact graph is constructed once by the caller. Its certificate is
erased by Lean; neither renderer nor checker retain the expanded Code. -/
structure Prepared where
  program : Graph.Program
  valid : (Graph.decode program).isSome = true

def prepare (c : Code) : Prepared :=
  ⟨Graph.compile c, by simp [Graph.decode_compile]⟩

private def blockBody : Graph.Block → List Token
  | .load n => cached "I" "Index" "load" [a "Index", a "::", a "decimal", p [.decimal n]] []
  | .literal v => cached "V" "Val" "literal" (valueTokens v) []
  | .bind x y => call "bind" [.node (x + 1), a ",", .node (y + 1)]
  | .successor x => call "successor" [.node (x + 1)]
  | .pair x y => call "pair" [.node (x + 1), a ",", .node (y + 1)]
  | .first x => call "first" [.node (x + 1)]
  | .second x => call "second" [.node (x + 1)]
  | .left x => call "left" [.node (x + 1)]
  | .right x => call "right" [.node (x + 1)]
  | .cases x y z => call "cases" [.node (x + 1), a ",", .node (y + 1), a ",", .node (z + 1)]
  | .natFold x y z => call "nat_fold" [.node (x + 1), a ",", .node (y + 1), a ",", .node (z + 1)]
  | .roll x => call "roll" [.node (x + 1)]
  | .unroll x => call "unroll" [.node (x + 1)]
  | .fold s x y => call "fold" (shapeTokens s ++ [a ",", .node (x + 1), a ",", .node (y + 1)])
  | .call x y => call "call" [.node (x + 1), a ",", .node (y + 1)]
  | .get n => cached "I" "Index" "get" [a "Index", a "::", a "decimal", p [.decimal n]] []
  | .put n x => cached "I" "Index" "put"
      [a "Index", a "::", a "decimal", p [.decimal n]] [a ",", .node (x + 1)]
  | .emit x => call "emit" [.node (x + 1)]
  | .fail n => cached "N" "Nat" "fail" [a "nat", p [.decimal n]] []

private def emitBlocks : List Graph.Block → Nat → List Token → List Token
  | [], _, acc => acc
  | block :: rest, next, acc =>
    emitBlocks rest (next + 1) (declaration (next + 1) (blockBody block) ++ acc)

/-- Each block is emitted once; the output contains reverse ascending IDs and
direct references to the earlier IDs. -/
def graphTokens (program : Graph.Program) : List Token :=
  [a "use", a "crate", a "::", a "rt", a "::", a "*", a ";"] ++
    entry [.node (program.root + 1), p [a "vm"], a ";"] ++
    emitBlocks program.nodes.toList 0 []

def tokens (prepared : Prepared) : List Token := graphTokens prepared.program
/-- Delimiter groups are single tokens, so only a top-level comma separates
    arguments. Nested constructor arguments cannot terminate the scan. -/
private def splitArguments : List Token → Option (List Token × List Token)
  | [] => none
  | .atom "," :: rest => some ([], rest)
  | token :: rest => do
    let (first, remaining) ← splitArguments rest
    return (token :: first, remaining)


private theorem splitArguments_shape (s : Shape) (rest : List Token) :
    splitArguments (shapeTokens s ++ a "," :: rest) = some (shapeTokens s, rest) := by
  cases s <;> rfl

private def valueStep (id : Nat) (stack : List (Nat × Value))
    (method : String) (args : List Token) : Option (List (Nat × Value)) :=
  match method, args, stack with
  | "unit", [], stack => some ((id, .unit) :: stack)
  | "nat", [.decimal n], stack => some ((id, .nat n) :: stack)
  | "left", [.node child], (ref, v) :: stack =>
    if child = ref then some ((id, .left v) :: stack) else none
  | "right", [.node child], (ref, v) :: stack =>
    if child = ref then some ((id, .right v) :: stack) else none
  | "roll", [.node child], (ref, v) :: stack =>
    if child = ref then some ((id, .roll v) :: stack) else none
  | "pair", [.node left, .atom ",", .node right], (rref, w) :: (lref, v) :: stack =>
    if left = lref ∧ right = rref then some ((id, .pair v w) :: stack) else none
  | _, _, _ => none

/-- Independent ownership-stack decoder for shallow literal statements.
Each declaration binds the next identifier and consumes its exact children.
The final expression must name the sole remaining value. -/
private def parseValueStatements :
    Nat → Nat → List (Nat × Value) → List Token → Option Value
  | _, next, [(ref, v)], [.node root] =>
    if root = ref ∧ root = next then some v else none
  | fuel + 1, next, stack,
      .atom "let" :: .node id :: .atom "=" :: .atom "Value" :: .atom "::" ::
      .atom method :: .paren args :: .atom ";" :: rest => do
    if id ≠ next + 1 then none else do
      let stack ← valueStep id stack method args
      parseValueStatements fuel id stack rest
  | _, _, _, _ => none

private def parseValue (fuel : Nat) : List Token → Option Value
  | [.brace body] => parseValueStatements fuel 0 [] body
  | _ => none

private def parseShape : Nat → List Token → Option Shape
  | 0, _ => none
  | fuel + 1, ts => match ts with
    | [.atom "&", .atom "Shape", .atom "::", .atom "Constant"] => some .constant
    | [.atom "&", .atom "Shape", .atom "::", .atom "Recursive"] => some .recursive
    | [.atom "&", .atom "Shape", .atom "::", .atom "Sum", .paren args] => do
      let (v, w) ← splitArguments args
      return .sum (← parseShape fuel v) (← parseShape fuel w)
    | [.atom "&", .atom "Shape", .atom "::", .atom "Product", .paren args] => do
      let (v, w) ← splitArguments args
      return .product (← parseShape fuel v) (← parseShape fuel w)
    | _ => none


private def readCall : List Token → Option (String × List Token)
  | [.atom "vm", .atom ".", .atom method, .paren args, .atom ";"] => some (method, args)
  | _ => none

private def readCache : List Token → Option (String × String × String × List Token × List Token)
  | [.atom "static", .atom name, .atom ":", .atom "std", .atom "::", .atom "sync", .atom "::", .atom "OnceLock",
     .atom "<", .atom type, .atom ">", .atom "=", .atom "std", .atom "::", .atom "sync", .atom "::", .atom "OnceLock",
     .atom "::", .atom "new", .paren [], .atom ";",
     .atom "vm", .atom ".", .atom method,
     .paren (.atom ref :: .atom "." :: .atom "get_or_init" :: .atom "::" ::
       .atom "<" :: .atom "fn" :: .paren [] :: .atom "->" :: .atom "_" ::
       .atom ">" :: .paren (.atom "||" :: expr) :: extra), .atom ";"] =>
      if name = ref then some (name, type, method, expr, extra) else none
  | _ => none

private def readRef : Token → Option Nat
  | .node (n + 1) => some n
  | _ => none

/-- Decode the input grammar without consulting the renderer or expanding
shared references. The resulting Block records each exact child ID. -/
private def parseBlock (fuel : Nat) (body : List Token) : Option Graph.Block := do
  match readCache body with
  | some ("I", "Index", "load", [.atom "Index", .atom "::", .atom "decimal", .paren [.decimal n]], []) =>
    return .load n
  | some ("I", "Index", "get", [.atom "Index", .atom "::", .atom "decimal", .paren [.decimal n]], []) =>
    return .get n
  | some ("N", "Nat", "fail", [.atom "nat", .paren [.decimal n]], []) =>
    return .fail n
  | some ("V", "Val", "literal", expr, []) =>
    return .literal (← parseValue fuel expr)
  | some ("I", "Index", "put", [.atom "Index", .atom "::", .atom "decimal", .paren [.decimal n]], [.atom ",", child]) =>
    return .put n (← readRef child)
  | none =>
    match readCall body with
    | some ("successor", [x]) => return .successor (← readRef x)
    | some ("first", [x]) => return .first (← readRef x)
    | some ("second", [x]) => return .second (← readRef x)
    | some ("left", [x]) => return .left (← readRef x)
    | some ("right", [x]) => return .right (← readRef x)
    | some ("roll", [x]) => return .roll (← readRef x)
    | some ("unroll", [x]) => return .unroll (← readRef x)
    | some ("emit", [x]) => return .emit (← readRef x)
    | some ("bind", [x, .atom ",", y]) =>
      return .bind (← readRef x) (← readRef y)
    | some ("pair", [x, .atom ",", y]) =>
      return .pair (← readRef x) (← readRef y)
    | some ("call", [x, .atom ",", y]) =>
      return .call (← readRef x) (← readRef y)
    | some ("cases", [x, .atom ",", y, .atom ",", z]) =>
      return .cases (← readRef x) (← readRef y) (← readRef z)
    | some ("nat_fold", [x, .atom ",", y, .atom ",", z]) =>
      return .natFold (← readRef x) (← readRef y) (← readRef z)
    | some ("fold", args) =>
      let (layout, refs) ← splitArguments args
      match refs with
      | [x, .atom ",", y] =>
        return .fold (← parseShape fuel layout) (← readRef x) (← readRef y)
      | _ => none
    | _ => none
  | _ => none

/-- Count declaration-width token groups; the parser below separately verifies
that every group has the exact function syntax and sequential name. -/
private def declarationCount : List Token → Nat
  | _ :: _ :: _ :: _ :: rest => declarationCount rest + 1
  | _ => 0

private def parseDecls (fuel : Nat) : Nat → List Token → Option (List Graph.Block)
  | 0, [] => some []
  | n + 1, .atom "fn" :: .node id ::
      .paren [.atom "vm", .atom ":", .atom "&", .atom "mut", .atom "Vm"] ::
      .brace body :: rest => do
    if id ≠ n + 1 then none else do
      let block ← parseBlock fuel body
      return block :: (← parseDecls fuel n rest)
  | _, _ => none

/-- Parse all declarations into the exact ordered graph, including nodes not
reachable from the entry. No declaration, suffix, or repeated ID is ignored. -/
def parseGraph (fuel : Nat) : List Token → Option Graph.Program
  | .atom "use" :: .atom "crate" :: .atom "::" :: .atom "rt" :: .atom "::" ::
      .atom "*" :: .atom ";" :: .atom "pub" :: .atom "fn" :: .atom "entry" ::
      .paren [.atom "vm", .atom ":", .atom "&", .atom "mut", .atom "Vm"] ::
      .brace [.node (root + 1), .paren [.atom "vm"], .atom ";"] :: rest => do
    let blocks ← parseDecls fuel (declarationCount rest) rest
    return { nodes := blocks.reverse.toArray, root }
  | _ => none

def parse (fuel : Nat) (ts : List Token) : Option Code :=
  parseGraph fuel ts >>= Graph.decode

private def shapeHeight : Shape → Nat
  | .constant | .recursive => 1
  | .sum v w | .product v w => shapeHeight v + shapeHeight w + 1

private def blockHeight : Graph.Block → Nat
  | .literal v => valueHeight v
  | .fold s _ _ => shapeHeight s
  | _ => 0

/-- Maximal payload-parser fuel across compact blocks. -/
def height (prepared : Prepared) : Nat :=
  prepared.program.nodes.toList.foldl (fun fuel block => max fuel (blockHeight block)) 1

/-- Every emitted statement consumes one unit of syntax fuel. The ownership
stack and arbitrary following statements are preserved compositionally. -/
private theorem valueStatements_roundtrip (v : Value) (fuel next : Nat)
    (stack : List (Nat × Value)) (tail : List Token) :
    parseValueStatements (fuel + valueHeight v) next stack
      (valueStatements v next ++ tail) =
    parseValueStatements fuel (next + valueHeight v)
      ((next + valueHeight v, v) :: stack) tail := by
  induction v generalizing fuel next stack tail with
  | unit =>
    simp [valueHeight, valueStatements, valueStatement, parseValueStatements, valueStep, a, p]
  | nat n =>
    simp [valueHeight, valueStatements, valueStatement, parseValueStatements, valueStep, a, p]
  | left v ih =>
    simp only [valueHeight, valueStatements, List.append_assoc]
    rw [show fuel + (valueHeight v + 1) = (fuel + 1) + valueHeight v by omega, ih]
    simp [valueStatement, parseValueStatements, valueStep, a, p, Nat.add_assoc]
  | right v ih =>
    simp only [valueHeight, valueStatements, List.append_assoc]
    rw [show fuel + (valueHeight v + 1) = (fuel + 1) + valueHeight v by omega, ih]
    simp [valueStatement, parseValueStatements, valueStep, a, p, Nat.add_assoc]
  | roll v ih =>
    simp only [valueHeight, valueStatements, List.append_assoc]
    rw [show fuel + (valueHeight v + 1) = (fuel + 1) + valueHeight v by omega, ih]
    simp [valueStatement, parseValueStatements, valueStep, a, p, Nat.add_assoc]
  | pair v w ihv ihw =>
    simp only [valueHeight, valueStatements, List.append_assoc]
    rw [show fuel + (valueHeight v + valueHeight w + 1) =
      ((fuel + 1) + valueHeight w) + valueHeight v by omega, ihv, ihw]
    simp [valueStatement, parseValueStatements, valueStep, a, p, Nat.add_assoc]

private theorem value_roundtrip (v : Value) (fuel : Nat) (h : valueHeight v ≤ fuel) :
    parseValue fuel (valueTokens v) = some v := by
  rw [valueTokens_eq]
  change parseValueStatements fuel 0 []
    (valueStatements v 0 ++ [.node (valueHeight v)]) = some v
  have ht := valueStatements_roundtrip v (fuel - valueHeight v) 0 [] [.node (valueHeight v)]
  have hf : fuel - valueHeight v + valueHeight v = fuel := Nat.sub_add_cancel h
  have hend : parseValueStatements (fuel - valueHeight v) (valueHeight v)
      [(valueHeight v, v)] [.node (valueHeight v)] = some v := by
    simp [parseValueStatements]
  simpa only [hf, Nat.zero_add, hend] using ht

private theorem shape_roundtrip (s : Shape) (fuel : Nat) (h : shapeHeight s ≤ fuel) :
    parseShape fuel (shapeTokens s) = some s := by
  induction s generalizing fuel with
  | constant => cases fuel <;> simp_all [shapeHeight, shapeTokens, parseShape]
  | recursive => cases fuel <;> simp_all [shapeHeight, shapeTokens, parseShape]
  | sum v w ihv ihw =>
    cases fuel with
    | zero => simp [shapeHeight] at h
    | succ fuel => simp only [shapeHeight] at h; simp [shapeTokens, parseShape, splitArguments_shape, ihv fuel (by omega), ihw fuel (by omega)]
  | product v w ihv ihw =>
    cases fuel with
    | zero => simp [shapeHeight] at h
    | succ fuel => simp only [shapeHeight] at h; simp [shapeTokens, parseShape, splitArguments_shape, ihv fuel (by omega), ihw fuel (by omega)]

private theorem parseBlock_body (fuel : Nat) (block : Graph.Block)
    (h : blockHeight block ≤ fuel) :
    parseBlock fuel (blockBody block) = some block := by
  cases block with
  | literal value =>
    have hv := value_roundtrip value fuel (by simpa [blockHeight] using h)
    simp [blockBody, parseBlock, readCache, cached, call, a, p, b, hv]
  | fold layout x y =>
    have hs := shape_roundtrip layout fuel (by simpa [blockHeight] using h)
    simp [blockBody, parseBlock, readCache, readCall, readRef,
      cached, call, splitArguments_shape, a, p, b, hs]
  | load index => simp [blockBody, parseBlock, readCache, cached, call, a, p, b]
  | get index => simp [blockBody, parseBlock, readCache, cached, call, a, p, b]
  | fail index => simp [blockBody, parseBlock, readCache, cached, call, a, p, b]
  | put index value =>
    simp [blockBody, parseBlock, readCache, readRef, cached, call, a, p, b]
  | bind x y => simp [blockBody, parseBlock, readCache, readCall, readRef, call, a, p, b]
  | successor x => simp [blockBody, parseBlock, readCache, readCall, readRef, call, a, p, b]
  | pair x y => simp [blockBody, parseBlock, readCache, readCall, readRef, call, a, p, b]
  | first x => simp [blockBody, parseBlock, readCache, readCall, readRef, call, a, p, b]
  | second x => simp [blockBody, parseBlock, readCache, readCall, readRef, call, a, p, b]
  | left x => simp [blockBody, parseBlock, readCache, readCall, readRef, call, a, p, b]
  | right x => simp [blockBody, parseBlock, readCache, readCall, readRef, call, a, p, b]
  | cases x y z => simp [blockBody, parseBlock, readCache, readCall, readRef, call, a, p, b]
  | natFold x y z => simp [blockBody, parseBlock, readCache, readCall, readRef, call, a, p, b]
  | roll x => simp [blockBody, parseBlock, readCache, readCall, readRef, call, a, p, b]
  | unroll x => simp [blockBody, parseBlock, readCache, readCall, readRef, call, a, p, b]
  | call x y => simp [blockBody, parseBlock, readCache, readCall, readRef, call, a, p, b]
  | emit x => simp [blockBody, parseBlock, readCache, readCall, readRef, call, a, p, b]

private theorem declarationCount_emit (xs : List Graph.Block) (next : Nat)
    (acc : List Token) :
    declarationCount (emitBlocks xs next acc) =
      declarationCount acc + xs.length := by
  induction xs generalizing next acc with
  | nil => rfl
  | cons block rest ih =>
    simp only [emitBlocks, List.length_cons]
    rw [ih]
    simp [declarationCount, declaration, a, p, b, Nat.add_assoc, Nat.add_comm]

private theorem parseDecls_emit (xs : List Graph.Block) (fuel next : Nat)
    (acc : List Token) (suffix : List Graph.Block)
    (hacc : parseDecls fuel next acc = some suffix)
    (hblock : ∀ block ∈ xs, blockHeight block ≤ fuel) :
    parseDecls fuel (next + xs.length) (emitBlocks xs next acc) =
      some (xs.reverse ++ suffix) := by
  induction xs generalizing next acc suffix with
  | nil => simpa [emitBlocks] using hacc
  | cons block rest ih =>
    have hb : parseBlock fuel (blockBody block) = some block :=
      parseBlock_body fuel block (hblock block (by simp))
    have hstep : parseDecls fuel (next + 1)
        (declaration (next + 1) (blockBody block) ++ acc) =
        some (block :: suffix) := by
      simp [parseDecls, declaration, a, p, b, hb, hacc]
    have htail := ih (next + 1) _ (block :: suffix) hstep
      (by intro x hx; exact hblock x (by simp [hx]))
    simpa only [emitBlocks, List.length_cons, List.reverse_cons,
      List.append_assoc, List.singleton_append, Nat.add_assoc, Nat.add_comm,
      Nat.add_left_comm] using htail

private theorem blockHeight_bound (xs : List Graph.Block) (start : Nat) :
    start ≤ xs.foldl (fun fuel block => max fuel (blockHeight block)) start ∧
    ∀ block ∈ xs,
      blockHeight block ≤ xs.foldl (fun fuel block => max fuel (blockHeight block)) start := by
  induction xs generalizing start with
  | nil => simp
  | cons first rest ih =>
    obtain ⟨hstart, hrest⟩ := ih (max start (blockHeight first))
    constructor
    · exact Nat.le_trans (Nat.le_max_left _ _) hstart
    · intro block h
      simp only [List.mem_cons] at h
      rcases h with rfl | h
      · exact Nat.le_trans (Nat.le_max_right _ _) hstart
      · exact hrest block h

/-- The graph roundtrip includes arbitrary roots and empty or otherwise
invalid graphs; semantic validation is a separate Graph.decode step. -/
theorem parseGraph_graphTokens (program : Graph.Program) (fuel : Nat)
    (h : program.nodes.toList.foldl
      (fun n block => max n (blockHeight block)) 1 ≤ fuel) :
    parseGraph fuel (graphTokens program) = some program := by
  have hall : ∀ block ∈ program.nodes.toList, blockHeight block ≤ fuel := by
    intro block hb
    exact Nat.le_trans ((blockHeight_bound program.nodes.toList 1).2 block hb) h
  have hdecl := parseDecls_emit program.nodes.toList fuel 0 [] [] rfl hall
  have hparsed : parseDecls fuel program.nodes.size
      (emitBlocks program.nodes.toList 0 []) =
      some program.nodes.toList.reverse := by
    simpa using hdecl
  simp [graphTokens, entry, parseGraph, declarationCount_emit, a, p, b]
  simp only [declarationCount, Nat.zero_add]
  change (parseDecls fuel program.nodes.size
      (emitBlocks program.nodes.toList 0 []) >>= fun blocks =>
        some { nodes := blocks.reverse.toArray, root := program.root }) =
      some program
  rw [hparsed]
  cases program with
  | mk nodes root => simp

theorem parseGraph_tokens (prepared : Prepared) :
    parseGraph (height prepared) (tokens prepared) = some prepared.program :=
  parseGraph_graphTokens prepared.program _ (Nat.le_refl _)

theorem parse_tokens (prepared : Prepared) :
    parse (height prepared) (tokens prepared) = Graph.decode prepared.program := by
  simp [parse, parseGraph_tokens]

/-- Token spelling uses fixed terminals, canonical unbounded decimal strings,
numbered function identifiers and delimiters, never program-chosen names. -/
private def spellToken : Token → String
  | .atom text => text
  | .decimal n => "\"" ++ toString n ++ "\""
  | .node n => "n_" ++ toString n
  | .paren contents => "(" ++ String.join (contents.map (fun t => spellToken t ++ "\n")) ++ ")"
  | .brace contents => "{" ++ String.join (contents.map (fun t => spellToken t ++ "\n")) ++ "}"

/-- A newline follows every token, including the last token in a group.
Rust diagnostics therefore cannot repeat the whole module for each warning.
This is ordinary Rust whitespace, not an encoded annotation. -/
def spell (ts : List Token) : String :=
  String.join (ts.map (fun t => spellToken t ++ "\n"))

private theorem spell_nil : spell [] = "" := rfl

private theorem spell_cons (t : Token) (ts : List Token) :
    spell (t :: ts) = spellToken t ++ "\n" ++ spell ts := by
  simp [spell, String.append_assoc]

/-- Contents of the generated `program` module. -/
def render (prepared : Prepared) : String := spell (tokens prepared)

private def nameChar (c : Char) : Bool := c.isAlpha || c.isDigit || c == '_'

private def scanName : List Char → List Char × List Char
  | [] => ([], [])
  | c :: cs =>
    if nameChar c then
      let (name, rest) := scanName cs
      (c :: name, rest)
    else ([], c :: cs)

private def scanDecimal : Nat → List Char → Nat → Bool → Option (Nat × List Char)
  | 0, _, _, _ => none
  | fuel + 1, c :: cs, n, seen =>
    if c == '"' then
      if seen then some (n, cs) else none
    else if c.isDigit then scanDecimal fuel cs (10 * n + (c.toNat - '0'.toNat)) true
    else none
  | _ + 1, [], _, _ => none

/-- The decimal scanner is the standard library's decimal fold, stopped by a
quote. The suffix is arbitrary, so this also accounts for scanner consumption. -/
private theorem scanDecimal_digits (digits rest : List Char) (fuel acc : Nat)
    (seen : Bool) (hd : ∀ c ∈ digits, c.isDigit = true)
    (hs : seen = true ∨ digits ≠ []) (hf : digits.length + 1 ≤ fuel) :
    scanDecimal fuel (digits ++ '"' :: rest) acc seen =
      some (Nat.ofDigitChars 10 digits acc, rest) := by
  induction digits generalizing fuel acc seen with
  | nil =>
    have hseen : seen = true := by simpa using hs
    subst seen
    cases fuel with
    | zero => simp at hf
    | succ fuel => rfl
  | cons c cs ih =>
    have hc : c.isDigit = true := hd c (by simp)
    have hn : c ≠ '"' := by
      intro h
      subst c
      simp at hc
    have hcs : ∀ x ∈ cs, x.isDigit = true := by
      intro x hx
      exact hd x (by simp [hx])
    cases fuel with
    | zero => simp at hf
    | succ fuel =>
      have hi := ih fuel (10 * acc + (c.toNat - '0'.toNat)) true
        hcs (Or.inl rfl) (by simpa using hf)
      simpa [scanDecimal, hn, hc, Nat.ofDigitChars_cons] using hi

/-- Unbounded decimal conversion is discharged by pinned Lean library facts,
not by a machine-integer assumption or finite literal samples. -/
theorem decimal_scanner_roundtrip (n fuel : Nat) (rest : List Char)
    (hf : (Nat.toDigits 10 n).length + 1 ≤ fuel) :
    scanDecimal fuel (Nat.toDigits 10 n ++ '"' :: rest) 0 false =
      some (n, rest) := by
  simpa using scanDecimal_digits (Nat.toDigits 10 n) rest fuel 0 false
    (fun c hc => Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc)
    (Or.inr Nat.toDigits_ne_nil) hf

/-- Read the digits of a numbered function identifier. A name character after
the digits rejects the entire identifier instead of splitting it into tokens.
The `seen` flag rejects the empty numeric suffix; no emitter is consulted. -/
private def scanNode : Nat → List Char → Nat → Bool → Option (Nat × List Char)
  | 0, _, _, _ => none
  | fuel + 1, c :: cs, n, seen =>
    if c.isDigit then scanNode fuel cs (10 * n + (c.toNat - '0'.toNat)) true
    else if nameChar c then none
    else if seen then some (n, c :: cs) else none
  | _ + 1, [], n, seen => if seen then some (n, []) else none

/-- The numeric identifier scanner consumes precisely its digits and leaves
the non-name boundary and the arbitrary suffix untouched. -/
private theorem scanNode_digits (digits rest : List Char) (boundary : Char)
    (fuel acc : Nat) (seen : Bool)
    (hd : ∀ c ∈ digits, c.isDigit = true)
    (hs : seen = true ∨ digits ≠ []) (hb : nameChar boundary = false)
    (hf : digits.length + 1 ≤ fuel) :
    scanNode fuel (digits ++ boundary :: rest) acc seen =
      some (Nat.ofDigitChars 10 digits acc, boundary :: rest) := by
  induction digits generalizing fuel acc seen with
  | nil =>
    have hseen : seen = true := by simpa using hs
    have hbd : boundary.isDigit = false := by
      cases h : boundary.isDigit <;> simp_all [nameChar]
    subst seen
    cases fuel with
    | zero => simp at hf
    | succ fuel => simp [scanNode, hbd, hb, Nat.ofDigitChars]
  | cons c cs ih =>
    have hc : c.isDigit = true := hd c (by simp)
    have hcs : ∀ x ∈ cs, x.isDigit = true := by
      intro x hx
      exact hd x (by simp [hx])
    cases fuel with
    | zero => simp at hf
    | succ fuel =>
      have hi := ih fuel (10 * acc + (c.toNat - '0'.toNat)) true
        hcs (Or.inl rfl) (by simpa using hf)
      simpa [scanNode, hc, Nat.ofDigitChars_cons] using hi

private theorem node_scanner_roundtrip (n fuel : Nat) (boundary : Char)
    (rest : List Char) (hb : nameChar boundary = false)
    (hf : (Nat.toDigits 10 n).length + 1 ≤ fuel) :
    scanNode fuel (Nat.toDigits 10 n ++ boundary :: rest) 0 false =
      some (n, boundary :: rest) := by
  simpa using scanNode_digits (Nat.toDigits 10 n) rest boundary fuel 0 false
    (fun c hc => Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc)
    (Or.inr Nat.toDigits_ne_nil) hb hf

/-- Rust identifier identity is textual: `n_01` cannot alias `n_1`. Reject
leading zeros with a constant-time prefix check before accumulating digits. -/
private def scanCanonicalNode (fuel : Nat) (input : List Char) :
    Option (Nat × List Char) :=
  if input.head? == some '0' && (input.drop 1).head?.any Char.isDigit then none
  else scanNode fuel input 0 false

private theorem scanCanonicalNode_leading_zero (fuel : Nat) (c : Char)
    (rest : List Char) (hc : c.isDigit = true) :
    scanCanonicalNode fuel ('0' :: c :: rest) = none := by
  simp [scanCanonicalNode, hc]

private theorem toDigits_head_ne_zero (n : Nat) :
    0 < n → (Nat.toDigits 10 n).head? ≠ some '0' := by
  induction n using Nat.base_induction 10 (by decide) with
  | single m hm =>
    intro hpos
    simp [Nat.toDigits_of_lt_base hm, Nat.ne_of_gt hpos]
  | digit m k hk hm ih =>
    intro _
    rw [← Nat.toDigits_append_toDigits (by decide) hm hk]
    cases hd : Nat.toDigits 10 m with
    | nil => exact False.elim (Nat.toDigits_ne_nil hd)
    | cons c cs => simpa [hd] using ih hm

private theorem canonical_node_scanner_roundtrip (n fuel : Nat) (boundary : Char)
    (rest : List Char) (hb : nameChar boundary = false)
    (hf : (Nat.toDigits 10 n).length + 1 ≤ fuel) :
    scanCanonicalNode fuel (Nat.toDigits 10 n ++ boundary :: rest) =
      some (n, boundary :: rest) := by
  have hguard :
      ((Nat.toDigits 10 n ++ boundary :: rest).head? == some '0' &&
        ((Nat.toDigits 10 n ++ boundary :: rest).drop 1).head?.any Char.isDigit) =
      false := by
    by_cases hn : n = 0
    · have hbd : boundary.isDigit = false := by
        cases h : boundary.isDigit <;> simp_all [nameChar]
      simp [hn, hbd]
    · have hhead : (Nat.toDigits 10 n ++ boundary :: rest).head? ≠ some '0' := by
        cases hd : Nat.toDigits 10 n with
        | nil => exact False.elim (Nat.toDigits_ne_nil hd)
        | cons c cs => simpa [hd] using toDigits_head_ne_zero n (by omega)
      have heq : ((Nat.toDigits 10 n ++ boundary :: rest).head? == some '0') = false :=
        by exact beq_eq_false_iff_ne.mpr hhead
      rw [heq]
      rfl
  rw [scanCanonicalNode, hguard]
  exact node_scanner_roundtrip n fuel boundary rest hb hf

/-- Independent character scanner for this fixed Rust subset. Delimiters,
decimal strings and numbered identifiers are read from bytes; no Code or
renderer output is consulted. -/
private def lexGroup : Nat → Option Char → List Char → Option (List Token × List Char)
  | 0, _, _ => none
  | fuel + 1, stop, input =>
    match input with
    | [] => if stop.isNone then some ([], []) else none
    | c :: cs =>
      if c.isWhitespace then lexGroup fuel stop cs
      else if some c = stop then some ([], cs)
      else if c == ')' || c == '}' then none
      else do
        let (token, rest) ←
          if c == '(' then do
            let (inside, rest) ← lexGroup fuel (some ')') cs
            pure (Token.paren inside, rest)
          else if c == '{' then do
            let (inside, rest) ← lexGroup fuel (some '}') cs
            pure (Token.brace inside, rest)
          else if c == '"' then do
            let (n, rest) ← scanDecimal fuel cs 0 false
            pure (Token.decimal n, rest)
          else if c == ':' then
            match cs with
            | ':' :: rest => pure (Token.atom "::", rest)
            | _ => pure (Token.atom ":", cs)
          else if c == '|' then
            match cs with
            | '|' :: rest => pure (Token.atom "||", rest)
            | _ => none
          else if c == '-' then
            match cs with
            | '>' :: rest => pure (Token.atom "->", rest)
            | _ => none
          else if c == '.' || c == '*' || c == ';' || c == '&' ||
                  c == '<' || c == '>' || c == '=' || c == ',' then
            pure (Token.atom (String.ofList [c]), cs)
          else if nameChar c then
            match c, cs with
            | 'n', '_' :: digits => do
              let (n, rest) ← scanCanonicalNode fuel digits
              pure (Token.node n, rest)
            | _, _ =>
              let (name, rest) := scanName cs
              pure (Token.atom (String.ofList (c :: name)), rest)
          else none
        let (following, rest) ← lexGroup fuel stop rest
        pure (token :: following, rest)

/-- Accumulate siblings in reverse order so a wide flat Rust module does not
    consume one interpreter stack frame per token. Nesting and fuel semantics
    remain those of the logical scanner above. -/
private def lexGroupAcc : Nat → Option Char → List Char → List Token →
    Option (List Token × List Char)
  | 0, _, _, _ => none
  | fuel + 1, stop, input, acc =>
    match input with
    | [] => if stop.isNone then some (acc.reverse, []) else none
    | c :: cs =>
      if c.isWhitespace then lexGroupAcc fuel stop cs acc
      else if some c = stop then some (acc.reverse, cs)
      else if c == ')' || c == '}' then none
      else do
        let (token, rest) ←
          if c == '(' then do
            let (inside, rest) ← lexGroupAcc fuel (some ')') cs []
            pure (Token.paren inside, rest)
          else if c == '{' then do
            let (inside, rest) ← lexGroupAcc fuel (some '}') cs []
            pure (Token.brace inside, rest)
          else if c == '"' then do
            let (n, rest) ← scanDecimal fuel cs 0 false
            pure (Token.decimal n, rest)
          else if c == ':' then
            match cs with
            | ':' :: rest => pure (Token.atom "::", rest)
            | _ => pure (Token.atom ":", cs)
          else if c == '|' then
            match cs with
            | '|' :: rest => pure (Token.atom "||", rest)
            | _ => none
          else if c == '-' then
            match cs with
            | '>' :: rest => pure (Token.atom "->", rest)
            | _ => none
          else if c == '.' || c == '*' || c == ';' || c == '&' ||
                  c == '<' || c == '>' || c == '=' || c == ',' then
            pure (Token.atom (String.ofList [c]), cs)
          else if nameChar c then
            match c, cs with
            | 'n', '_' :: digits => do
              let (n, rest) ← scanCanonicalNode fuel digits
              pure (Token.node n, rest)
            | _, _ =>
              let (name, rest) := scanName cs
              pure (Token.atom (String.ofList (c :: name)), rest)
          else none
        lexGroupAcc fuel stop rest (token :: acc)

private theorem groupPair_eta :
    (fun result : List Token × List Char => (result.1, result.2)) = id := rfl

private theorem lexGroupAcc_eq (fuel : Nat) (stop : Option Char)
    (input : List Char) (acc : List Token) :
    lexGroupAcc fuel stop input acc =
      (lexGroup fuel stop input).map (fun result => (acc.reverse ++ result.1, result.2)) := by
  induction fuel generalizing stop input acc with
  | zero => rfl
  | succ fuel ih =>
    cases input with
    | nil =>
      simp only [lexGroupAcc, lexGroup]
      split <;> simp
    | cons c cs =>
      simp only [lexGroupAcc, lexGroup, ih, List.reverse_nil, List.nil_append,
        groupPair_eta, Option.map_id, id_eq]
      clear ih
      all_goals
        by_cases h : c.isWhitespace = true
        all_goals try simp only [Option.map_eq_map, Option.bind_eq_bind, h,
          Bool.false_eq_true, ↓reduceIte, Option.bind_none, bind_pure_comp,
          pure_bind, List.reverse_cons, List.append_assoc, List.singleton_append]
      all_goals
        by_cases h : some c = stop
        all_goals try simp only [h, ↓reduceIte, Option.map_some, List.append_nil]
      all_goals
        by_cases h : (c == ')' || c == '}') = true
        all_goals try simp only [h, Bool.false_eq_true, ↓reduceIte, Option.map_none]
      all_goals
        by_cases h : (c == '(') = true
        all_goals try simp only [Option.map_map, h, Bool.false_eq_true,
          ↓reduceIte, Option.map_bind, Function.comp_def]
      all_goals
        by_cases h : (c == '{') = true
        all_goals try simp only [Option.map_map, h, Bool.false_eq_true,
          ↓reduceIte, Option.map_bind, Function.comp_def]
      all_goals
        by_cases h : (c == '"') = true
        all_goals try simp only [Option.map_map, h, Bool.false_eq_true,
          ↓reduceIte, Option.map_bind, Function.comp_def]
      all_goals
        by_cases h : (c == ':') = true
        all_goals try simp only [h, Bool.false_eq_true, ↓reduceIte]
      all_goals
        by_cases h : (c == '|') = true
        all_goals try simp only [h, Bool.false_eq_true, ↓reduceIte]
      all_goals
        by_cases h : (c == '-') = true
        all_goals try simp only [h, Bool.false_eq_true, ↓reduceIte]
      all_goals
        by_cases h : (c == '.' || c == '*' || c == ';' || c == '&' ||
            c == '<' || c == '>' || c == '=' || c == ',') = true
        all_goals try simp only [Option.map_map, h, Bool.false_eq_true,
          ↓reduceIte, Function.comp_def]
      all_goals
        by_cases h : nameChar c = true
        all_goals try simp only [h, Bool.false_eq_true, ↓reduceIte, Option.map_none]
      all_goals
        repeat' first
        | (solve | simp_all [Option.map_bind])
        | split
      all_goals simp_all only [List.cons.injEq, Option.map_bind,
        Option.map_map, Function.comp_def]

private def lexGroupFast (fuel : Nat) (stop : Option Char) (input : List Char) :
    Option (List Token × List Char) :=
  lexGroupAcc fuel stop input []

/-- Checked runtime substitution, including rejected inputs, every fuel value
    and the exact unconsumed suffix. The logical scanner and its existing
    renderer-link proofs remain unchanged; only this proved implementation runs. -/
@[csimp] theorem lex_group_accumulator_refines : lexGroup = lexGroupFast := by
  funext fuel stop input
  simpa only [lexGroupFast, List.reverse_nil, List.nil_append, groupPair_eta, Option.map_id, id_eq] using
    (lexGroupAcc_eq fuel stop input []).symm

def lex (text : String) : Option (List Token) := do
  let (ts, rest) ← lexGroup (text.length + 1) none text.toList
  if rest.isEmpty then some ts else none

/-- Scan a borrowed UTF-8 slice without materializing the whole input as cons
cells. The suffix model below is used only in proofs and is erased at runtime. -/
private def scanDecimalSlice : Nat → String.Slice → Nat → Bool →
    Option (Nat × String.Slice)
  | 0, _, _, _ => none
  | fuel + 1, input, n, seen =>
    match input.front? with
    | none => none
    | some c =>
      if c == '"' then
        if seen then some (n, input.drop 1) else none
      else if c.isDigit then
        scanDecimalSlice fuel (input.drop 1) (10 * n + (c.toNat - '0'.toNat)) true
      else none

private def sliceResult {α : Type} (result : α × String.Slice) : α × List Char :=
  (result.1, result.2.copy.toList)

private theorem scanDecimalSlice_eq (fuel : Nat) (input : String.Slice)
    (n : Nat) (seen : Bool) :
    (scanDecimalSlice fuel input n seen).map sliceResult =
      scanDecimal fuel input.copy.toList n seen := by
  induction fuel generalizing input n seen with
  | zero => rfl
  | succ fuel ih =>
    cases h : input.copy.toList with
    | nil => simp [scanDecimalSlice, String.Slice.front?_eq, h, scanDecimal]
    | cons c cs =>
      simp only [scanDecimalSlice, String.Slice.front?_eq, h, List.head?_cons,
        scanDecimal]
      split
      · cases seen <;> simp [sliceResult, String.Slice.toList_copy_drop, h]
      · split
        · simpa [String.Slice.toList_copy_drop, h] using
            ih (input.drop 1) (10 * n + (c.toNat - '0'.toNat)) true
        · rfl

private def scanNodeSlice : Nat → String.Slice → Nat → Bool →
    Option (Nat × String.Slice)
  | 0, _, _, _ => none
  | fuel + 1, input, n, seen =>
    match input.front? with
    | none => if seen then some (n, input) else none
    | some c =>
      if c.isDigit then
        scanNodeSlice fuel (input.drop 1) (10 * n + (c.toNat - '0'.toNat)) true
      else if nameChar c then none
      else if seen then some (n, input) else none

private theorem scanNodeSlice_eq (fuel : Nat) (input : String.Slice)
    (n : Nat) (seen : Bool) :
    (scanNodeSlice fuel input n seen).map sliceResult =
      scanNode fuel input.copy.toList n seen := by
  induction fuel generalizing input n seen with
  | zero => rfl
  | succ fuel ih =>
    cases h : input.copy.toList with
    | nil =>
      cases seen <;>
        simp [scanNodeSlice, String.Slice.front?_eq, h, scanNode, sliceResult]
    | cons c cs =>
      simp only [scanNodeSlice, String.Slice.front?_eq, h, List.head?_cons, scanNode]
      split
      · simpa [String.Slice.toList_copy_drop, h] using
          ih (input.drop 1) (10 * n + (c.toNat - '0'.toNat)) true
      · split
        · rfl
        · cases seen <;> simp [sliceResult, h]

private def scanCanonicalNodeSlice (fuel : Nat) (input : String.Slice) :
    Option (Nat × String.Slice) :=
  if input.front? == some '0' && (input.drop 1).front?.any Char.isDigit then none
  else scanNodeSlice fuel input 0 false

private theorem scanCanonicalNodeSlice_eq (fuel : Nat) (input : String.Slice) :
    (scanCanonicalNodeSlice fuel input).map sliceResult =
      scanCanonicalNode fuel input.copy.toList := by
  simp only [scanCanonicalNodeSlice, scanCanonicalNode, String.Slice.front?_eq,
    String.Slice.toList_copy_drop]
  split
  · rfl
  · exact scanNodeSlice_eq fuel input 0 false

private def scanNameSlice (input : String.Slice) : List Char × String.Slice :=
  match _h : input.front? with
  | none => ([], input)
  | some c =>
    if nameChar c then
      let (name, rest) := scanNameSlice (input.drop 1)
      (c :: name, rest)
    else ([], input)
termination_by input.copy.toList.length
decreasing_by
  cases hs : input.copy.toList with
  | nil => simp_all [String.Slice.front?_eq]
  | cons x xs => simp [String.Slice.toList_copy_drop, hs]

private theorem scanNameSlice_eq (input : String.Slice) :
    sliceResult (scanNameSlice input) = scanName input.copy.toList := by
  induction h : input.copy.toList generalizing input with
  | nil =>
    rw [scanNameSlice]
    split
    · simp only [sliceResult, h, scanName]
    · rename_i c hc
      have bad : (none : Option Char) = some c := by
        simpa only [String.Slice.front?_eq, h, List.head?_nil] using hc
      contradiction
  | cons c cs ih =>
    have hd : (input.drop 1).copy.toList = cs := by
      simp [String.Slice.toList_copy_drop, h]
    have hi := ih (input.drop 1) hd
    rw [scanNameSlice]
    split
    · simp_all [String.Slice.front?_eq]
    · rename_i next hn
      have hn' : next = c := by
        simpa [String.Slice.front?_eq, h] using hn.symm
      subst next
      simp only [scanName]
      split
      · cases hs : scanNameSlice (input.drop 1) with
        | mk name rest =>
          simp only [hs, sliceResult] at hi ⊢
          rw [← hi]
      · simp [sliceResult, h]

private def lexGroupSlice : Nat → Option Char → String.Slice → List Token →
    Option (List Token × String.Slice)
  | 0, _, _, _ => none
  | fuel + 1, stop, input, acc =>
    match input.front? with
    | none => if stop.isNone then some (acc.reverse, input) else none
    | some c =>
      let cs := input.drop 1
      if c.isWhitespace then lexGroupSlice fuel stop cs acc
      else if some c = stop then some (acc.reverse, cs)
      else if c == ')' || c == '}' then none
      else do
        let (token, rest) ←
          if c == '(' then do
            let (inside, rest) ← lexGroupSlice fuel (some ')') cs []
            pure (Token.paren inside, rest)
          else if c == '{' then do
            let (inside, rest) ← lexGroupSlice fuel (some '}') cs []
            pure (Token.brace inside, rest)
          else if c == '"' then do
            let (n, rest) ← scanDecimalSlice fuel cs 0 false
            pure (Token.decimal n, rest)
          else if c == ':' then
            if cs.front? == some ':' then pure (Token.atom "::", cs.drop 1)
            else pure (Token.atom ":", cs)
          else if c == '|' then
            if cs.front? == some '|' then pure (Token.atom "||", cs.drop 1)
            else none
          else if c == '-' then
            if cs.front? == some '>' then pure (Token.atom "->", cs.drop 1)
            else none
          else if c == '.' || c == '*' || c == ';' || c == '&' ||
                  c == '<' || c == '>' || c == '=' || c == ',' then
            pure (Token.atom (String.ofList [c]), cs)
          else if nameChar c then
            if c == 'n' && cs.front? == some '_' then do
              let (n, rest) ← scanCanonicalNodeSlice fuel (cs.drop 1)
              pure (Token.node n, rest)
            else
              let (name, rest) := scanNameSlice cs
              pure (Token.atom (String.ofList (c :: name)), rest)
          else none
        lexGroupSlice fuel stop rest (token :: acc)

private theorem slice_bind {α β : Type} (value : Option (α × String.Slice))
    (f : α → String.Slice → Option (β × String.Slice))
    (g : α → List Char → Option (β × List Char))
    (h : ∀ a s, (f a s).map sliceResult = g a s.copy.toList) :
    (value.bind (fun (a, s) => f a s)).map sliceResult =
      (value.map sliceResult).bind (fun (a, cs) => g a cs) := by
  cases value with
  | none => rfl
  | some value => exact h value.1 value.2

private theorem lexGroupSlice_eq (fuel : Nat) (stop : Option Char)
    (input : String.Slice) (acc : List Token) :
    (lexGroupSlice fuel stop input acc).map sliceResult =
      lexGroupAcc fuel stop input.copy.toList acc := by
  induction fuel generalizing stop input acc with
  | zero => rfl
  | succ fuel ih =>
    cases h : input.copy.toList with
    | nil =>
      simp only [lexGroupSlice, String.Slice.front?_eq, h, List.head?_nil, lexGroupAcc]
      split <;> simp [sliceResult, h]
    | cons c cs =>
      have hd : (input.drop 1).copy.toList = cs := by
        simp [String.Slice.toList_copy_drop, h]
      have hname := scanNameSlice_eq (input.drop 1)
      rw [hd] at hname
      have hn := congrArg Prod.fst hname
      have hr := congrArg Prod.snd hname
      simp only [sliceResult] at hn hr
      have hbind {α : Type} (value : Option (α × String.Slice)) (make : α → Token) :
          (value.bind (fun (a, s) => lexGroupSlice fuel stop s (make a :: acc))).map
              sliceResult =
            (value.map sliceResult).bind
              (fun (a, cs) => lexGroupAcc fuel stop cs (make a :: acc)) :=
        slice_bind value
          (fun a s => lexGroupSlice fuel stop s (make a :: acc))
          (fun a cs => lexGroupAcc fuel stop cs (make a :: acc))
          (fun a s => ih stop s (make a :: acc))
      rw [lexGroupSlice, lexGroupAcc]
      simp only [String.Slice.front?_eq, h, List.head?_cons]
      by_cases hw : c.isWhitespace = true
      · simpa only [hw, ↓reduceIte, hd] using ih stop (input.drop 1) acc
      · simp only [hw, Bool.false_eq_true, ↓reduceIte]
        by_cases he : some c = stop
        · simp [he, sliceResult, hd]
        · simp only [he, ↓reduceIte]
          by_cases hc : (c == ')' || c == '}') = true
          · simp [hc]
          · simp only [hc, Bool.false_eq_true, ↓reduceIte]
            by_cases hp : (c == '(') = true
            · simpa only [hp, ↓reduceIte, pure_bind, Option.bind_eq_bind, ih, hd] using
                hbind (lexGroupSlice fuel (some ')') (input.drop 1) []) Token.paren
            · simp only [hp, Bool.false_eq_true, ↓reduceIte]
              by_cases hb : (c == '{') = true
              · simpa only [hb, ↓reduceIte, pure_bind, Option.bind_eq_bind, ih, hd] using
                  hbind (lexGroupSlice fuel (some '}') (input.drop 1) []) Token.brace
              · simp only [hb, Bool.false_eq_true, ↓reduceIte]
                by_cases hq : (c == '"') = true
                · simpa only [hq, ↓reduceIte, pure_bind, Option.bind_eq_bind,
                    scanDecimalSlice_eq, hd] using
                    hbind (scanDecimalSlice fuel (input.drop 1) 0 false) Token.decimal
                · simp only [hq, Bool.false_eq_true, ↓reduceIte]
                  cases hs : cs with
                  | nil =>
                    simp only [hd, hs, List.head?_nil, pure_bind]
                    repeat' first
                    | (solve | simp_all [sliceResult, String.Slice.toList_copy_drop])
                    | split
                  | cons next rest =>
                    simp only [hd, hs, List.head?_cons, beq_iff_eq, Option.some.injEq,
                      Bool.and_eq_true, pure_bind]
                    by_cases nodeName : c = 'n'
                    all_goals
                      by_cases underscore : next = '_'
                      all_goals
                        by_cases hcolon : c = ':'
                        all_goals
                          by_cases hbar : c = '|'
                          all_goals
                            by_cases hdash : c = '-'
                            all_goals
                              repeat' first
                              | (solve | simp_all [scanCanonicalNodeSlice_eq,
                                  sliceResult, String.Slice.toList_copy_drop])
                              | split

private def lexSlice (text : String) : Option (List Token) := do
  let (tokens, rest) ← lexGroupSlice (text.length + 1) none text.toSlice []
  if rest.isEmpty then some tokens else none

/-- The byte-slice implementation preserves every accepted and rejected input,
including Unicode, exact fuel use and unconsumed suffixes. No rendered text or
expected code is available to this independent scanner. -/
@[csimp] theorem lex_slice_refines : lex = lexSlice := by
  funext text
  have scan :
      (lexGroupSlice (text.length + 1) none text.toSlice []).map sliceResult =
        lexGroup (text.length + 1) none text.toList := by
    simpa only [lex_group_accumulator_refines, lexGroupFast, String.copy_toSlice]
      using lexGroupSlice_eq (text.length + 1) none text.toSlice []
  unfold lex lexSlice
  rw [← scan]
  cases result : lexGroupSlice (text.length + 1) none text.toSlice [] with
  | none => rfl
  | some result => simp [sliceResult]

/-- A group parser consumes exactly its own closer; the outer suffix remains
unexamined. At top level the only valid boundary is end of input. -/
private inductive Boundary : Option Char → List Char → List Char → Prop where
  | eof : Boundary none [] []
  | paren (rest : List Char) : Boundary (some ')') (')' :: rest) rest
  | brace (rest : List Char) : Boundary (some '}') ('}' :: rest) rest

private theorem Boundary.stop {stop suffix rest} (h : Boundary stop suffix rest) :
    stop = none ∨ stop = some ')' ∨ stop = some '}' := by
  cases h <;> simp

/-- Compositional scanner specification, including sufficient fuel and the
unconsumed suffix. It mentions no Code, source evaluator, or grammar parser. -/
private def Spells (ts : List Token) : Prop :=
  ∀ (fuel : Nat) (stop : Option Char) (suffix rest : List Char),
    Boundary stop suffix rest →
    (spell ts).length + 1 ≤ fuel →
    lexGroup fuel stop ((spell ts).toList ++ suffix) = some (ts, rest)

private theorem spells_nil : Spells [] := by
  intro fuel stop suffix rest hb hf
  cases fuel with
  | zero => simp [spell_nil] at hf
  | succ fuel => cases hb <;> rfl

/-- A fixed atom takes one token step and one separator step. This elementary
character equation is proved by reduction separately for every emitted atom. -/
private theorem spells_atom {text : String} {ts : List Token}
    (hne : 0 < text.length)
    (hatom : ∀ (fuel : Nat) (stop : Option Char) (input : List Char),
      (stop = none ∨ stop = some ')' ∨ stop = some '}') →
      lexGroup (fuel + 2) stop (text.toList ++ '\n' :: input) =
        (do let (following, rest) ← lexGroup fuel stop input
            pure (Token.atom text :: following, rest)))
    (ht : Spells ts) : Spells (.atom text :: ts) := by
  intro fuel stop suffix rest hb hf
  have hlen : text.length + 1 + (spell ts).length + 1 ≤ fuel := by
    simpa only [spell_cons, spellToken, String.length_append,
      show "\n".length = 1 from rfl] using hf
  cases fuel with
  | zero => omega
  | succ fuel =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have heq : (spell (.atom text :: ts)).toList ++ suffix =
          text.toList ++ '\n' :: ((spell ts).toList ++ suffix) := by
        simp [spell_cons, spellToken, List.append_assoc]
      rw [heq, hatom fuel stop _ hb.stop, ht fuel stop suffix rest hb (by omega)]
      rfl

private theorem spells_decimal (n : Nat) {ts : List Token}
    (ht : Spells ts) : Spells (.decimal n :: ts) := by
  intro fuel stop suffix rest hb hf
  have hlen : (Nat.toDigits 10 n).length + 3 + (spell ts).length + 1 ≤ fuel := by
    have hn : (toString n).length = (Nat.toDigits 10 n).length := by
      rw [Nat.toString_eq_ofList_toDigits]
      simp
    simp only [spell_cons, spellToken, String.length_append, hn,
      show "\n".length = 1 from rfl, show "\"".length = 1 from rfl] at hf
    omega
  have hquote : some '"' ≠ stop := by cases hb <;> decide
  cases fuel with
  | zero => omega
  | succ fuel =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have heq : (spell (.decimal n :: ts)).toList ++ suffix =
          '"' :: (Nat.toDigits 10 n ++ '"' :: '\n' :: ((spell ts).toList ++ suffix)) := by
        simp [spell_cons, spellToken, List.append_assoc]
      have hd := decimal_scanner_roundtrip n (fuel + 1)
        ('\n' :: ((spell ts).toList ++ suffix)) (by omega)
      have ht' := ht fuel stop suffix rest hb (by omega)
      rw [heq]
      simp [lexGroup, hquote, hd, ht']

private theorem spells_node (n : Nat) {ts : List Token}
    (ht : Spells ts) : Spells (.node n :: ts) := by
  intro fuel stop suffix rest hb hf
  have hlen : (Nat.toDigits 10 n).length + 3 + (spell ts).length + 1 ≤ fuel := by
    have hn : (toString n).length = (Nat.toDigits 10 n).length := by
      rw [Nat.toString_eq_ofList_toDigits]
      simp
    simp only [spell_cons, spellToken, String.length_append, hn,
      show "\n".length = 1 from rfl, show "n_".length = 2 from rfl] at hf
    omega
  have hname : some 'n' ≠ stop := by cases hb <;> decide
  cases fuel with
  | zero => omega
  | succ fuel =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have heq : (spell (.node n :: ts)).toList ++ suffix =
          'n' :: '_' :: (Nat.toDigits 10 n ++ '\n' :: ((spell ts).toList ++ suffix)) := by
        simp [spell_cons, spellToken, List.append_assoc]
      have hd := canonical_node_scanner_roundtrip n (fuel + 1) '\n'
        ((spell ts).toList ++ suffix) (by decide) (by omega)
      have ht' := ht fuel stop suffix rest hb (by omega)
      rw [heq]
      simp [lexGroup, nameChar, hname, hd, ht']

private theorem spells_paren {inside ts : List Token}
    (hi : Spells inside) (ht : Spells ts) : Spells (.paren inside :: ts) := by
  intro fuel stop suffix rest hb hf
  have hlen : (spell inside).length + 3 + (spell ts).length + 1 ≤ fuel := by
    rw [spell_cons, spellToken] at hf
    change ("(" ++ spell inside ++ ")" ++ "\n" ++ spell ts).length + 1 ≤ fuel at hf
    simp only [String.length_append, show "(".length = 1 from rfl,
      show ")".length = 1 from rfl, show "\n".length = 1 from rfl] at hf
    omega
  have hopen : some '(' ≠ stop := by cases hb <;> decide
  cases fuel with
  | zero => omega
  | succ fuel =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have heq : (spell (.paren inside :: ts)).toList ++ suffix =
          '(' :: ((spell inside).toList ++ ')' :: '\n' :: ((spell ts).toList ++ suffix)) := by
        simp [spellToken, spell, List.append_assoc]
      have hi' := hi (fuel + 1) (some ')')
        (')' :: '\n' :: ((spell ts).toList ++ suffix))
        ('\n' :: ((spell ts).toList ++ suffix)) (.paren _) (by omega)
      have ht' := ht fuel stop suffix rest hb (by omega)
      rw [heq, lexGroup]
      simp only [hopen, ite_false]
      rw [hi']
      change (lexGroup fuel stop ((spell ts).toList ++ suffix)).bind
        (fun following => some (Token.paren inside :: following.1, following.2)) = _
      rw [ht']
      rfl

private theorem spells_brace {inside ts : List Token}
    (hi : Spells inside) (ht : Spells ts) : Spells (.brace inside :: ts) := by
  intro fuel stop suffix rest hb hf
  have hlen : (spell inside).length + 3 + (spell ts).length + 1 ≤ fuel := by
    rw [spell_cons, spellToken] at hf
    change ("{" ++ spell inside ++ "}" ++ "\n" ++ spell ts).length + 1 ≤ fuel at hf
    simp only [String.length_append, show "{".length = 1 from rfl,
      show "}".length = 1 from rfl, show "\n".length = 1 from rfl] at hf
    omega
  have hopen : some '{' ≠ stop := by cases hb <;> decide
  cases fuel with
  | zero => omega
  | succ fuel =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have heq : (spell (.brace inside :: ts)).toList ++ suffix =
          '{' :: ((spell inside).toList ++ '}' :: '\n' :: ((spell ts).toList ++ suffix)) := by
        simp [spellToken, spell, List.append_assoc]
      have hi' := hi (fuel + 1) (some '}')
        ('}' :: '\n' :: ((spell ts).toList ++ suffix))
        ('\n' :: ((spell ts).toList ++ suffix)) (.brace _) (by omega)
      have ht' := ht fuel stop suffix rest hb (by omega)
      rw [heq, lexGroup]
      simp only [hopen, ite_false]
      rw [hi']
      change (lexGroup fuel stop ((spell ts).toList ++ suffix)).bind
        (fun following => some (Token.brace inside :: following.1, following.2)) = _
      rw [ht']
      rfl

-- Compose proved scanner contracts without unfolding the scanner during unification.
attribute [local irreducible] Spells

private theorem valueStatements_spells_append (v : Value) (next : Nat)
    (ts : List Token) (ht : Spells ts) :
    Spells (valueStatements v next ++ ts) := by
  induction v generalizing next ts <;>
    simp only [valueStatements, valueStatement, List.append_assoc,
      List.cons_append, List.nil_append]
  all_goals
    repeat' first
    | apply_assumption
    | exact spells_nil
    | apply spells_decimal
    | apply spells_node
    | apply spells_paren
    | apply spells_atom (by decide) (by
        intro fuel stop input hs
        rcases hs with rfl | rfl | rfl <;> rfl)

private theorem value_spells (v : Value) : Spells (valueTokens v) := by
  rw [valueTokens_eq]
  exact spells_brace
    (valueStatements_spells_append v 0 _ (spells_node _ spells_nil)) spells_nil

/-- Structural delimiter budgets for literal construction. Depth zero contains
only atoms, decimals and node names. Depth one additionally permits constructor
parentheses with depth-zero arguments, but no braces. Depth two permits the
outer block containing depth-one statements. Thus every derivation bounds
delimiter nesting by its index, without depending on the number of statements. -/
private inductive LiteralDepth : Nat → List Token → Prop where
  | nil {depth : Nat} : LiteralDepth depth []
  | atom {depth : Nat} {text : String} {ts : List Token} :
      LiteralDepth depth ts → LiteralDepth depth (.atom text :: ts)
  | decimal {depth n : Nat} {ts : List Token} :
      LiteralDepth depth ts → LiteralDepth depth (.decimal n :: ts)
  | node {depth n : Nat} {ts : List Token} :
      LiteralDepth depth ts → LiteralDepth depth (.node n :: ts)
  | paren {inside ts : List Token} :
      LiteralDepth 0 inside → LiteralDepth 1 ts →
      LiteralDepth 1 (.paren inside :: ts)
  | brace {inside ts : List Token} :
      LiteralDepth 1 inside → LiteralDepth 2 ts →
      LiteralDepth 2 (.brace inside :: ts)

private theorem valueStatements_depth_append (v : Value) (next : Nat)
    (ts : List Token) (ht : LiteralDepth 1 ts) :
    LiteralDepth 1 (valueStatements v next ++ ts) := by
  induction v generalizing next ts <;>
    simp only [valueStatements, valueStatement, List.append_assoc,
      List.cons_append, List.nil_append]
  all_goals
    repeat' first
    | apply_assumption
    | exact LiteralDepth.nil
    | apply LiteralDepth.atom
    | apply LiteralDepth.decimal
    | apply LiteralDepth.node
    | apply LiteralDepth.paren

/-- Every emitted literal has delimiter depth at most two: its block and a
constructor's parentheses. Even arbitrarily deep values add only statements. -/
private theorem valueTokens_depth_two (v : Value) :
    LiteralDepth 2 (valueTokens v) := by
  rw [valueTokens_eq]
  exact LiteralDepth.brace
    (valueStatements_depth_append v 0 _ (.node .nil)) .nil

private theorem shape_spells_append (s : Shape) (ts : List Token) (ht : Spells ts) :
    Spells (shapeTokens s ++ ts) := by
  induction s generalizing ts <;>
    simp only [shapeTokens, List.cons_append, List.nil_append]
  all_goals
    repeat' first
    | apply_assumption
    | exact spells_nil
    | apply spells_paren
    | apply spells_atom (by decide) (by
        intro fuel stop input hs
        rcases hs with rfl | rfl | rfl <;> rfl)
  case sum.hi v w ihv ihw =>
    simpa only [List.append_nil] using ihw [] spells_nil
  case product.hi v w ihv ihw =>
    simpa only [List.append_nil] using ihw [] spells_nil

private theorem shape_spells (s : Shape) : Spells (shapeTokens s) := by
  simpa only [List.append_nil] using shape_spells_append s [] spells_nil

private theorem blockBody_spells_append (block : Graph.Block)
    (ts : List Token) (ht : Spells ts) :
    Spells (blockBody block ++ ts) := by
  cases block <;>
    simp only [blockBody, cached, call, List.cons_append,
      List.nil_append, List.append_assoc]
  all_goals
    repeat' first
    | exact ht
    | exact spells_nil
    | exact value_spells _
    | exact shape_spells _
    | apply shape_spells_append
    | apply spells_decimal
    | apply spells_node
    | apply spells_paren
    | apply spells_brace
    | apply spells_atom (by decide) (by
        intro fuel stop input hs
        rcases hs with rfl | rfl | rfl <;> rfl)

private theorem emitBlocks_spells (blocks : List Graph.Block) (next : Nat)
    (acc : List Token) (hacc : Spells acc) :
    Spells (emitBlocks blocks next acc) := by
  induction blocks generalizing next acc with
  | nil => exact hacc
  | cons block rest ih =>
    apply ih
    have hbody : Spells (blockBody block) := by
      simpa only [List.append_nil] using
        blockBody_spells_append block [] spells_nil
    simp only [declaration, List.cons_append, List.nil_append]
    repeat' first
    | exact hbody
    | exact hacc
    | exact spells_nil
    | apply spells_node
    | apply spells_paren
    | apply spells_brace
    | apply spells_atom (by decide) (by
        intro fuel stop input hs
        rcases hs with rfl | rfl | rfl <;> rfl)

private theorem graphTokens_spells (program : Graph.Program) :
    Spells (graphTokens program) := by
  simp only [graphTokens, entry, List.cons_append, List.nil_append]
  repeat' first
  | exact emitBlocks_spells program.nodes.toList 0 [] spells_nil
  | exact spells_nil
  | apply spells_node
  | apply spells_paren
  | apply spells_brace
  | apply spells_atom (by decide) (by
      intro fuel stop input hs
      rcases hs with rfl | rfl | rfl <;> rfl)

/-- Every graph token is scanned from the emitted bytes, independently of
both the graph parser and the expected Code. -/
theorem lex_render (prepared : Prepared) :
    lex (render prepared) = some (tokens prepared) := by
  have h := graphTokens_spells prepared.program
  unfold Spells at h
  specialize h ((spell (tokens prepared)).length + 1) none [] []
    Boundary.eof (Nat.le_refl _)
  simp only [List.append_nil] at h
  unfold lex render
  change (do
      let (ts, rest) ← lexGroup ((spell (tokens prepared)).length + 1)
        none (spell (tokens prepared)).toList
      if rest.isEmpty then some ts else none) = some (tokens prepared)
  rw [show lexGroup ((spell (tokens prepared)).length + 1)
      none (spell (tokens prepared)).toList =
      some (tokens prepared, []) from h]
  rfl

def LexicalAgreement : Prop :=
  ∀ prepared : Prepared, lex (render prepared) = some (tokens prepared)

theorem lexicalAgreement : LexicalAgreement := lex_render

def parseText (fuel : Nat) (text : String) : Option Code := do
  parse fuel (← lex text)

theorem render_link (c : Code) :
    parseText (height (prepare c)) (render (prepare c)) = some c := by
  simp [parseText, lex_render, parse_tokens, prepare, Graph.decode_compile]

/-- Validation compares ordered graph structures, not expanded trees or bytes
against a re-rendered candidate. -/
def check (fuel : Nat) (expected : Prepared) (actual : List Token) : Bool :=
  decide (parseGraph fuel actual = some expected.program)

theorem check_tokens (prepared : Prepared) :
    check (height prepared) prepared (tokens prepared) = true := by
  simp [check, parseGraph_tokens]

theorem check_sound (fuel : Nat) (expected : Prepared) (actual : List Token)
    (h : check fuel expected actual = true) :
    parseGraph fuel actual = some expected.program := by
  simpa [check] using h

theorem reject_changed_meaning (fuel : Nat) (expected : Prepared)
    (changed : Code) (actual : List Token)
    (different : Graph.decode expected.program ≠ some changed)
    (parsed : parse fuel actual = some changed) :
    check fuel expected actual = false := by
  cases hc : check fuel expected actual with
  | false => rfl
  | true =>
    have heq := check_sound fuel expected actual hc
    simp [parse, heq] at parsed
    exact False.elim (different parsed)

def checkText (expected : Prepared) (text : String) : Bool :=
  match lex text with
  | some ts => decide (parseGraph (height expected) ts = some expected.program)
  | none => false

theorem checkText_render (prepared : Prepared) :
    checkText prepared (render prepared) = true := by
  simp [checkText, lex_render, parseGraph_tokens]

theorem checkText_sound (expected : Code) (text : String)
    (h : checkText (prepare expected) text = true) :
    parseText (height (prepare expected)) text = some expected := by
  cases hlex : lex text with
  | none => simp [checkText, hlex] at h
  | some ts =>
    have hp : parseGraph (height (prepare expected)) ts =
        some (prepare expected).program := by
      simpa [checkText, hlex] using h
    simp only [parseText, hlex, parse]
    change (parseGraph (height (prepare expected)) ts >>= Graph.decode) =
      some expected
    rw [hp]
    simpa [prepare] using Graph.decode_compile expected

theorem reject_changed_text (expected changed : Code) (text : String)
    (different : changed ≠ expected)
    (parsed : parseText (height (prepare expected)) text = some changed) :
    checkText (prepare expected) text = false := by
  cases hc : checkText (prepare expected) text with
  | false => rfl
  | true =>
    have hs := checkText_sound expected text hc
    rw [parsed] at hs
    exact False.elim (different (Option.some.inj hs))

end Ral.Native.Rust
