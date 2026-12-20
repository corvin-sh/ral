namespace Ral.ProofNative.Source

structure Token where
  text : String
  line : Nat
  kind : Nat -- punctuation 0, identifier 1, number 2, string 3
  deriving Repr, Inhabited, DecidableEq

structure Parameter where
  name : String
  ty : String
  access : String
  deriving Inhabited, Repr, DecidableEq

/-- Core syntax retaining literal contents and all expression positions.
Blocks retain source order. A scope introduces a name only for its subtree.
A case scope obtains its binder type from the scrutinee and case name. -/
inductive Tree where
  | atom (ty literal : String)
  | name (id : String)
  | field (base : Tree) (id : String)
  | borrow (mutable : Bool) (inner : Tree)
  | operator (op : String) (args : List Tree)
  | construct (ty : String) (fields : List String) (values : List Tree)
  | block (statements : List Tree)
  | ret (value : Tree)
  | discard (value : Tree)
  | cond (test yes no : Tree)
  | bounded (binder : Option String) (limit body : Tree)
  | jump (kind : String)
  | call (id : String) (line : Nat) (types : List String) (args : List Tree)
  | assign (target value : Tree)
  | decl (id ty : String) (value : Tree)
  | branch (scrutinee : Tree) (arms : List Tree)
  | arm (pattern : String) (binder : Option String) (body : Tree)
  deriving Inhabited, Repr

structure Decl where
  name : String
  params : List Parameter
  result : String
  body : Tree
  isPublic : Bool
  deriving Inhabited, Repr

structure UnitSource where
  owner : String
  imports : List String
  records : List (String × List (String × String))
  variants : List (String × List (String × Option String))
  functions : List Decl
  exports : List String
  deriving Inhabited, Repr

def qualify (owner id : String) : String := if id.contains '.' then id else owner ++ "." ++ id

/-- Access to a named root or field path. `hold` lasts for its continuation,
not for every following statement. An empty sequence has no effect. -/
inductive Flow where
  | read (path : List String)
  | consume (path : List String)
  | write (path : List String)
  | reset (root : String)
  | hold (exclusive : Bool) (path : List String) (body : Flow)
  | seq (steps : List Flow)
  | choice (arms : List Flow)
  | scoped (names : List String) (body : Flow)
  | loop (body : Flow)
  | stop
  | jump
  deriving Inhabited, Repr

structure Signature where
  /-- copy, move, shared, exclusive, or implicit (built-in shared borrow). -/
  params : List (String × String)
  result : String
  deriving Repr, DecidableEq

end Ral.ProofNative.Source
