namespace Ral.ProofNative.Source

/-- For event traversal only, the limit occupies the initializer position
of a silent binding. Its events see the outer scope; `following` introduces
the Int index for the body alone. No value is assigned by this projection. -/
def eventChildren : Tree → List Tree
  | .bounded (some id) limit body => [.decl id "Int" limit, body]
  | t => children t

/- The specification is a derivation on the original syntax, not a fold over
compiler events. Every subtree participates, even one contributing no events.
Siblings concatenate without a gap; the parent occurs only after its children. -/
mutual
  inductive Visits : Scope → Tree → Nat → List Event → Prop where
    | node {s t start trace ranges localEvents}
        (args : VisitsAll (inside s t) (eventChildren t) start trace ranges)
        (rule : emit s t ranges = .ok localEvents) : Visits s t start (trace ++ localEvents)
  inductive VisitsAll : Scope → List Tree → Nat → List Event → List Span → Prop where
    | nil {s start} : VisitsAll s [] start [] []
    | cons {s t ts start left right ranges}
        (head : Visits s t start left)
        (tail : VisitsAll (following s t) ts (start + left.length) right ranges) :
        VisitsAll s (t :: ts) start (left ++ right) ((start, start + left.length) :: ranges)
end

/-- A second characterization of the intervals: indexing into the *final*
parent stream recovers each child's exact trace, including empty arguments. -/
theorem child_interval {s ts start events spans}
    (h : VisitsAll s ts start events spans) {i : Nat} {t : Tree} (ht : ts[i]? = some t) :
    ∃ a b ctx, spans[i]? = some (a,b) ∧ start ≤ a ∧ a ≤ b ∧ b ≤ start + events.length ∧
      Visits ctx t a ((events.drop (a-start)).take (b-a)) := by
  induction ts generalizing s start events spans i with
  | nil => simp at ht
  | cons u us ih =>
    cases h with
    | @cons _ _ _ _ left right ranges head tail =>
      cases i with
      | zero =>
        simp at ht
        subst t
        refine ⟨start, start + left.length, s, rfl, by omega, by omega, ?_, ?_⟩
        · simp
        · simpa using head
      | succ i =>
        obtain ⟨a,b,ctx,hi,ha,hab,hb,hv⟩ := ih tail (i := i) (by simpa using ht)
        refine ⟨a,b,ctx,by simpa using hi,by omega,hab,?_,?_⟩
        · simp only [List.length_append]; omega
        · rw [List.drop_append, List.drop_eq_nil_of_le (by omega : left.length ≤ a - start),
              List.nil_append, show a - start - left.length = a - (start + left.length) by omega]
          exact hv

abbrev Visitor := (s : Scope) → (t : Tree) → (start : Nat) →
  Except String { trace : List Event // Visits s t start trace }

private def walkAll (visit : Visitor) (s : Scope) (start : Nat) : (ts : List Tree) →
    Except String { p : List Event × List Span // VisitsAll s ts start p.1 p.2 }
  | [] => .ok ⟨([], []), .nil⟩
  | t :: ts => do
    let ⟨left, hleft⟩ ← visit s t start
    let stop := start + left.length
    let ⟨(right, spans), hright⟩ ← walkAll visit (following s t) stop ts
    return ⟨(left ++ right, (start,stop) :: spans), .cons hleft hright⟩

/-- Erasure removes only derivations. Fuel exhaustion is an explicit refusal,
not permission to truncate the children or to count a partially visited body. -/
def walk : Nat → Visitor
  | 0 => fun _ _ _ => .error "source expression depth exceeded"
  | depth+1 => fun s t start => do
    let ⟨(trace, spans), h⟩ ← walkAll (walk depth) (inside s t) start (eventChildren t)
    match he : emit s t spans with
    | .error msg => throw msg
    | .ok last => return ⟨trace ++ last, .node h he⟩

structure Row where
  name : String
  params : List Parameter
  result : String
  events : List Event
  deriving Repr, DecidableEq

def startScope (units : List UnitSource) (owner : String) (d : Decl) : Scope :=
  ⟨units, owner, d.params.map (fun p => (p.name,p.ty)), ""⟩

def Matches (units : List UnitSource) (owner : String) (d : Decl) (r : Row) : Prop :=
  r.name = qualify owner d.name ∧ r.params = d.params ∧ r.result = d.result ∧
    Visits (startScope units owner d) d.body 0 r.events

private def disagreement (name : String) (expected actual : List Event) : String := Id.run do
  let mut i := 0
  for a in expected, b in actual do
    if a ≠ b then return s!"{name} event {i}: expected {repr a}, got {repr b}"
    i := i + 1
  return s!"{name}: expected {expected.length} events, got {actual.length} or different signature"

def checkDecl (units : List UnitSource) (owner : String) (d : Decl) (r : Row) : Except String Unit :=
  match walk 4096 (startScope units owner d) d.body 0 with
  | .error msg => .error msg
  | .ok checked =>
    if r = (⟨qualify owner d.name, d.params, d.result, checked.val⟩ : Row) then .ok ()
    else .error (disagreement r.name checked.val r.events)

theorem checkDecl_sound (units : List UnitSource) (owner : String) (d : Decl) (r : Row)
    (ok : checkDecl units owner d r = .ok ()) : Matches units owner d r := by
  unfold checkDecl at ok
  cases h : walk 4096 (startScope units owner d) d.body 0 with
  | error msg => simp [h] at ok
  | ok checked =>
    by_cases same : r = (⟨qualify owner d.name, d.params, d.result, checked.val⟩ : Row)
    · subst r; exact ⟨rfl,rfl,rfl,checked.property⟩
    · simp [h, same] at ok

/-- Not just occurrence counts: two accepted projections for the same
declaration must agree on every event and every argument boundary. -/
theorem checkDecl_unique {units owner d r r'}
    (a : checkDecl units owner d r = .ok ()) (b : checkDecl units owner d r' = .ok ()) : r = r' := by
  unfold checkDecl at a b
  cases h : walk 4096 (startScope units owner d) d.body 0 with
  | error msg => simp [h] at a
  | ok checked =>
    by_cases left : r = (⟨qualify owner d.name, d.params, d.result, checked.val⟩ : Row)
    · by_cases right : r' = (⟨qualify owner d.name, d.params, d.result, checked.val⟩ : Row)
      · exact left.trans right.symm
      · simp [h, right] at b
    · simp [h, left] at a

end Ral.ProofNative.Source
