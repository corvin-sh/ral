import Ral.DomainScalar

namespace Ral.ResultUsageData
open Library DomainStorage DomainStorage.Verified
abbrev V := DomainStorage.Verified

/-- A nominal usage description, not a program IR. `variant` and `result` are
    deliberately different even when their erased payloads have the same shape.
    Result carries the complete producer identity (call/parameter provenance),
    not a hash. Distinct producers require distinct identities; aliases reuse an
    identity. Source elaboration establishing that condition belongs to the production compiler migration. -/
inductive Shape where
  | unit | number | bit
  | record (left right : Shape)
  | variant (left right : Shape)
  | result (ok error : Shape)
  deriving DecidableEq

abbrev Origin := Ty.list BinaryNatural.type
abbrev Path := Ty.list .nat
abbrev Item := Ty.product Origin Path
abbrev Items := Ty.list Item
abbrev Origins := Ty.list Origin

def Shape.ty : Shape → Ty
  | .unit => .unit
  | .number => BinaryNatural.type
  | .bit => .boolean
  | .record a b => .product a.ty b.ty
  | .variant a b => .sum a.ty b.ty
  | .result a b => .product Origin (.sum a.ty b.ty)

def Shape.optional (a : Shape) : Shape := .variant .unit a

/-- Full producer identity and current alias path are separate. Equal origins at
    different paths remain two items; projection never merges their paths. -/
def item (origin : Checked Origin) (path : List Nat) : Checked Item :=
  .pair origin (sequence (path.map Checked.nat))
def origin (x : Checked Item) : Checked Origin := x.parts.1

def prefixItem (tag : Nat) (x : Checked Item) : Checked Item :=
  .pair x.parts.1 (sequence (.nat tag :: sequenceValues x.parts.2))

def obligations : (s : Shape) → Checked s.ty → List (Checked Item)
  | .unit, _ => []
  | .number, _ => []
  | .bit, _ => []
  | .record a b, x =>
      (obligations a x.parts.1).map (prefixItem 0) ++
      (obligations b x.parts.2).map (prefixItem 1)
  | .variant a b, x => match x.branch with
      | .inl v => (obligations a v).map (prefixItem 2)
      | .inr v => (obligations b v).map (prefixItem 3)
  | .result a b, x => item x.parts.1 [] :: (match x.parts.2.branch with
      | .inl v => (obligations a v).map (prefixItem 4)
      | .inr v => (obligations b v).map (prefixItem 5))

private theorem pair_eta (x : Checked (.product a b)) :
    Checked.pair x.parts.1 x.parts.2 = x := by
  obtain ⟨v, h⟩ := x; cases h; rfl

def appendList : V (.product (.list a) (.list a)) (.list a) where
  code := Library.append a
  model x := sequence (sequenceValues x.parts.1 ++ sequenceValues x.parts.2)
  correct x := by
    have h := Library.append_spec (sequenceValues x.parts.1) (sequenceValues x.parts.2)
    simpa only [sequence_sequenceValues, pair_eta] using h

def consList : V (.product a (.list a)) (.list a) where
  code := (Library.sequenceCons (PureTerm.first (PureTerm.ref .zero))
    (PureTerm.second (PureTerm.ref .zero))).toFunction
  model x := sequence (x.parts.1 :: sequenceValues x.parts.2)
  correct x := by
    change Checked.roll (d := .sum (.constant .unit) (.product (.constant a) .recursive))
      (.right (.pair x.parts.1 x.parts.2)) =
      Checked.roll (d := .sum (.constant .unit) (.product (.constant a) .recursive))
        (.right (.pair x.parts.1 (sequence (sequenceValues x.parts.2))))
    rw [sequence_sequenceValues]

def mapList (f : V a b) : V (.list a) (.list b) where
  code := Library.map f.code
  model x := sequence ((sequenceValues x).map f.model)
  correct x := by
    have h := Library.map_spec f.code (sequenceValues x)
    have exactFunction : f.code.meaning = f.model := funext f.correct
    simpa only [sequence_sequenceValues, exactFunction] using h

def prefixPaths (tag : Nat) : V Items Items :=
  mapList (pair fst ((pair (constant (.nat tag)) snd).andThen consList))

def collect : (s : Shape) → V s.ty Items
  | .unit => constant (sequence [])
  | .number => constant (sequence [])
  | .bit => constant (sequence [])
  | .record a b =>
      (pair (fst.andThen ((collect a).andThen (prefixPaths 0)))
        (snd.andThen ((collect b).andThen (prefixPaths 1)))).andThen appendList
  | .variant a b => DomainScalar.handleResult
      ((collect a).andThen (prefixPaths 2)) ((collect b).andThen (prefixPaths 3))
  | .result a b =>
      (pair (pair fst (constant (sequence [])))
        (snd.andThen (DomainScalar.handleResult
          ((collect a).andThen (prefixPaths 4)) ((collect b).andThen (prefixPaths 5))))).andThen consList

theorem prefix_model (tag : Nat) (xs : Checked Items) :
    (prefixPaths tag).model xs = sequence ((sequenceValues xs).map (prefixItem tag)) := rfl

theorem collect_model (s : Shape) (x : Checked s.ty) :
    (collect s).model x = sequence (obligations s x) := by
  induction s with
  | unit => rfl
  | number => rfl
  | bit => rfl
  | record a b ia ib =>
      simp only [collect, andThen, pair, fst, snd, appendList, prefix_model,
        ia, ib, sequenceValues_sequence, Checked.parts_pair, obligations]
  | variant a b ia ib =>
      simp only [collect, DomainScalar.handleResult, obligations]
      cases x.branch <;> simp only [andThen, prefix_model, ia, ib, sequenceValues_sequence]
  | result a b ia ib =>
      simp only [collect, andThen, pair, fst, snd, constant, consList,
        DomainScalar.handleResult, Checked.parts_pair, obligations, item]
      cases x.parts.2.branch <;>
        simp only [prefix_model, ia, ib, sequenceValues_sequence, List.map_nil]

theorem collect_spec (s : Shape) (x : Checked s.ty) :
    (collect s).code.meaning x = sequence (obligations s x) := by
  rw [(collect s).correct, collect_model]

/-- Every occurrence is visited, including nested Err values. No numeric work
    allowance or frontier storage bound appears in this structural traversal. -/
theorem result_root (a b : Shape) (x : Checked (Shape.result a b).ty) :
    item x.parts.1 [] ∈ obligations (.result a b) x := by
  exact List.mem_cons_self

theorem prefix_origin (tag : Nat) (x : Checked Item) :
    origin (prefixItem tag x) = origin x := rfl

/-- Local pending occurrences, exact match history, and the complete registered
    occurrence history. Framed calls may scope the first component, but MUST
    retain the third: a consumed or sibling producer can never become fresh. -/
abbrev Ledger := Ty.product Items (.product Origins Items)
abbrev Flow (s : Shape) := Ty.product Ledger s.ty

def active (x : Checked (Flow s)) := sequenceValues x.parts.1.parts.1
def handled (x : Checked (Flow s)) := sequenceValues x.parts.1.parts.2.parts.1
def registered (x : Checked (Flow s)) := sequenceValues x.parts.1.parts.2.parts.2

/-- `producerAt` is supplied by faithful source elaboration, not inferred from
    runtime tags. Identity equality must mean the SAME production event, including
    at parameter/call boundaries. A repeated nested tag for distinct events does
    not satisfy this premise; genuine record aliases may share an identity. -/
def InitialProvenance (s : Shape) (x : Checked s.ty)
    (producerAt : Checked Path → Nat) : Prop :=
  ∀ left ∈ obligations s x, ∀ right ∈ obligations s x,
    origin left = origin right ↔ producerAt left.parts.2 = producerAt right.parts.2

def Covered (required : List (Checked Item)) (done : List (Checked Origin))
    (retained : List (Checked Item)) : Prop :=
  ∀ entry ∈ required, origin entry ∈ done ∨
    ∃ alias ∈ retained, origin alias = origin entry

/-- Coverage is by exact producer identity, never just equal counts, equal value
    representation, equal tags, or an equality of current alias paths. -/
theorem covered_alias (required retained : List (Checked Item))
    (done : List (Checked Origin)) (h : Covered required done retained)
    (entry : Checked Item) (member : entry ∈ required)
    (unhandled : origin entry ∉ done) :
    ∃ alias ∈ retained, origin alias = origin entry :=
  (h entry member).resolve_left unhandled

end Ral.ResultUsageData
