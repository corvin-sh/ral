import Ral.ClientPolicyData
import Ral.RetentionData

namespace Ral.ProtocolData
open Library PolicyConstruction PolicyConstruction.Calculation

set_option backward.isDefEq.respectTransparency.types false

abbrev Bytes := Ty.list .nat
abbrev Number := BinaryNatural.type
abbrev Signed := Ty.sum Number Number

/-- Complete UTF-8 bytes, not hashes or truncated identifiers. -/
def bytes (s : String) : Checked Bytes :=
  sequence (s.toUTF8.data.toList.map (fun b => Checked.nat b.toNat))

def invoke (f : PureFunction a b) (x : Calculation context a) : Calculation context b :=
  ⟨PureTerm.call f x.term, fun env => f.meaning (x.model env), by
    intro env; simp only [PureTerm.call_value, x.agrees]⟩

def same (e : Equality a) (x y : Calculation context a) : Calculation context .boolean :=
  ⟨(invoke e.compare (tuple x y)).term,
    fun env => boolean (decide (x.model env = y.model env)), by
      intro env; rw [(invoke e.compare (tuple x y)).agrees]; exact e.correct _ _⟩

def binary (n : Nat) : Calculation context Number := constant (BinaryNatural.encode n)
def le (x y : Calculation context Number) : Calculation context .boolean :=
  ⟨(invoke BinaryNatural.lessEqual (tuple x y)).term,
    fun env => boolean (decide (BinaryNatural.value (x.model env) ≤ BinaryNatural.value (y.model env))), by
      intro env; rw [(invoke BinaryNatural.lessEqual (tuple x y)).agrees]
      exact BinaryNatural.lessEqual_checked _ _⟩
def size (x : Calculation context (.list a)) : Calculation context Number :=
  ⟨(invoke (BinaryNatural.length a) x).term,
    fun env => BinaryNatural.encode (sequenceValues (x.model env)).length, by
      intro env; rw [(invoke (BinaryNatural.length a) x).agrees]
      exact BinaryNatural.length_checked _⟩

def allElement (predicate : Calculation [a] .boolean) :
    PureFunction (.product .unit a) .boolean :=
  (PureTerm.call predicate.function (PureTerm.second (PureTerm.ref .zero))).toFunction
theorem allElement_spec (predicate : Calculation [a] .boolean) (c : Checked .unit) (x : Checked a) :
    (allElement predicate).meaning (.pair c x) =
      boolean (DomainAuthority.truth (predicate.model (Environment.empty.cons x))) := by
  simp only [allElement, PureTerm.toFunction_meaning, PureTerm.call_value,
    PureTerm.second_value, PureTerm.ref_value, Environment.cons, Checked.parts_pair,
    Calculation.function_spec, DomainAuthority.boolean_truth]

def all (predicate : Calculation [a] .boolean) (xs : Calculation context (.list a)) :
    Calculation context .boolean :=
  let checker := RetentionData.allWith (allElement predicate)
  ⟨(invoke checker (tuple (constant Checked.unit) xs)).term,
    fun env => boolean ((sequenceValues (xs.model env)).all
      (fun x => DomainAuthority.truth (predicate.model (Environment.empty.cons x)))), by
    intro env
    rw [(invoke checker (tuple (constant Checked.unit) xs)).agrees]
    change checker.meaning (.pair Checked.unit (xs.model env)) = _
    exact RetentionData.allWith_spec (allElement predicate)
      (fun _ x => DomainAuthority.truth (predicate.model (Environment.empty.cons x)))
      (allElement_spec predicate) (.pair Checked.unit (xs.model env))⟩

/-- Structural schema combinators run validators, not supplied validity flags.
    The P0 type carries record/sum shape; full names remain in the declaration.
    A wire adapter must faithfully decode names, duplicates, order and syntax to
    this shape. In particular a missing field cannot be replaced with a default. -/
abbrev Validator (a : Ty) := Calculation [a] .boolean

def unsigned (lo hi : Nat) : Validator Number :=
  let x := inputVar (a := Number) .zero
  conjunction (le (binary lo) x) (le x (binary hi))

def signed (negativeMaximum positiveMaximum : Nat) : Validator Signed :=
  let f : PureFunction Signed .boolean :=
    (PureTerm.cases (PureTerm.ref .zero)
      (PureTerm.call (unsigned 0 negativeMaximum).function (PureTerm.ref .zero))
      (PureTerm.call (unsigned 0 positiveMaximum).function (PureTerm.ref .zero))).toFunction
  invoke f (inputVar .zero)

/-- Signed left n denotes -(n+1); callers use maximum magnitude minus one. -/
def record (a : Validator left) (b : Validator right) : Validator (.product left right) :=
  let x := inputVar (a := .product left right) .zero
  conjunction (invoke a.function x.fst) (invoke b.function x.snd)

def variant (a : Validator left) (b : Validator right) : Validator (.sum left right) :=
  invoke (PureTerm.cases (PureTerm.ref .zero)
    (PureTerm.call a.function (PureTerm.ref .zero))
    (PureTerm.call b.function (PureTerm.ref .zero))).toFunction (inputVar .zero)

def unitSchema : Validator .unit := flag true
def booleanSchema : Validator .boolean := flag true

def boundedBytes (maximum : Nat) : Validator Bytes :=
  let x := inputVar (a := Bytes) .zero
  conjunction (le (size x) (binary maximum))
    (all (atMost (inputVar .zero) (natural 255)) x)

/-- Reverse UTF-8 DFA. Count 4 is absorbing invalid; second component retains
    the first suffix byte to exclude overlong forms, surrogates and > U+10FFFF. -/
abbrev UTF8State := Ty.product .nat .nat
def utf8Step : Calculation [.product .nat UTF8State] UTF8State :=
  let x := inputVar (a := .product .nat UTF8State) .zero
  let b := x.fst
  let n := x.snd.fst
  let next := x.snd.snd
  let range := fun lo hi => conjunction (atMost (natural lo) b) (atMost b (natural hi))
  let finish := fun count guard => choose
    (conjunction (equalNat n (natural count)) guard) (natural 0) (natural 4)
  tuple
    (choose (atMost b (natural 127)) (finish 0 (flag true))
      (choose (range 128 191)
        (choose (atMost n (natural 2)) (plus n (natural 1)) (natural 4))
        (choose (range 194 223) (finish 1 (flag true))
          (choose (range 224 239)
            (finish 2 (conjunction
              (disjunction (negation (equalNat b (natural 224))) (atMost (natural 160) next))
              (disjunction (negation (equalNat b (natural 237))) (atMost next (natural 159)))))
            (choose (range 240 244)
              (finish 3 (conjunction
                (disjunction (negation (equalNat b (natural 240))) (atMost (natural 144) next))
                (disjunction (negation (equalNat b (natural 244))) (atMost next (natural 143)))))
              (natural 4)))))) b

/-- Generic scan lemma keeps the concrete DFA code opaque during fold induction. -/
def scanBody (step : PureFunction (.product .nat UTF8State) UTF8State) :
    PureTerm [.sum .unit (.product .nat UTF8State), Bytes] UTF8State :=
  PureTerm.cases (PureTerm.ref .zero)
    (PureTerm.literal (.pair (.nat 0) (.nat 0)))
    (PureTerm.call step (PureTerm.ref .zero))
theorem scan_loop (step : PureFunction (.product .nat UTF8State) UTF8State)
    (env : Environment [Bytes]) (xs : List (Checked .nat)) :
    (PureTerm.sequenceFoldRun (scanBody step) env xs).value =
      xs.foldr (fun b state => step.meaning (.pair b state)) (.pair (.nat 0) (.nat 0)) := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    change ((scanBody step).run (env.cons (.right (.pair b
      (PureTerm.sequenceFoldRun (scanBody step) env bs).value)))).value = _
    rw [ih]
    simp only [scanBody, PureTerm.cases_value, PureTerm.ref_value,
      Environment.cons, Checked.branch_right, PureTerm.call_value, List.foldr_cons]

def utf8Body : PureTerm [.sum .unit (.product .nat UTF8State), Bytes] UTF8State :=
  scanBody utf8Step.function
def utf8Scan : PureFunction Bytes UTF8State :=
  (PureTerm.sequenceFold (PureTerm.ref .zero) utf8Body).toFunction
def utf8Model (xs : List (Checked .nat)) : Checked UTF8State :=
  xs.foldr (fun b state => utf8Step.model (Environment.empty.cons (.pair b state)))
    (.pair (.nat 0) (.nat 0))
theorem utf8_loop (env : Environment [Bytes]) (xs : List (Checked .nat)) :
    (PureTerm.sequenceFoldRun utf8Body env xs).value = utf8Model xs := by
  simpa only [utf8Body, utf8Model, Calculation.function_spec] using
    scan_loop utf8Step.function env xs
theorem utf8Scan_spec (x : Checked Bytes) :
    utf8Scan.meaning x = utf8Model (sequenceValues x) :=
  utf8_loop (Environment.empty.cons x) _

def text (maximum : Nat) : Validator Bytes :=
  conjunction (boundedBytes maximum)
    (equalNat (invoke utf8Scan (inputVar .zero)).fst (natural 0))

/-- Named enums compare complete byte strings; no caller-chosen numeric tag. -/
def enumeration (names : List String) : Validator Bytes :=
  names.foldr (fun name rest => disjunction
    (same (sequenceEquality natEquality) (inputVar .zero) (constant (bytes name))) rest) (flag false)

/-- Field-name sets are checked without losing duplicate/unknown-member evidence.
    Every declared name must occur, and total count must be exact. Declarations
    must have distinct names. Value slots are in declaration order. -/
def fieldNames (names : List String) : Validator (.list Bytes) :=
  let xs := inputVar (a := .list Bytes) .zero
  let present := names.foldr (fun name rest => conjunction
    (negation (all (negation (same (sequenceEquality natEquality)
      (inputVar .zero) (constant (bytes name)))) xs)) rest) (flag true)
  conjunction (same BinaryNatural.equality (size xs) (binary names.length)) present

/-- Enforce the schema on every actual value, retaining record membership input. -/
def namedRecord (names : List String) (body : Validator a) :
    Validator (.product (.list Bytes) a) := record (fieldNames names) body

def injectRight (x : Calculation context a) : Calculation context (.sum .nat a) :=
  ⟨PureTerm.right x.term, fun env => .right (x.model env), by
    intro env; simp only [PureTerm.right_value, x.agrees]⟩

/-- Ordered validation returns the first substantive source error. -/
def guardModel (guards : List (Nat × Validator a)) (value : Checked a)
    (result : Checked b) : Checked (.sum .nat b) :=
  guards.foldr (fun guard rest =>
    if DomainAuthority.truth (guard.2.model (Environment.empty.cons value))
      then rest else .left (.nat guard.1)) (.right result)
def guardedCalculation (guards : List (Nat × Validator a))
    (result : Calculation [a] b) : Calculation [a] (.sum .nat b) :=
  guards.foldr (fun guard rest => choose guard.2 rest
    (constant (.left (.nat guard.1)))) (injectRight result)
theorem guarded_model (guards : List (Nat × Validator a))
    (result : Calculation [a] b) (value : Checked a) :
    (guardedCalculation guards result).model (Environment.empty.cons value) =
      guardModel guards value (result.model (Environment.empty.cons value)) := by
  induction guards with
  | nil => rfl
  | cons guard rest ih =>
    simp only [guardedCalculation, guardModel, List.foldr_cons, choose, constant] at *
    rw [ih]
def guarded (guards : List (Nat × Validator a)) (result : Calculation [a] b) :
    PureFunction a (.sum .nat b) := (guardedCalculation guards result).function
theorem guarded_spec (guards : List (Nat × Validator a))
    (result : Calculation [a] b) (value : Checked a) :
    (guarded guards result).meaning value =
      guardModel guards value (result.model (Environment.empty.cons value)) := by
  rw [guarded, Calculation.function_spec, guarded_model]
theorem first_error (guard : Nat × Validator a) (rest : List (Nat × Validator a))
    (result : Calculation [a] b) (value : Checked a)
    (h : DomainAuthority.truth (guard.2.model (Environment.empty.cons value)) = false) :
    (guarded (guard :: rest) result).meaning value = .left (.nat guard.1) := by
  rw [guarded_spec]
  simp only [guardModel, List.foldr_cons, h, Bool.false_eq_true, ↓reduceIte]

theorem accepted_guards (guards : List (Nat × Validator a)) (value : Checked a)
    (result output : Checked b) (h : guardModel guards value result = .right output) :
    ∀ guard ∈ guards, DomainAuthority.truth (guard.2.model (Environment.empty.cons value)) = true := by
  induction guards with
  | nil => simp
  | cons first rest ih =>
    simp only [guardModel, List.foldr_cons] at h
    by_cases good : DomainAuthority.truth (first.2.model (Environment.empty.cons value)) = true
    · simp only [good, ↓reduceIte] at h
      intro guard member
      rcases List.mem_cons.mp member with equal | member
      · simpa only [equal] using good
      · exact ih h guard member
    · simp only [good, ↓reduceIte] at h
      have impossible := congrArg Checked.branch h
      simp only [Checked.branch_left, Checked.branch_right] at impossible
      cases impossible

def calculationDefinition (name : String) (code : Calculation [a] b) :
    Module.Definition (PureFunction a b) := ⟨⟨name, 1⟩, code.function⟩
def calculationSpecification (name : String) (code : Calculation [a] b) :
    Module.Specification (PureFunction a b) :=
  ⟨(calculationDefinition name code).identity, fun f =>
    ∀ x, f.meaning x = code.model (Environment.empty.cons x)⟩
theorem calculationCertificate (name : String) (code : Calculation [a] b) :
    Module.Certificate True (calculationSpecification name code) (calculationDefinition name code) :=
  ⟨fun _ => code.function_spec⟩
def calculationClient (name : String) (code : Calculation [a] b) : PureFunction a b :=
  (Module.importDefinition (calculationDefinition name code) (calculationSpecification name code)
    (calculationCertificate name code) True.intro).val
theorem calculationClient_spec (name : String) (code : Calculation [a] b) (x : Checked a) :
    (calculationClient name code).meaning x = code.model (Environment.empty.cons x) :=
  Module.import_sound _ _ (calculationCertificate name code) True.intro x

/-- Local computation contracts do not establish wire/parser or host facts. -/
structure HostPremises (FaithfulWireDecode ExactDeclarations CurrentAuthority
    TLSDNSAuthenticity TransportAndClock SQLiteAtomicity : Prop) : Prop where
  decoding : FaithfulWireDecode
  declarations : ExactDeclarations
  authority : CurrentAuthority
  transport : TLSDNSAuthenticity
  observation : TransportAndClock
  database : SQLiteAtomicity

end Ral.ProtocolData
