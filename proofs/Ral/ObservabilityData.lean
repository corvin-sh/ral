import Ral.ProtocolData
import Ral.SourceTransaction

namespace Ral.ObservabilityData
open Library PolicyConstruction PolicyConstruction.Calculation ProtocolData

abbrev Trace := Ty.product Bytes (.product Bytes Bytes)
abbrev Headers := Ty.list (.option Bytes)
abbrev Event := Ty.product Bytes (.product Bytes (.product .unit (.option Bytes)))
/-- Physical P0 storage is newest-first for constant-time enqueue. An adapter
    must relate its oldest-first mpsc queue to fifoView, never to this raw list. -/
abbrev Queue := Ty.list Event
def fifoView (queue : Checked Queue) : List (Checked Event) := (sequenceValues queue).reverse
/-- Enabled, connected and optional preparation-fault are external adapter
    observations, not caller-supplied validation answers. Queue size is local.
    This fault is not the source worker's write failure after try_send. -/
abbrev Submission := Ty.product Queue (.product .boolean (.product .boolean (.product .boolean Event)))
abbrev Submitted := Ty.product Queue .nat

def takeCode (a : Ty) : Nat → PureFunction (.list a) (.list a)
  | 0 => (PureTerm.literal (sequence [])).toFunction
  | n + 1 => (PureTerm.cases (PureTerm.unroll (PureTerm.ref .zero))
      (PureTerm.literal (sequence []))
      (sequenceCons (PureTerm.first (PureTerm.ref .zero))
        (PureTerm.call (takeCode a n) (PureTerm.second (PureTerm.ref .zero))))).toFunction

theorem takeCode_spec (n : Nat) (xs : List (Checked a)) :
    (takeCode a n).meaning (sequence xs) = sequence (xs.take n) := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      change Checked.roll (d := .sum (.constant .unit) (.product (.constant a) .recursive))
        (Checked.right (.pair x ((takeCode a n).meaning (sequence xs)))) = _
      rw [ih]
      rfl

def takeBytes (n : Nat) (x : Calculation context Bytes) : Calculation context Bytes :=
  ⟨(invoke (takeCode .nat n) x).term,
    fun env => sequence ((sequenceValues (x.model env)).take n), by
      intro env; rw [(invoke (takeCode .nat n) x).agrees]
      change (takeCode .nat n).meaning (x.model env) = _
      simpa only [sequence_sequenceValues] using takeCode_spec n (sequenceValues (x.model env))⟩

def dropBytes (n : Nat) (x : Calculation context Bytes) : Calculation context Bytes :=
  ⟨(invoke (Library.drop .nat) (tuple (natural n) x)).term,
    fun env => sequence ((sequenceValues (x.model env)).drop n), by
      intro env; rw [(invoke (Library.drop .nat) (tuple (natural n) x)).agrees]
      change (Library.drop .nat).meaning (.pair (.nat n) (x.model env)) = _
      simpa only [sequence_sequenceValues] using Library.drop_spec n (sequenceValues (x.model env))⟩

def slice (offset count : Nat) (x : Calculation context Bytes) := takeBytes count (dropBytes offset x)

def appendBytes (x y : Calculation context Bytes) : Calculation context Bytes :=
  ⟨(invoke (Library.append .nat) (tuple x y)).term,
    fun env => sequence (sequenceValues (x.model env) ++ sequenceValues (y.model env)), by
      intro env; rw [(invoke (Library.append .nat) (tuple x y)).agrees]
      change (Library.append .nat).meaning (.pair (x.model env) (y.model env)) = _
      simpa only [sequence_sequenceValues] using
        Library.append_spec (sequenceValues (x.model env)) (sequenceValues (y.model env))⟩

def lowerHex : Calculation [.nat] .nat :=
  let b := inputVar (a := .nat) .zero
  choose (conjunction (atMost (natural 65) b) (atMost b (natural 70)))
    (plus b (natural 32)) b

def canonical (x : Calculation context Bytes) : Calculation context Bytes :=
  ⟨(invoke (Library.map lowerHex.function) x).term,
    fun env => sequence ((sequenceValues (x.model env)).map
      (fun b => lowerHex.model (Environment.empty.cons b))), by
      intro env; rw [(invoke (Library.map lowerHex.function) x).agrees]
      change (Library.map lowerHex.function).meaning (x.model env) = _
      have meanings : lowerHex.function.meaning =
          fun b => lowerHex.model (Environment.empty.cons b) := by
        funext b
        exact lowerHex.function_spec b
      simpa only [sequence_sequenceValues, meanings] using
        Library.map_spec lowerHex.function (sequenceValues (x.model env))⟩

def hexDigit : Validator .nat :=
  let b := inputVar (a := .nat) .zero
  let range := fun lo hi => conjunction (atMost (natural lo) b) (atMost b (natural hi))
  disjunction (range 48 57) (disjunction (range 65 70) (range 97 102))

def hexField (width : Nat) (nonzero : Bool) (x : Calculation context Bytes) : Calculation context .boolean :=
  conjunction (same BinaryNatural.equality (size x) (binary width))
    (conjunction (all hexDigit x)
      (if nonzero then negation (all (equalNat (inputVar .zero) (natural 48)) x) else flag true))

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Generic field law avoids normalizing a concrete 128-bit identifier. -/
theorem hexField_checks (width : Nat) (nonzero : Bool) (x : Calculation context Bytes)
    (env : Environment context)
    (accepted : DomainAuthority.truth ((hexField width nonzero x).model env) = true) :
    (sequenceValues (x.model env)).length = width ∧
      (sequenceValues (x.model env)).all
        (fun b => DomainAuthority.truth (hexDigit.model (Environment.empty.cons b))) = true ∧
      (nonzero = true → (sequenceValues (x.model env)).all (fun b => b.asNat == 48) = false) := by
  have guards :
      (decide (BinaryNatural.encode (sequenceValues (x.model env)).length = BinaryNatural.encode width) &&
        ((sequenceValues (x.model env)).all
          (fun b => DomainAuthority.truth (hexDigit.model (Environment.empty.cons b))) &&
          (if nonzero then !((sequenceValues (x.model env)).all (fun b => b.asNat == 48)) else true))) = true := by
    cases nonzero <;>
      simpa only [hexField, conjunction, same, size, binary, all, negation,
        equalNat, inputVar, natural, constant, flag, Environment.cons,
        DomainAuthority.truth_boolean, Checked.asNat_nat, Bool.false_eq_true,
        ↓reduceIte] using accepted
  have checks :
      decide (BinaryNatural.encode (sequenceValues (x.model env)).length = BinaryNatural.encode width) = true ∧
        (sequenceValues (x.model env)).all
          (fun b => DomainAuthority.truth (hexDigit.model (Environment.empty.cons b))) = true ∧
        (if nonzero then !((sequenceValues (x.model env)).all (fun b => b.asNat == 48)) else true) = true := by
    simpa only [Bool.and_eq_true] using guards
  obtain ⟨widthOK, digitsOK, zeroOK⟩ := checks
  refine ⟨BinaryNatural.encode_injective (of_decide_eq_true widthOK), digitsOK, ?_⟩
  intro required
  subst nonzero
  simpa using zeroOK

def traceValid : Validator Trace :=
  let x := inputVar (a := Trace) .zero
  conjunction (hexField 32 true x.fst)
    (conjunction (hexField 16 true x.snd.fst) (hexField 2 false x.snd.snd))

def someValue (x : Calculation context a) : Calculation context (.option a) :=
  ⟨PureTerm.right x.term, fun env => .right (x.model env), by
    intro env; simp only [PureTerm.right_value, x.agrees]; rfl⟩

def traceFields : Calculation [Bytes] Trace :=
  let x := inputVar (a := Bytes) .zero
  tuple (canonical (slice 3 32 x))
    (tuple (canonical (slice 36 16 x)) (canonical (slice 53 2 x)))

def traceSyntax : Validator Bytes :=
  let x := inputVar (a := Bytes) .zero
  let eq := fun offset (text : String) => same (sequenceEquality natEquality)
    (slice offset text.length x) (constant (bytes text))
  conjunction (same BinaryNatural.equality (size x) (binary 55))
    (conjunction (eq 0 "00-") (conjunction (eq 35 "-") (conjunction (eq 52 "-")
      (invoke traceValid.function traceFields))))

def parse : Calculation [Bytes] (.option Trace) :=
  choose traceSyntax (someValue traceFields) (constant (.left .unit))

def encode : Calculation [Trace] (.option Bytes) :=
  let x := inputVar (a := Trace) .zero
  let dash := constant (bytes "-")
  let output := appendBytes (constant (bytes "00-"))
    (appendBytes (canonical x.fst) (appendBytes dash
      (appendBytes (canonical x.snd.fst) (appendBytes dash (canonical x.snd.snd)))))
  choose traceValid (someValue output) (constant (.left .unit))

/-- Exactly one raw header slot is accepted. Invalid UTF-8/transport values are
    represented by None, not discarded; duplicates are rejected even if equal. -/
def inboundCode (parser : PureFunction Bytes (.option Trace)) : PureFunction Headers (.option Trace) :=
  (PureTerm.cases (PureTerm.unroll (PureTerm.ref .zero))
    (PureTerm.literal (.left .unit))
    (PureTerm.cases (PureTerm.unroll (PureTerm.second (PureTerm.ref .zero)))
      (PureTerm.cases (PureTerm.first (PureTerm.ref (.successor .zero)))
        (PureTerm.literal (.left .unit)) (PureTerm.call parser (PureTerm.ref .zero)))
      (PureTerm.literal (.left .unit)))).toFunction

def inbound := inboundCode parse.function

def inboundModelWith (parseValue : Checked Bytes → Checked (.option Trace)) :
    List (Checked (.option Bytes)) → Checked (.option Trace)
  | [x] => match x.branch with
    | .inl _ => .left .unit
    | .inr b => parseValue b
  | _ => .left .unit

def inboundCodeModel (parser : PureFunction Bytes (.option Trace)) :=
  inboundModelWith parser.meaning

def inboundModel := inboundModelWith (fun b => parse.model (Environment.empty.cons b))

theorem inboundModelWith_congr (first second : Checked Bytes → Checked (.option Trace))
    (same : ∀ b, first b = second b) (xs : List (Checked (.option Bytes))) :
    inboundModelWith first xs = inboundModelWith second xs := by
  rw [funext same]

theorem inboundCode_spec (parser : PureFunction Bytes (.option Trace))
    (xs : List (Checked (.option Bytes))) :
    (inboundCode parser).meaning (sequence xs) = inboundCodeModel parser xs := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    cases xs with
    | cons y ys => rfl
    | nil =>
      rcases Domain.FiniteHistoryCore.sum_cases x with ⟨u, rfl⟩ | ⟨b, rfl⟩
      · rw [Domain.FiniteHistoryCore.unit_eta u]
        rfl
      · rfl

theorem inbound_spec (xs : List (Checked (.option Bytes))) :
    inbound.meaning (sequence xs) = inboundModel xs :=
  (inboundCode_spec parse.function xs).trans
    (inboundModelWith_congr _ _ parse.function_spec xs)

/-- The RNG supplies a candidate span, not a truth bit. Zero or malformed spans
    fail locally. Randomness/unpredictability/freshness are external premises. -/
def child : Calculation [.product Trace Bytes] (.option Trace) :=
  let x := inputVar (a := .product Trace Bytes) .zero
  choose (conjunction (invoke traceValid.function x.fst) (hexField 16 true x.snd))
    (someValue (tuple x.fst.fst (tuple (canonical x.snd) x.fst.snd.snd)))
    (constant (.left .unit))

/-- Names are immutable declaration parameters; no event constructor accepts a
    row, tenant, credential, body, Secret, or arbitrary failure description. -/
structure Declaration where
  table : String
  operation : String

def traceForEvent : PureFunction (.option Trace) (.option Bytes) :=
  let projection : Calculation [Trace] (.option Bytes) :=
    choose traceValid (someValue (canonical (inputVar (a := Trace) .zero).fst))
      (constant (.left .unit))
  (PureTerm.cases (PureTerm.ref .zero) (PureTerm.literal (.left .unit))
    (PureTerm.call projection.function (PureTerm.ref .zero))).toFunction

def publicEvent (d : Declaration) : Calculation [.option Trace] Event :=
  tuple (constant (bytes d.table)) (tuple (constant (bytes d.operation))
    (tuple (constant Checked.unit) (invoke traceForEvent (inputVar .zero))))

set_option backward.isDefEq.respectTransparency.types false in
/-- 0 disabled, 1 enqueued, 2 full, 3 disconnected, 4 adapter preparation fault.
    Fault is an external fallible adapter observation, not a validation answer.
    Worker write faults occur after submission and are not durable receipts. -/
def submit : Calculation [Submission] Submitted :=
  let x := inputVar (a := Submission) .zero
  let old := x.fst
  let enabled := x.snd.fst
  let connected := x.snd.snd.fst
  let faulty := x.snd.snd.snd.fst
  let event := x.snd.snd.snd.snd
  let pushed : Calculation [Submission] Queue :=
    ⟨sequenceCons event.term old.term, fun env => sequence
      (event.model env :: sequenceValues (old.model env)), by
      intro env; simp only [sequenceCons_value, event.agrees, old.agrees]
      change Checked.roll (d := .sum (.constant .unit) (.product (.constant Event) .recursive))
          (Checked.right (.pair (event.model env) (old.model env))) =
        Checked.roll (d := .sum (.constant .unit) (.product (.constant Event) .recursive))
          (Checked.right (.pair (event.model env) (sequence (sequenceValues (old.model env)))))
      rw [sequence_sequenceValues]⟩
  choose enabled
    (choose connected
      (choose (le (size old) (binary 127))
        (choose faulty (tuple old (natural 4)) (tuple pushed (natural 1)))
        (tuple old (natural 2)))
      (tuple old (natural 3)))
    (tuple old (natural 0))

abbrev Preparation := Ty.product Queue
  (.product .boolean (.product .boolean (.product .boolean (.option Trace))))

/-- A public caller supplies only tracing and adapter observations; event names
    and class are generated from the fixed declaration, never request values. -/
def prepareSubmission (d : Declaration) : Calculation [Preparation] Submission :=
  let x := inputVar (a := Preparation) .zero
  tuple x.fst (tuple x.snd.fst (tuple x.snd.snd.fst
    (tuple x.snd.snd.snd.fst (invoke (publicEvent d).function x.snd.snd.snd.snd))))

def prepareAndSubmit (d : Declaration) : Calculation [Preparation] Submitted :=
  invoke submit.function (prepareSubmission d)

end Ral.ObservabilityData
