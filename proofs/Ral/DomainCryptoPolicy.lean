import Ral.CryptoPolicyData

namespace Ral.DomainCryptoPolicy

open Library PolicyConstruction PolicyConstruction.Calculation CryptoPolicyData

set_option backward.isDefEq.respectTransparency.types false

private theorem nat_eta (value : Checked .nat) : Checked.nat value.asNat = value := by
  obtain ⟨raw, typed⟩ := value
  cases typed
  rfl

private theorem truth_left : DomainAuthority.truth (.left .unit) = true := rfl
private theorem truth_right : DomainAuthority.truth (.right .unit) = false := rfl

attribute [local simp] Checked.parts_pair Checked.asNat_nat
  DomainAuthority.truth_boolean Environment.cons nat_eta truth_left truth_right

/-- Construction helpers compute metadata only. They neither read nor synthesize
    secret bytes, and never implement a cryptographic primitive. -/
def metadata (valid : Calculation context .boolean) (classification : Class)
    (bound : Calculation context .nat) (named : Bool := false) : Calculation context Descriptor :=
  tuple valid (tuple (natural classification.code) (tuple bound (flag named)))

def validClass (d : Calculation context Descriptor) (classification : Class) :
    Calculation context .boolean :=
  conjunction d.fst (equalNat d.snd.fst (natural classification.code))
def bytesClass (d : Calculation context Descriptor) : Calculation context .boolean :=
  conjunction d.fst (disjunction (equalNat d.snd.fst (natural 0))
    (equalNat d.snd.fst (natural 1)))
def literalKey (d : Calculation context Descriptor) : Calculation context .boolean :=
  conjunction (validClass d .secretBytes) d.snd.snd.snd
def byteBound (n : Calculation context .nat) : Calculation context .boolean :=
  conjunction (atMost (natural 1) n) (atMost n (natural 4096))

/-- An executable checker for one rule on arbitrary checked descriptors. Tree
    checking below supplies descriptors solely from checked child expressions. -/
def ruleCalculation (op : Rule) : Calculation [RuleInput] Descriptor :=
  let input := inputVar (a := RuleInput) .zero
  let within := atMost input.fst (natural 32)
  let a := input.snd.fst
  let b := input.snd.snd.fst
  let c := input.snd.snd.snd
  let emit := fun good classification bound named =>
    metadata (conjunction within good) classification bound named
  match op with
  | .publicInput => emit (byteBound a.snd.snd.fst) .publicBytes a.snd.snd.fst false
  | .namedSecret => emit (byteBound a.snd.snd.fst) .secretBytes a.snd.snd.fst true
  | .random => emit (byteBound a.snd.snd.fst) .secretBytes a.snd.snd.fst false
  | .sha256 => emit (bytesClass a) .publicBytes (natural 32) false
  | .mac => emit (conjunction (literalKey a) (validClass b .publicBytes))
      .publicBytes (natural 32) false
  | .sign => emit (conjunction (literalKey a) (validClass b .publicBytes))
      .publicBytes (natural 64) false
  | .verifyMac => emit (conjunction (literalKey a)
      (conjunction (validClass b .publicBytes) (validClass c .publicBytes)))
      .boolean (natural 0) false
  | .verifySignature => emit (conjunction (validClass a .publicBytes)
      (conjunction (validClass b .publicBytes) (validClass c .publicBytes)))
      .boolean (natural 0) false
  | .seal => emit (conjunction (literalKey a) (conjunction (bytesClass b)
      (conjunction (validClass c .publicBytes) (atMost (plus b.snd.snd.fst (natural 28))
        (natural 4096))))) .publicBytes (plus b.snd.snd.fst (natural 28)) false
  | .openCipher => emit (conjunction (literalKey a)
      (conjunction (validClass b .publicBytes) (validClass c .publicBytes)))
      .secretBytes (minus b.snd.snd.fst (natural 28)) false
  | .passwordHash => emit (validClass a .secretBytes) .publicBytes (natural 48) false
  | .passwordVerify => emit (conjunction (validClass a .secretBytes) (validClass b .publicBytes))
      .boolean (natural 0) false
  | .secretEqual => emit (conjunction (validClass a .secretBytes) (validClass b .secretBytes))
      .boolean (natural 0) false

def rule (op : Rule) : PureFunction RuleInput Descriptor := (ruleCalculation op).function

theorem rule_spec (op : Rule) (input : Checked RuleInput) :
    (rule op).meaning input = ruleModel op input := by
  unfold rule
  rw [Calculation.function_spec]
  cases op <;>
    simp [ruleCalculation, ruleModel, metadata, validClass, bytesClass, literalKey,
      byteBound, descriptor, bounded, hasClass, byteOperand, namedKey,
      isValid, classCode, maxBytes, isNamed, tuple, natural, constant, flag,
      conjunction, disjunction, equalNat, atMost, plus, minus,
      inputVar, fst, snd, Class.code, DomainAuthority.truth_boolean, nat_eta] <;> rfl

def invokeRule (op : Rule) (input : Calculation context RuleInput) :
    Calculation context Descriptor :=
  ⟨PureTerm.call (rule op) input.term, fun env => ruleModel op (input.model env), by
    intro env; simp only [PureTerm.call_value, input.agrees, rule_spec]⟩

def ruleArguments (depth : Nat) (a b c : Calculation context Descriptor) :
    Calculation context RuleInput := tuple (natural depth) (tuple a (tuple b c))

def selectedBound (inputs : Calculation context Inputs) (slot : Fin 3) :
    Calculation context .nat :=
  if slot.val = 0 then inputs.fst else if slot.val = 1 then inputs.snd.fst else inputs.snd.snd

theorem selectedBound_model (inputs : Calculation context Inputs) (slot : Fin 3)
    (env : Environment context) :
    (selectedBound inputs slot).model env = .nat (inputBound (inputs.model env) slot) := by
  by_cases zero : slot.val = 0
  · simp only [selectedBound, inputBound, zero, ↓reduceIte, fst, nat_eta]
  · by_cases one : slot.val = 1
    · have nonzero : ¬ (1 : Nat) = 0 := by decide
      simp only [selectedBound, inputBound, one, nonzero, ↓reduceIte, fst, snd, nat_eta]
    · simp only [selectedBound, inputBound, zero, one, ↓reduceIte, fst, snd, nat_eta]

/-- Structural specialization of resolved syntax. Recursion stays in PureTerm;
    child terms are evaluated once as the argument to a fixed rule checker.
    No recursive PureFunction.call specialization re-evaluates child meanings. -/
def inferCalculation (parameterCount : Nat) (expr : Expr) (depth : Nat)
    (inputs : Calculation context Inputs) : Calculation context Descriptor :=
  match expr with
  | .parameter slot =>
      if slot.val < parameterCount then
        invokeRule .publicInput (ruleArguments depth
          (metadata (flag true) .publicBytes (selectedBound inputs slot))
          (constant invalid) (constant invalid))
      else constant invalid
  | .secret _ bound => invokeRule .namedSecret (ruleArguments depth
      (constant (descriptor true .secretBytes bound true)) (constant invalid) (constant invalid))
  | .random bound => invokeRule .random (ruleArguments depth
      (constant (descriptor true .secretBytes bound)) (constant invalid) (constant invalid))
  | .unary op a => invokeRule op.rule (ruleArguments depth
      (inferCalculation parameterCount a (depth + 1) inputs) (constant invalid) (constant invalid))
  | .binary op a b => invokeRule op.rule (ruleArguments depth
      (inferCalculation parameterCount a (depth + 1) inputs)
      (inferCalculation parameterCount b (depth + 1) inputs) (constant invalid))
  | .ternary op a b c => invokeRule op.rule (ruleArguments depth
      (inferCalculation parameterCount a (depth + 1) inputs)
      (inferCalculation parameterCount b (depth + 1) inputs)
      (inferCalculation parameterCount c (depth + 1) inputs))

theorem inferCalculation_model (count : Nat) (expr : Expr) (depth : Nat)
    (inputs : Calculation context Inputs) (env : Environment context) :
    (inferCalculation count expr depth inputs).model env = infer count expr depth (inputs.model env) := by
  induction expr generalizing depth with
  | parameter slot =>
      simp only [inferCalculation, infer]
      split
      · simp only [invokeRule, ruleArguments, arguments, metadata, tuple, natural, constant,
          flag, selectedBound_model, descriptor]
      · rfl
  | secret name bound => rfl
  | random bound => rfl
  | unary op a ih =>
      simp only [inferCalculation, infer, invokeRule, ruleArguments, arguments,
        tuple, natural, constant, ih]
  | binary op a b ia ib =>
      simp only [inferCalculation, infer, invokeRule, ruleArguments, arguments,
        tuple, natural, constant, ia, ib]
  | ternary op a b c ia ib ic =>
      simp only [inferCalculation, infer, invokeRule, ruleArguments, arguments,
        tuple, natural, constant, ia, ib, ic]

def inferFunction (count : Nat) (expr : Expr) (depth : Nat := 0) : PureFunction Inputs Descriptor :=
  (inferCalculation count expr depth (inputVar .zero)).function

theorem infer_spec (count : Nat) (expr : Expr) (depth : Nat) (inputs : Checked Inputs) :
    (inferFunction count expr depth).meaning inputs = infer count expr depth inputs := by
  unfold inferFunction
  rw [Calculation.function_spec, inferCalculation_model]
  rfl

def outputCalculation (result : Calculation context Descriptor)
    (outputClass outputBound : Calculation context .nat) : Calculation context .boolean :=
  conjunction result.fst
    (choose (equalNat outputClass (natural 2)) (equalNat result.snd.fst (natural 2))
      (conjunction (equalNat outputClass (natural 0))
        (conjunction (byteBound outputBound)
          (conjunction (equalNat result.snd.fst (natural 0))
            (atMost result.snd.snd.fst outputBound)))))

theorem outputCalculation_model (result : Calculation context Descriptor)
    (outputClass outputBound : Calculation context .nat) (env : Environment context) :
    (outputCalculation result outputClass outputBound).model env =
      boolean (outputAllowed (result.model env) (outputClass.model env).asNat
        (outputBound.model env).asNat) := by
  simp only [outputCalculation, outputAllowed, conjunction, choose, equalNat,
    natural, constant, byteBound, atMost, fst, snd, DomainAuthority.truth_boolean,
    isValid, classCode, maxBytes, bounded, Checked.asNat_nat]
  cases (outputClass.model env).asNat == 2 <;>
    simp only [Bool.false_eq_true, ↓reduceIte, DomainAuthority.truth_boolean] <;> rfl

def inputBoundsCalculation (count : Nat) (inputs : Calculation context Inputs) :
    Calculation context .boolean :=
  conjunction (if 0 < count then byteBound inputs.fst else flag true)
    (conjunction (if 1 < count then byteBound inputs.snd.fst else flag true)
      (if 2 < count then byteBound inputs.snd.snd else flag true))

theorem inputBoundsCalculation_model (count : Nat) (inputs : Calculation context Inputs)
    (env : Environment context) :
    (inputBoundsCalculation count inputs).model env =
      boolean (inputDeclarationsValid count (inputs.model env)) := by
  by_cases h0 : 0 < count <;> by_cases h1 : 1 < count <;> by_cases h2 : 2 < count <;>
    simp only [inputBoundsCalculation, inputDeclarationsValid, h0, h1, h2, ↓reduceIte,
      byteBound, bounded, conjunction, atMost, natural, constant, flag, fst, snd,
      Checked.asNat_nat, DomainAuthority.truth_boolean] <;> rfl

def checkCalculation (decl : Declaration) : Calculation [CheckInput] .boolean :=
  let input := inputVar (a := CheckInput) .zero
  conjunction (flag (declarationValid decl))
    (conjunction (inputBoundsCalculation decl.parameterCount input.fst)
      (letValue (inferCalculation decl.parameterCount decl.body 0 input.fst)
        (outputCalculation (inputVar .zero)
          (inputVar (a := CheckInput) (.successor .zero)).snd.fst
          (inputVar (a := CheckInput) (.successor .zero)).snd.snd)))

def check (decl : Declaration) : PureFunction CheckInput .boolean := (checkCalculation decl).function

theorem check_spec (decl : Declaration) (input : Checked CheckInput) :
    (check decl).meaning input = boolean (checkModel decl input) := by
  unfold check
  rw [Calculation.function_spec]
  simp only [checkCalculation, conjunction, flag, constant, letValue,
    outputCalculation_model, inputBoundsCalculation_model, inferCalculation_model,
    inputVar, fst, snd, Environment.cons, DomainAuthority.truth_boolean, checkModel]

/-- Raw Secret and generated/decrypted keys are rejected by the computed policy,
    not by an assumption that native cryptography always succeeds. -/
theorem raw_secret_output_denied (bound outputClass outputBound : Nat) (named : Bool) :
    outputAllowed (descriptor true .secretBytes bound named) outputClass outputBound = false := by
  simp [outputAllowed, descriptor, isValid, classCode, Class.code,
    DomainAuthority.truth_boolean] <;> rfl

theorem generated_key_denied (depth keyBound messageBound : Nat) :
    isValid (ruleModel .mac (arguments depth
      (descriptor true .secretBytes keyBound false)
      (descriptor true .publicBytes messageBound) invalid)) = false := by
  simp [ruleModel, arguments, namedKey, hasClass, isNamed, isValid,
    descriptor, classCode, Class.code, DomainAuthority.truth_boolean] <;> rfl

theorem decrypted_key_denied (keyDepth useDepth : Nat) (key cipher aad message : Checked Descriptor) :
    isValid (ruleModel .mac (arguments useDepth
      (ruleModel .openCipher (arguments keyDepth key cipher aad)) message invalid)) = false := by
  simp [ruleModel, arguments, namedKey, hasClass, isNamed, isValid,
    descriptor, classCode, Class.code, DomainAuthority.truth_boolean] <;> rfl

theorem named_key_required (op : Rule) (depth : Nat) (key b c : Checked Descriptor)
    (keyed : op = .mac ∨ op = .sign ∨ op = .verifyMac ∨ op = .seal ∨ op = .openCipher)
    (notNamed : isNamed key = false) :
    isValid (ruleModel op (arguments depth key b c)) = false := by
  rcases keyed with h | h | h | h | h <;> subst op <;>
    simp [ruleModel, arguments, namedKey, notNamed, isValid, descriptor,
      DomainAuthority.truth_boolean] <;> rfl

theorem seal_exact_overhead (depth : Nat) (key plain aad : Checked Descriptor) :
    maxBytes (ruleModel .seal (arguments depth key plain aad)) = maxBytes plain + 28 := rfl

theorem open_saturating_bound (depth : Nat) (key cipher aad : Checked Descriptor) :
    maxBytes (ruleModel .openCipher (arguments depth key cipher aad)) = maxBytes cipher - 28 := rfl

theorem seal_oversize_denied (depth : Nat) (key plain aad : Checked Descriptor)
    (tooLarge : 4096 < maxBytes plain + 28) :
    isValid (ruleModel .seal (arguments depth key plain aad)) = false := by
  have exceeds : ¬ maxBytes plain + 28 ≤ 4096 := by omega
  simp [ruleModel, arguments, exceeds, isValid, descriptor, DomainAuthority.truth_boolean] <;> rfl

theorem nesting_denied (op : Rule) (depth : Nat) (a b c : Checked Descriptor)
    (tooDeep : 32 < depth) : isValid (ruleModel op (arguments depth a b c)) = false := by
  have exceeds : ¬ depth ≤ 32 := by omega
  cases op <;> simp [ruleModel, arguments, exceeds, isValid, descriptor,
    DomainAuthority.truth_boolean] <;> rfl

/-- These are deliberate declassifications. They refute an unconditional
    no-secret-influence claim rather than establish one. Primitive correctness
    and whether each disclosure is appropriate remain application premises. -/
theorem hash_secret_declassification (bound : Nat) :
    ruleModel .sha256 (arguments 0 (descriptor true .secretBytes bound) invalid invalid) =
      descriptor true .publicBytes 32 := rfl

theorem seal_secret_declassification (bound : Nat) (fits : bound + 28 ≤ 4096) :
    ruleModel .seal (arguments 0 (descriptor true .secretBytes 32 true)
      (descriptor true .secretBytes bound) (descriptor true .publicBytes 16)) =
      descriptor true .publicBytes (bound + 28) := by
  simp [ruleModel, arguments, namedKey, byteOperand, hasClass, isValid,
    classCode, isNamed, maxBytes, descriptor, Class.code, fits, DomainAuthority.truth_boolean] <;> rfl

theorem password_hash_declassification (bound : Nat) :
    ruleModel .passwordHash (arguments 0 (descriptor true .secretBytes bound) invalid invalid) =
      descriptor true .publicBytes 48 := rfl

theorem equality_declassification (a b : Nat) :
    ruleModel .secretEqual (arguments 0 (descriptor true .secretBytes a)
      (descriptor true .secretBytes b) invalid) = descriptor true .boolean 0 := rfl

theorem secret_result_denied (decl : Declaration) (input : Checked CheckInput)
    (secret : classCode (infer decl.parameterCount decl.body 0 input.parts.1) = 1) :
    (check decl).meaning input = boolean false := by
  rw [check_spec]
  simp [checkModel, outputAllowed, secret] <;> rfl

theorem invalid_declaration_denied (decl : Declaration) (input : Checked CheckInput)
    (invalidDecl : declarationValid decl = false) :
    (check decl).meaning input = boolean false := by
  rw [check_spec]
  simp [checkModel, invalidDecl] <;> rfl

/-- Provenance is derived from syntax, not accepted as a caller assertion by the
    expression checker. Even decrypted material never acquires named provenance. -/
theorem infer_named_provenance (count : Nat) (expr : Expr) (depth : Nat)
    (inputs : Checked Inputs) :
    isNamed (infer count expr depth inputs) =
      (match expr with | .secret _ _ => true | _ => false) := by
  cases expr with
  | parameter slot =>
      by_cases present : slot.val < count <;>
        simp [infer, present, ruleModel, arguments, isNamed, descriptor, invalid,
          DomainAuthority.truth_boolean] <;> rfl
  | secret name bound => rfl
  | random bound => rfl
  | unary op a =>
      cases op <;> rfl
  | binary op a b =>
      cases op <;> rfl
  | ternary op a b c =>
      cases op <;> rfl

theorem infer_generated_key_denied (count depth bound : Nat) (message : Expr)
    (inputs : Checked Inputs) :
    isValid (infer count (.binary .mac (.random bound) message) depth inputs) = false := by
  simp [infer, ruleModel, arguments, Binary.rule, namedKey, hasClass, isNamed,
    isValid, descriptor, classCode, Class.code, DomainAuthority.truth_boolean] <;> rfl

theorem infer_decrypted_key_denied (count depth : Nat) (key cipher aad message : Expr)
    (inputs : Checked Inputs) :
    isValid (infer count (.binary .mac (.ternary .openCipher key cipher aad) message)
      depth inputs) = false := by
  simp [infer, ruleModel, arguments, Binary.rule, Ternary.rule, namedKey,
    hasClass, isNamed, isValid, descriptor, classCode, Class.code,
    DomainAuthority.truth_boolean] <;> rfl

theorem checked_hash_declassification (role name bound : Nat) (inputs : Checked Inputs)
    (positive : 1 ≤ bound) (fits : bound ≤ 4096) :
    (check ⟨[role], 0, .unary .sha256 (.secret name bound)⟩).meaning
      (.pair inputs (.pair (.nat 0) (.nat 32))) = boolean true := by
  rw [check_spec]
  simp [checkModel, declarationValid, inputDeclarationsValid, infer, Unary.rule,
    ruleModel, arguments, outputAllowed, bounded, byteOperand, descriptor,
    isValid, classCode, maxBytes, Class.code, positive, fits,
    DomainAuthority.truth_boolean] <;> rfl

theorem checked_raw_secret_denied (role name bound : Nat) (input : Checked CheckInput) :
    (check ⟨[role], 0, .secret name bound⟩).meaning input = boolean false := by
  apply secret_result_denied
  rfl

/-- Root depth is zero: depths 0..32 are accepted, 33 is rejected. This is an
    expression-depth rule, not a total native CPU/memory bound. The finite parsed
    tree is specialized structurally; Nat-fold arithmetic is magnitude-sensitive.
    Auth, ring/subtle/zeroize, RNG, keys, clock and transaction ordering remain
    external premises. Equality may disclose length; no timing theorem follows. -/
def definition (decl : Declaration) : Module.Definition (PureFunction CheckInput .boolean) :=
  ⟨⟨"domain.crypto.policy", 1⟩, check decl⟩
def specification (decl : Declaration) : Module.Specification (PureFunction CheckInput .boolean) :=
  ⟨(definition decl).identity, fun implementation =>
    ∀ input, implementation.meaning input = boolean (checkModel decl input)⟩
theorem certificate (decl : Declaration) :
    Module.Certificate True (specification decl) (definition decl) := ⟨fun _ => check_spec decl⟩
def client (decl : Declaration) : PureFunction CheckInput .boolean :=
  (Module.importDefinition (definition decl) (specification decl) (certificate decl) True.intro).val

theorem client_spec (decl : Declaration) (input : Checked CheckInput) :
    (client decl).meaning input = boolean (checkModel decl input) :=
  Module.import_sound (definition decl) (specification decl) (certificate decl) True.intro input

theorem client_executes (decl : Declaration) (input : Checked CheckInput) (world : World [] .unit) :
    evaluate ((client decl).steps input + extraSteps) ((client decl).cells input + extraCells)
      (client decl).code (Environment.empty.cons input) world =
      .success (boolean (checkModel decl input)) world extraSteps extraCells := by
  rw [← client_spec decl input]
  exact (client decl).executes input world

end Ral.DomainCryptoPolicy
