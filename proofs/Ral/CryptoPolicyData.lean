import Ral.ClientPolicyData

namespace Ral.CryptoPolicyData

open Library

/-- Only a policy class; this is not a runtime representation of secret bytes. -/
inductive Class where
  | publicBytes | secretBytes | boolean
  deriving DecidableEq, Repr

def Class.code : Class → Nat
  | .publicBytes => 0
  | .secretBytes => 1
  | .boolean => 2

/-- Validity, class, upper byte bound, literal named-key provenance. Invalid
    descriptors carry no authorization even when their other fields look valid. -/
abbrev Descriptor := Ty.product .boolean (.product .nat (.product .nat .boolean))
abbrev Inputs := Ty.product .nat (.product .nat .nat)
abbrev RuleInput := Ty.product .nat (.product Descriptor (.product Descriptor Descriptor))
/-- Three declared public-input bounds; declared output class and bound. -/
abbrev CheckInput := Ty.product Inputs (.product .nat .nat)

def descriptor (valid : Bool) (classification : Class) (bound : Nat) (named : Bool := false) :
    Checked Descriptor :=
  .pair (boolean valid) (.pair (.nat classification.code) (.pair (.nat bound) (boolean named)))
def invalid : Checked Descriptor := descriptor false .publicBytes 0

def isValid (d : Checked Descriptor) : Bool := DomainAuthority.truth d.parts.1
def classCode (d : Checked Descriptor) : Nat := d.parts.2.parts.1.asNat
def maxBytes (d : Checked Descriptor) : Nat := d.parts.2.parts.2.parts.1.asNat
def isNamed (d : Checked Descriptor) : Bool := DomainAuthority.truth d.parts.2.parts.2.parts.2

def hasClass (d : Checked Descriptor) (c : Class) : Bool :=
  isValid d && (classCode d == c.code)
def byteOperand (d : Checked Descriptor) : Bool :=
  isValid d && ((classCode d == 0) || (classCode d == 1))
def namedKey (d : Checked Descriptor) : Bool := hasClass d .secretBytes && isNamed d
def bounded (n : Nat) : Bool := decide (1 ≤ n) && decide (n ≤ 4096)

inductive Rule where
  | publicInput | namedSecret | random | sha256 | mac | sign
  | verifyMac | verifySignature | seal | openCipher | passwordHash | passwordVerify | secretEqual
  deriving DecidableEq, Repr

/-- The independent rule table follows src/crypto.rs. Zero after open's saturating
    subtraction is intentional; only declared Bytes/Secret and random literals
    require a strictly positive bound. Seal is exactly plaintext bound + 28. -/
def ruleModel (rule : Rule) (input : Checked RuleInput) : Checked Descriptor :=
  let depth := input.parts.1.asNat
  let a := input.parts.2.parts.1
  let b := input.parts.2.parts.2.parts.1
  let c := input.parts.2.parts.2.parts.2
  let within := decide (depth ≤ 32)
  match rule with
  | .publicInput => descriptor (within && bounded (maxBytes a)) .publicBytes (maxBytes a)
  | .namedSecret => descriptor (within && bounded (maxBytes a)) .secretBytes (maxBytes a) true
  | .random => descriptor (within && bounded (maxBytes a)) .secretBytes (maxBytes a)
  | .sha256 => descriptor (within && byteOperand a) .publicBytes 32
  | .mac => descriptor (within && (namedKey a && hasClass b .publicBytes)) .publicBytes 32
  | .sign => descriptor (within && (namedKey a && hasClass b .publicBytes)) .publicBytes 64
  | .verifyMac => descriptor (within && (namedKey a &&
      (hasClass b .publicBytes && hasClass c .publicBytes))) .boolean 0
  | .verifySignature => descriptor (within && (hasClass a .publicBytes &&
      (hasClass b .publicBytes && hasClass c .publicBytes))) .boolean 0
  | .seal => descriptor (within && (namedKey a && (byteOperand b &&
      (hasClass c .publicBytes && decide (maxBytes b + 28 ≤ 4096)))))
      .publicBytes (maxBytes b + 28)
  | .openCipher => descriptor (within && (namedKey a &&
      (hasClass b .publicBytes && hasClass c .publicBytes))) .secretBytes (maxBytes b - 28)
  | .passwordHash => descriptor (within && hasClass a .secretBytes) .publicBytes 48
  | .passwordVerify => descriptor (within &&
      (hasClass a .secretBytes && hasClass b .publicBytes)) .boolean 0
  | .secretEqual => descriptor (within &&
      (hasClass a .secretBytes && hasClass b .secretBytes)) .boolean 0

inductive Unary where
  | sha256 | passwordHash
  deriving DecidableEq, Repr
inductive Binary where
  | mac | sign | passwordVerify | secretEqual
  deriving DecidableEq, Repr
inductive Ternary where
  | verifyMac | verifySignature | seal | openCipher
  deriving DecidableEq, Repr

def Unary.rule : Unary → Rule
  | .sha256 => .sha256
  | .passwordHash => .passwordHash
def Binary.rule : Binary → Rule
  | .mac => .mac
  | .sign => .sign
  | .passwordVerify => .passwordVerify
  | .secretEqual => .secretEqual
def Ternary.rule : Ternary → Rule
  | .verifyMac => .verifyMac
  | .verifySignature => .verifySignature
  | .seal => .seal
  | .openCipher => .openCipher

/-- Resolved, arity-correct source syntax. Named identities denote literal
    operator references, never arbitrary computed bytes. The source adapter must
    reject malformed arity, unknown/reserved names and nonliteral secret names.
    Class/provenance/size/depth are checked here, not supplied by that adapter. -/
inductive Expr where
  | parameter (slot : Fin 3)
  | secret (literalName : Nat) (declaredBound : Nat)
  | random (literalLength : Nat)
  | unary (op : Unary) (operand : Expr)
  | binary (op : Binary) (first second : Expr)
  | ternary (op : Ternary) (first second third : Expr)
  deriving Repr

def inputBound (inputs : Checked Inputs) (slot : Fin 3) : Nat :=
  if slot.val = 0 then inputs.parts.1.asNat
  else if slot.val = 1 then inputs.parts.2.parts.1.asNat else inputs.parts.2.parts.2.asNat

def arguments (depth : Nat) (a b c : Checked Descriptor) : Checked RuleInput :=
  .pair (.nat depth) (.pair a (.pair b c))

def infer (parameterCount : Nat) (expr : Expr) (depth : Nat)
    (inputs : Checked Inputs) : Checked Descriptor :=
  match expr with
  | .parameter slot =>
      if slot.val < parameterCount then
        ruleModel .publicInput (arguments depth
          (descriptor true .publicBytes (inputBound inputs slot)) invalid invalid)
      else invalid
  | .secret _ bound => ruleModel .namedSecret
      (arguments depth (descriptor true .secretBytes bound true) invalid invalid)
  | .random bound => ruleModel .random
      (arguments depth (descriptor true .secretBytes bound) invalid invalid)
  | .unary op a => ruleModel op.rule
      (arguments depth (infer parameterCount a (depth + 1) inputs) invalid invalid)
  | .binary op a b => ruleModel op.rule
      (arguments depth (infer parameterCount a (depth + 1) inputs)
        (infer parameterCount b (depth + 1) inputs) invalid)
  | .ternary op a b c => ruleModel op.rule
      (arguments depth (infer parameterCount a (depth + 1) inputs)
        (infer parameterCount b (depth + 1) inputs) (infer parameterCount c (depth + 1) inputs))

/-- Nat role identities enforce nonnegativity. Normalization is injective; it
    must not map negative native integers into Nat by truncating subtraction. -/
structure Declaration where
  roles : List Nat
  parameterCount : Nat
  body : Expr

def declarationValid (decl : Declaration) : Bool :=
  decide (1 ≤ decl.roles.length) && (decide (decl.roles.length ≤ 16) &&
    (decide decl.roles.Nodup && decide (decl.parameterCount ≤ 3)))

def inputDeclarationsValid (count : Nat) (inputs : Checked Inputs) : Bool :=
  (if 0 < count then bounded inputs.parts.1.asNat else true) &&
    ((if 1 < count then bounded inputs.parts.2.parts.1.asNat else true) &&
      (if 2 < count then bounded inputs.parts.2.parts.2.asNat else true))

def outputAllowed (result : Checked Descriptor) (outputClass outputBound : Nat) : Bool :=
  isValid result &&
    (if outputClass == 2 then classCode result == 2
     else (outputClass == 0) && (bounded outputBound &&
       ((classCode result == 0) && decide (maxBytes result ≤ outputBound))))

def checkModel (decl : Declaration) (input : Checked CheckInput) : Bool :=
  declarationValid decl && (inputDeclarationsValid decl.parameterCount input.parts.1 &&
    outputAllowed (infer decl.parameterCount decl.body 0 input.parts.1)
      input.parts.2.parts.1.asNat input.parts.2.parts.2.asNat)

/-- These premises are intentionally separate from the unconditional pure rule
    certificates. No cryptographic primitive, constant-time property, global
    noninterference, nonce uniqueness or secret-erasure theorem is asserted. -/
structure AdapterPremises (FaithfulResolvedSyntax InjectiveNamesAndRoles
    AuthenticatedCurrentAuthority RecheckedBeforeEveryKeyUse NativeCryptoCorrect
    OperatorKeyCustodyAndEntropy OSRandomness BoundedPerKeyGCMUse
    ApprovedDeclassificationGoals NativeOutputBounds : Prop) : Prop where
  resolvedSyntax : FaithfulResolvedSyntax
  identities : InjectiveNamesAndRoles
  authority : AuthenticatedCurrentAuthority
  revalidation : RecheckedBeforeEveryKeyUse
  primitives : NativeCryptoCorrect
  keys : OperatorKeyCustodyAndEntropy
  randomness : OSRandomness
  nonceRisk : BoundedPerKeyGCMUse
  applicationSecrecy : ApprovedDeclassificationGoals
  output : NativeOutputBounds

end Ral.CryptoPolicyData
