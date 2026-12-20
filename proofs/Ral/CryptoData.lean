import Ral.DomainCryptoPolicy
import Ral.DomainSnapshot
import Ral.BinaryNaturalAdd
import Ral.PureWorld

namespace Ral.CryptoData

open Library

/- The executable library below checks actual public sequences and binary
   lengths, not cryptographic algorithms. Secret is a host type parameter; P0
   sees only an adapter-owned handle. Neither datatype separation nor these
   laws establish erasure, zeroization, entropy, nonce uniqueness or timing. -/
abbrev Number := BinaryNatural.type
abbrev Bytes := Ty.list .nat
abbrev SecretHandle := Number
abbrev Public := Ty.sum Bytes .boolean
/-- None is an incomplete backend execution; Left is a classified backend error.
    Right contains public bytes, a public Boolean, or an opaque secret handle. -/
abbrev Value := Ty.sum Bytes (.sum .boolean SecretHandle)
abbrev Reply := Ty.option (.sum .nat Value)
abbrev Result := Ty.sum .nat Public
abbrev PublishInput := Ty.product Number Reply
abbrev BoundInput := Ty.product Number Bytes
/-- Declared input count and actual fields paired with their declared bounds.
    Count/bounds must be bound to the checked declaration by the adapter. -/
abbrev InputsInput := Ty.product Number (.list BoundInput)
/-- Full schema/declaration, history and generation identities, not digest equality. -/
abbrev BindingPair := Ty.product SnapshotData.Binding SnapshotData.Binding
abbrev GateInput := Ty.product DomainAuthority.Facts (.product BindingPair PublishInput)
abbrev RequestInput := Ty.product InputsInput GateInput

inductive Error where
  | keyMissing | invalidKey | invalidCiphertext | authenticationFailed
  | rngUnavailable | operationFailed | outputViolation | forbidden | staleBinding
  | inputTooLarge
  deriving DecidableEq, Repr

def Error.code : Error → Nat
  | .keyMissing => 0 | .invalidKey => 1 | .invalidCiphertext => 2
  | .authenticationFailed => 3 | .rngUnavailable => 4 | .operationFailed => 5
  | .outputViolation => 6 | .forbidden => 7 | .staleBinding => 8
  | .inputTooLarge => 9

def failure (e : Error) : Checked Result := .left (.nat e.code)

def byteSequence (x : Checked Bytes) : Bool :=
  (sequenceValues x).all (fun b => decide (b.asNat ≤ 255))
def within (x : Checked BoundInput) : Bool :=
  byteSequence x.parts.2 && decide ((sequenceValues x.parts.2).length ≤ BinaryNatural.value x.parts.1)

def inputsWithin (x : Checked InputsInput) : Bool :=
  (BinaryNatural.value x.parts.1 == (sequenceValues x.parts.2).length) &&
    (sequenceValues x.parts.2).all within

def encodeBytes (bytes : List Nat) : Checked Bytes := sequence (bytes.map Checked.nat)

theorem encodeBytes_valid (bytes : List Nat) (valid : ∀ b ∈ bytes, b ≤ 255) :
    byteSequence (encodeBytes bytes) = true := by
  simp only [byteSequence, encodeBytes, sequenceValues_sequence, List.all_map,
    Function.comp_def, Checked.asNat_nat, List.all_eq_true]
  exact fun b member => decide_eq_true_eq.mpr (valid b member)

/-- These are backend formats, not additional source typing restrictions:
    malformed verify inputs produce false natively, while open/key failures are
    classified errors. No format rejection is silently turned into authenticity. -/
inductive Format where
  | random | signingSeed | publicKey | signature | digest | mac
  | aesKey | nonce | tag | passwordSalt | passwordDerived | passwordRecord
  | passwordIterations | ciphertext
  deriving DecidableEq, Repr

def formatValid : Format → Nat → Bool
  | .random, n => decide (1 ≤ n) && decide (n ≤ 4096)
  | .signingSeed, n | .publicKey, n | .digest, n | .mac, n
  | .aesKey, n | .passwordDerived, n => n == 32
  | .signature, n => n == 64
  | .nonce, n => n == 12
  | .tag, n | .passwordSalt, n => n == 16
  | .passwordRecord, n => n == 48
  | .passwordIterations, n => n == 600000
  | .ciphertext, n => decide (28 ≤ n)

def publication (x : Checked PublishInput) : Checked Result :=
  match x.parts.2.branch with
  | .inl _ => failure .operationFailed
  | .inr completed => match completed.branch with
    | .inl error => .left error
    | .inr value => match value.branch with
      | .inl bytes =>
        if decide (BinaryNatural.value x.parts.1 ≠ 0) && within (.pair x.parts.1 bytes)
        then .right (.left bytes) else failure .outputViolation
      | .inr rest => match rest.branch with
        | .inl flag =>
          if BinaryNatural.value x.parts.1 == 0 then .right (.right flag)
          else failure .outputViolation
        | .inr _ => failure .outputViolation

def guardedPublication (x : Checked GateInput) : Checked Result :=
  if DomainAuthority.permitted x.parts.1 then
    if DomainSnapshot.sameBinding x.parts.2.parts.1.parts.1 x.parts.2.parts.1.parts.2
    then publication x.parts.2.parts.2 else failure .staleBinding
  else failure .forbidden

def requestPublication (x : Checked RequestInput) : Checked Result :=
  if inputsWithin x.parts.1 then guardedPublication x.parts.2 else failure .inputTooLarge

/-- Typed external interface. No constructor converts Secret directly to public
    output; hash, MAC, sign, seal, password hash and equality explicitly disclose
    derived information. Lookup names must come from checked literal syntax.
    The host must retain secret ownership across the call, not serialize handles. -/
structure Backend (Secret : Type) where
  lookup : Nat → Except Error Secret
  random : Nat → Except Error Secret
  hash : (List Nat ⊕ Secret) → List Nat
  mac : Secret → List Nat → List Nat
  verifyMac : Secret → List Nat → List Nat → Bool
  sign : Secret → List Nat → Except Error (List Nat)
  verifySignature : List Nat → List Nat → List Nat → Bool
  «seal» : Secret → (List Nat ⊕ Secret) → List Nat → Except Error (List Nat)
  openCipher : Secret → List Nat → List Nat → Except Error Secret
  passwordHash : Secret → Except Error (List Nat)
  passwordVerify : Secret → List Nat → Bool
  secretEqual : Secret → Secret → Bool

/-- Explicit, conditional backend assumptions, never axioms and never inferred
    from caller-supplied success flags. Authentic is a relation of the external
    cryptographic model (key, complete ciphertext, complete AAD, plaintext).
    For a concrete backend these fields require a separate justification. -/
structure BackendLaws {Secret : Type} (backend : Backend Secret)
    (Authentic : Secret → List Nat → List Nat → Secret → Prop) where
  open_sound : ∀ key cipher aad plain,
    backend.openCipher key cipher aad = .ok plain → Authentic key cipher aad plain
  short_cipher : ∀ key cipher aad, cipher.length < 28 →
    backend.openCipher key cipher aad = .error .invalidCiphertext
  hash_length : ∀ input, (backend.hash input).length = 32
  hash_bytes : ∀ input byte, byte ∈ backend.hash input → byte ≤ 255
  mac_length : ∀ key message, (backend.mac key message).length = 32
  signature_length : ∀ key message signature,
    backend.sign key message = .ok signature → signature.length = 64
  password_length : ∀ password record,
    backend.passwordHash password = .ok record → record.length = 48

/-- A computation binding is needed in addition to the P0 tag/length checker:
    merely fabricating a successful reply establishes no backend theorem. -/
def encodeOpen {Secret : Type} (handle : Secret → Checked SecretHandle) :
    Except Error Secret → Checked Reply
  | .error e => .right (.left (.nat e.code))
  | .ok secret => .right (.right (.right (.right (handle secret))))

/-- Authentication law is about the actual backend invocation, not transport
    tags or a public Boolean. Failed operations have no plaintext witness. -/
theorem authenticated_open {Secret : Type} (backend : Backend Secret)
    (Authentic : Secret → List Nat → List Nat → Secret → Prop)
    (laws : BackendLaws backend Authentic) (key plain : Secret) (cipher aad : List Nat)
    (success : backend.openCipher key cipher aad = .ok plain) :
    Authentic key cipher aad plain := laws.open_sound key cipher aad plain success

theorem rejected_open_has_no_plaintext {Secret : Type} (backend : Backend Secret)
    (key : Secret) (cipher aad : List Nat) (error : Error)
    (failed : backend.openCipher key cipher aad = .error error) :
    ¬ ∃ plain, backend.openCipher key cipher aad = .ok plain := by
  rintro ⟨plain, success⟩
  rw [failed] at success
  cases success

/- Native adapter premises (not proved by the P0 metadata computation): actual
   byte decoding is injective; secret handles refer to the invoked operation's
   owned secrets; complete current facts/identities are read under the transaction;
   input count and per-field bounds are checked before authorization; authorization
   occurs before transaction entry and is rerun on every retry; schema/history,
   generation and request scope are checked in their native order; store lookup
   and backend execution happen only afterward; final scope precedes publication.
   OS RNG availability/entropy, bounded per-key GCM use, ring algorithm behavior,
   operator secret provisioning, physical zeroize and subtle timing are external.
   This library deliberately promises no service-wide constant-time behavior. -/

end Ral.CryptoData
