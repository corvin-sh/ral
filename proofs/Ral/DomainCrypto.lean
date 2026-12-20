import Ral.CryptoData

namespace Ral.DomainCrypto

open PureTerm Library CryptoData
open SnapshotData (constant fst snd fork choose conjunction constant_spec fst_spec snd_spec
  fork_spec choose_spec conjunction_spec)

set_option backward.isDefEq.respectTransparency.types false

private def number (n : Nat) : PureFunction input Number := constant (BinaryNatural.encode n)
private def le (a b : PureFunction input Number) : PureFunction input .boolean :=
  (fork a b).compose BinaryNatural.lessEqual
private def eq (a b : PureFunction input Number) : PureFunction input .boolean :=
  (fork a b).compose BinaryNatural.equal

@[simp] private theorem le_spec (a b : PureFunction input Number) (x : Checked input) :
    (le a b).meaning x = boolean
      (decide (BinaryNatural.value (a.meaning x) ≤ BinaryNatural.value (b.meaning x))) := by
  simp only [le, PureFunction.compose_meaning, fork_spec, BinaryNatural.lessEqual_checked]

@[simp] private theorem eq_spec (a b : PureFunction input Number) (x : Checked input) :
    (eq a b).meaning x = boolean
      (BinaryNatural.value (a.meaning x) == BinaryNatural.value (b.meaning x)) := by
  simp only [eq, PureFunction.compose_meaning, fork_spec, BinaryNatural.equal_values]

/-- Every comparison traverses binary representation, including 600000. -/
def format (kind : Format) : PureFunction Number .boolean :=
  match kind with
  | .random => conjunction (le (number 1) (PureFunction.identity _))
      (le (PureFunction.identity _) (number 4096))
  | .signingSeed | .publicKey | .digest | .mac | .aesKey | .passwordDerived =>
      eq (PureFunction.identity _) (number 32)
  | .signature => eq (PureFunction.identity _) (number 64)
  | .nonce => eq (PureFunction.identity _) (number 12)
  | .tag | .passwordSalt => eq (PureFunction.identity _) (number 16)
  | .passwordRecord => eq (PureFunction.identity _) (number 48)
  | .passwordIterations => eq (PureFunction.identity _) (number 600000)
  | .ciphertext => le (number 28) (PureFunction.identity _)

@[simp] private theorem identity_spec (x : Checked a) :
    (PureFunction.identity a).meaning x = x := rfl

theorem format_spec (kind : Format) (x : Checked Number) :
    (format kind).meaning x = boolean (formatValid kind (BinaryNatural.value x)) := by
  cases kind <;> simp only [format, formatValid, conjunction_spec, le_spec, eq_spec,
    identity_spec, number, constant_spec, BinaryNatural.value_encode,
    DomainAuthority.truth_boolean]

private def byte : PureFunction .nat .boolean :=
  (fork (PureFunction.identity _) (constant (.nat 255))).compose Library.lessEqual

private theorem byte_spec (x : Checked .nat) :
    byte.meaning x = boolean (decide (x.asNat ≤ 255)) := by
  simp only [byte, PureFunction.compose_meaning, fork_spec, identity_spec,
    constant_spec, lessEqual_checked_spec, Checked.asNat_nat]
  rfl

/-- Size is counted from actual input data, not a caller's reported byte count.
    Nat byte cells are checked, so values outside 0..255 are not wire bytes. -/
def inputBound : PureFunction BoundInput .boolean :=
  conjunction ((snd _ _).compose (DomainAuthority.every byte))
    (le ((snd _ _).compose (BinaryNatural.length .nat)) (fst _ _))

theorem inputBound_spec (x : Checked BoundInput) :
    inputBound.meaning x = boolean (within x) := by
  simp only [inputBound, conjunction_spec, PureFunction.compose_meaning,
    snd_spec, fst_spec, DomainAuthority.every_spec, byte_spec, DomainAuthority.truth_boolean,
    le_spec, BinaryNatural.length_checked, BinaryNatural.value_encode, within, byteSequence]

def inputBounds : PureFunction InputsInput .boolean :=
  conjunction (eq (fst _ _) ((snd _ _).compose (BinaryNatural.length BoundInput)))
    ((snd _ _).compose (DomainAuthority.every inputBound))

theorem inputBounds_spec (x : Checked InputsInput) :
    inputBounds.meaning x = boolean (inputsWithin x) := by
  simp only [inputBounds, conjunction_spec, eq_spec, PureFunction.compose_meaning,
    fst_spec, snd_spec, BinaryNatural.length_checked, BinaryNatural.value_encode,
    DomainAuthority.every_spec, inputBound_spec, DomainAuthority.truth_boolean, inputsWithin]

/-- Exact AES-GCM nonce/tag overhead. This is not encryption. Admission to a
    declared <=4096 source output remains the existing source policy's job. -/
def sealedLength : PureFunction Number Number :=
  (fork (PureFunction.identity _) (number 28)).compose BinaryNaturalAdd.addClient.val

theorem sealedLength_spec (x : Checked Number) :
    sealedLength.meaning x = BinaryNatural.encode (BinaryNatural.value x + 28) := by
  simp only [sealedLength, PureFunction.compose_meaning, fork_spec, identity_spec,
    number, constant_spec, BinaryNaturalAdd.addClient_spec, Checked.parts_pair,
    BinaryNatural.value_encode]

private def nonzero : PureFunction Number .boolean :=
  choose (eq (PureFunction.identity _) (number 0))
    (constant (boolean false)) (constant (boolean true))

private theorem nonzero_spec (x : Checked Number) :
    nonzero.meaning x = boolean (decide (BinaryNatural.value x ≠ 0)) := by
  simp only [nonzero, choose_spec, eq_spec, identity_spec, number, constant_spec,
    BinaryNatural.value_encode, DomainAuthority.truth_boolean]
  by_cases h : BinaryNatural.value x = 0 <;> simp [h] <;> rfl

private def publishBytes : PureFunction BoundInput Result :=
  choose (conjunction ((fst _ _).compose nonzero) inputBound)
    (right (left (second (ref .zero)))).toFunction
    (constant (failure .outputViolation))

private theorem publishBytes_spec (x : Checked BoundInput) :
    publishBytes.meaning x =
      if decide (BinaryNatural.value x.parts.1 ≠ 0) && within x
      then .right (.left x.parts.2) else failure .outputViolation := by
  simp only [publishBytes, choose_spec, conjunction_spec, PureFunction.compose_meaning,
    fst_spec, nonzero_spec, inputBound_spec, DomainAuthority.truth_boolean,
    toFunction_meaning, right_value, left_value, second_value, ref_value,
    Environment.cons, constant_spec]

private def publishBool : PureFunction (.product Number .boolean) Result :=
  choose (eq (fst _ _) (number 0))
    (right (right (second (ref .zero)))).toFunction
    (constant (failure .outputViolation))

private theorem publishBool_spec (x : Checked (.product Number .boolean)) :
    publishBool.meaning x =
      if BinaryNatural.value x.parts.1 == 0 then .right (.right x.parts.2)
      else failure .outputViolation := by
  simp only [publishBool, choose_spec, eq_spec, fst_spec, number, constant_spec,
    BinaryNatural.value_encode, DomainAuthority.truth_boolean, toFunction_meaning,
    right_value, second_value, ref_value, Environment.cons]

private def publishValue : PureFunction (.product Number CryptoData.Value) Result :=
  (cases (second (ref .zero))
    (call publishBytes (pair (first (ref (.successor .zero))) (ref .zero)))
    (cases (ref .zero)
      (call publishBool (pair (first (ref (.successor (.successor .zero)))) (ref .zero)))
      (literal (failure .outputViolation)))).toFunction

private def publishComplete : PureFunction (.product Number (.sum .nat CryptoData.Value)) Result :=
  (cases (second (ref .zero)) (left (ref .zero))
    (call publishValue (pair (first (ref (.successor .zero))) (ref .zero)))).toFunction

/-- Only public Bytes/Bool can leave. Secret is rejected even for a malicious
    transport tag, independent of handle value and declared output bound. -/
def publish : PureFunction PublishInput Result :=
  (cases (second (ref .zero)) (literal (failure .operationFailed))
    (call publishComplete (pair (first (ref (.successor .zero))) (ref .zero)))).toFunction

theorem publish_spec (x : Checked PublishInput) :
    publish.meaning x = publication x := by
  simp only [publish, publishComplete, publishValue, toFunction_meaning, cases_value,
    call_value, pair_value, first_value, second_value, ref_value, Environment.cons,
    literal_value, left_value, publication]
  cases h : x.parts.2.branch with
  | inl _ => erw [h]
  | inr complete =>
    erw [h]
    dsimp only
    cases c : complete.branch with
    | inl _ => erw [c]
    | inr value =>
      erw [c]
      dsimp only
      cases v : value.branch with
      | inl bytes =>
        erw [v]
        exact publishBytes_spec _
      | inr rest =>
        erw [v]
        dsimp only
        cases r : rest.branch with
        | inl flag =>
          exact publishBool_spec _
        | inr _ => rfl

/-- The existing imported authority computation and exact history/generation
    binding are rerun, rather than accepting a caller-supplied allowed bit.
    This pure decision is not a proof that SQL snapshots are authentic/current. -/
def guarded : PureFunction GateInput Result :=
  choose ((fst _ _).compose DomainSnapshot.authorityClient)
    (choose (((snd _ _).compose (fst _ _)).compose DomainSnapshot.bindingEqual)
      (((snd _ _).compose (snd _ _)).compose publish)
      (constant (failure .staleBinding)))
    (constant (failure .forbidden))

theorem guarded_spec (x : Checked GateInput) :
    guarded.meaning x = guardedPublication x := by
  rw [guarded, choose_spec, PureFunction.compose_meaning, fst_spec,
    DomainSnapshot.authorityClient_spec, DomainAuthority.truth_boolean]
  rw [choose_spec, PureFunction.compose_meaning, PureFunction.compose_meaning,
    snd_spec, fst_spec, DomainSnapshot.bindingEqual_spec, DomainAuthority.truth_boolean]
  rw [PureFunction.compose_meaning, PureFunction.compose_meaning, snd_spec, snd_spec,
    publish_spec, constant_spec, constant_spec]
  rfl

/-- Input errors take precedence over authority/history/output decisions. Actual
    backend execution must still be deferred by the host until preflight passes. -/
def request : PureFunction RequestInput Result :=
  choose ((fst _ _).compose inputBounds) ((snd _ _).compose guarded)
    (constant (failure .inputTooLarge))

theorem request_spec (x : Checked RequestInput) :
    request.meaning x = requestPublication x := by
  rw [request, choose_spec, PureFunction.compose_meaning, fst_spec,
    inputBounds_spec, DomainAuthority.truth_boolean, PureFunction.compose_meaning,
    snd_spec, guarded_spec, constant_spec]
  rfl

structure Implementation where
  format : Format → PureFunction Number .boolean
  inputBound : PureFunction BoundInput .boolean
  sealedLength : PureFunction Number Number
  publish : PureFunction PublishInput Result
  guarded : PureFunction GateInput Result
  inputBounds : PureFunction InputsInput .boolean
  request : PureFunction RequestInput Result

structure Contract (implementation : Implementation) : Prop where
  format : ∀ kind x, (implementation.format kind).meaning x =
    boolean (formatValid kind (BinaryNatural.value x))
  inputBound : ∀ x, implementation.inputBound.meaning x = boolean (within x)
  sealedLength : ∀ x, implementation.sealedLength.meaning x =
    BinaryNatural.encode (BinaryNatural.value x + 28)
  publish : ∀ x, implementation.publish.meaning x = publication x
  guarded : ∀ x, implementation.guarded.meaning x = guardedPublication x
  inputBounds : ∀ x, implementation.inputBounds.meaning x = boolean (inputsWithin x)
  request : ∀ x, implementation.request.meaning x = requestPublication x

def definition : Module.Definition Implementation :=
  ⟨⟨"domain.crypto", 1⟩, ⟨format, inputBound, sealedLength, publish, guarded, inputBounds, request⟩⟩
def specification : Module.Specification Implementation :=
  ⟨definition.identity, Contract⟩
theorem certificate : Module.Certificate True specification definition :=
  ⟨fun _ => ⟨format_spec, inputBound_spec, sealedLength_spec, publish_spec, guarded_spec,
    inputBounds_spec, request_spec⟩⟩
def client : Implementation :=
  (Module.importDefinition definition specification certificate True.intro).val

theorem client_contract : Contract client :=
  Module.import_sound definition specification certificate True.intro

theorem client_format (kind : Format) (x : Checked Number) :
    (client.format kind).meaning x = boolean (formatValid kind (BinaryNatural.value x)) :=
  client_contract.format kind x
theorem client_inputBound (x : Checked BoundInput) :
    client.inputBound.meaning x = boolean (within x) := client_contract.inputBound x
theorem client_sealedLength (x : Checked Number) :
    client.sealedLength.meaning x = BinaryNatural.encode (BinaryNatural.value x + 28) :=
  client_contract.sealedLength x
theorem client_publish (x : Checked PublishInput) :
    client.publish.meaning x = publication x := client_contract.publish x
theorem client_guarded (x : Checked GateInput) :
    client.guarded.meaning x = guardedPublication x := client_contract.guarded x
theorem client_inputBounds (x : Checked InputsInput) :
    client.inputBounds.meaning x = boolean (inputsWithin x) := client_contract.inputBounds x
theorem client_request (x : Checked RequestInput) :
    client.request.meaning x = requestPublication x := client_contract.request x

theorem invalid_inputs_precede_authority (x : Checked RequestInput)
    (invalid : inputsWithin x.parts.1 = false) :
    client.request.meaning x = failure .inputTooLarge := by
  rw [client_request]
  simp [requestPublication, invalid]

/-- The public source construction remains the existing certified syntax
    checker: named-key provenance, role/arity/depth limits and declassification
    are derived from syntax there, never asserted by a descriptor caller here. -/
def sourceClient (declaration : CryptoPolicyData.Declaration) :=
  DomainCryptoPolicy.client declaration

theorem secret_never_published (bound handle : Checked Number) :
    client.publish.meaning (.pair bound (.right (.right (.right (.right handle))))) =
      failure .outputViolation := by
  rw [client_publish]
  rfl

theorem incomplete_never_published (bound : Checked Number) :
    client.publish.meaning (.pair bound (.left .unit)) = failure .operationFailed := by
  rw [client_publish]
  rfl

theorem backend_error_preserved (bound : Checked Number) (error : Checked .nat) :
    client.publish.meaning (.pair bound (.right (.left error))) = .left error := by
  rw [client_publish]
  rfl

theorem public_bytes_allowed (bound : Checked Number) (bytes : Checked Bytes)
    (positive : BinaryNatural.value bound ≠ 0) (fits : within (.pair bound bytes) = true) :
    client.publish.meaning (.pair bound (.right (.right (.left bytes)))) = .right (.left bytes) := by
  rw [client_publish]
  simp only [publication, Checked.parts_pair, Checked.branch_right, Checked.branch_left,
    fits, Bool.and_true, decide_eq_true_eq]
  rw [if_pos positive]

/-- Explicit hash declassification bound to the actual backend result. The law
    gives no collision-resistance or noninterference claim, and does not turn a
    fabricated public reply into evidence that the backend was invoked. -/
theorem hash_declassification_allowed {Secret : Type} (backend : Backend Secret)
    (Authentic : Secret → List Nat → List Nat → Secret → Prop)
    (laws : BackendLaws backend Authentic) (input : List Nat ⊕ Secret)
    (bound : Checked Number) (fits : 32 ≤ BinaryNatural.value bound) :
    client.publish.meaning
      (.pair bound (.right (.right (.left (encodeBytes (backend.hash input)))))) =
      .right (.left (encodeBytes (backend.hash input))) := by
  apply public_bytes_allowed
  · omega
  · have valid := encodeBytes_valid (backend.hash input) (laws.hash_bytes input)
    change (byteSequence (encodeBytes (backend.hash input)) &&
      decide ((sequenceValues (encodeBytes (backend.hash input))).length ≤ BinaryNatural.value bound)) = true
    rw [valid, Bool.true_and]
    apply decide_eq_true_eq.mpr
    simpa only [encodeBytes, sequenceValues_sequence, List.length_map, laws.hash_length] using fits

theorem wrong_boolean_output_denied (bound : Checked Number) (flag : Checked .boolean)
    (nonzero : BinaryNatural.value bound ≠ 0) :
    client.publish.meaning (.pair bound (.right (.right (.right (.left flag))))) =
      failure .outputViolation := by
  rw [client_publish]
  simp only [publication, Checked.parts_pair, Checked.branch_right, Checked.branch_left,
    beq_iff_eq, nonzero, ↓reduceIte]

/-- A negative MAC/signature/password verification is a successful public false,
    not an authentication exception and not a positive authenticity assertion. -/
theorem verification_false_is_public :
    client.publish.meaning (.pair BinaryNatural.zero
      (.right (.right (.right (.left (boolean false)))))) =
      .right (.right (boolean false)) := by
  rw [client_publish]
  rfl

theorem oversized_public_denied (bound : Checked Number) (bytes : Checked Bytes)
    (oversized : BinaryNatural.value bound < (sequenceValues bytes).length) :
    client.publish.meaning (.pair bound (.right (.right (.left bytes)))) =
      failure .outputViolation := by
  rw [client_publish]
  have notFits : ¬ (sequenceValues bytes).length ≤ BinaryNatural.value bound := by omega
  simp only [publication, Checked.parts_pair, Checked.branch_right, Checked.branch_left,
    within, notFits, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

theorem unauthorized_denied (x : Checked GateInput)
    (denied : DomainAuthority.permitted x.parts.1 = false) :
    client.guarded.meaning x = failure .forbidden := by
  rw [client_guarded]
  simp [guardedPublication, denied]

theorem stale_binding_denied (x : Checked GateInput)
    (allowed : DomainAuthority.permitted x.parts.1 = true)
    (stale : DomainSnapshot.sameBinding x.parts.2.parts.1.parts.1 x.parts.2.parts.1.parts.2 = false) :
    client.guarded.meaning x = failure .staleBinding := by
  rw [client_guarded]
  simp [guardedPublication, allowed, stale]

/-- Even authenticated decryption returns Secret, never an automatically public
    plaintext. Explicit checked hash/seal/equality can consume it separately. -/
theorem open_result_not_raw_output {Secret : Type} (handle : Secret → Checked SecretHandle)
    (result : Except Error Secret) (bound : Checked Number) :
    client.publish.meaning (.pair bound (encodeOpen handle result)) =
      match result with
      | .error error => failure error
      | .ok _ => failure .outputViolation := by
  cases result with
  | error error => exact backend_error_preserved bound (.nat error.code)
  | ok secret => exact secret_never_published bound (handle secret)

theorem short_cipher_rejected {Secret : Type} (backend : Backend Secret)
    (Authentic : Secret → List Nat → List Nat → Secret → Prop)
    (laws : BackendLaws backend Authentic) (handle : Secret → Checked SecretHandle)
    (key : Secret) (cipher aad : List Nat) (bound : Checked Number)
    (short : cipher.length < 28) :
    (client.format .ciphertext).meaning (BinaryNatural.encode cipher.length) = boolean false ∧
    client.publish.meaning (.pair bound
      (encodeOpen handle (backend.openCipher key cipher aad))) = failure .invalidCiphertext := by
  constructor
  · rw [client_format]
    have notFits : ¬ 28 ≤ cipher.length := by omega
    simp [formatValid, notFits]
  · rw [laws.short_cipher key cipher aad short]
    exact backend_error_preserved bound (.nat Error.invalidCiphertext.code)

/-- This is the real native permission scanner, not a Boolean supplied in a
    request. An adapter may use it to admit a compiled client; the safety law
    includes resource exhaustion and rejected execution, not only success. -/
def effectAdmission (function : PureFunction input output) : Bool :=
  Native.Effects.codeAllowed PureWorld.permissions (Native.compile function.code)

set_option maxRecDepth 10000 in
theorem publication_effect_admitted : effectAdmission client.publish = true := by decide

set_option maxRecDepth 10000 in
theorem request_effect_admitted : effectAdmission client.request = true := by decide

theorem admitted_effects_silent (function : PureFunction input output)
    (admitted : effectAdmission function = true) (steps cells : Nat)
    (env : List Ral.Value) (world : Native.World) :
    Native.Effects.WorldSafe PureWorld.permissions world
      (Native.Effects.outcomeWorld
        (Native.evaluate steps cells (Native.compile function.code) env world)) :=
  Native.Effects.evaluate_safe PureWorld.permissions steps cells
    (Native.compile function.code) env world admitted

theorem client_executes (x : Checked GateInput) (world : World [] .unit) :
    evaluate (client.guarded.steps x + extraSteps) (client.guarded.cells x + extraCells)
      client.guarded.code (Environment.empty.cons x) world =
      .success (guardedPublication x) world extraSteps extraCells := by
  rw [← client_guarded x]
  exact client.guarded.executes x world

theorem request_executes (x : Checked RequestInput) (world : World [] .unit) :
    evaluate (client.request.steps x + extraSteps) (client.request.cells x + extraCells)
      client.request.code (Environment.empty.cons x) world =
      .success (requestPublication x) world extraSteps extraCells := by
  rw [← client_request x]
  exact client.request.executes x world

end Ral.DomainCrypto
