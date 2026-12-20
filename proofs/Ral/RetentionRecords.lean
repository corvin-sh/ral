import Ral.DomainRetention

namespace Ral.RetentionRecords

open PureTerm Library SnapshotData RetentionData

/-- Complete Records scalar payload, in declaration order. Signed fields retain
    invalid wire values until validation, including Bool and enum ordinals. -/
abbrev Payload := Ty.product Signed (.product Signed (.product Signed (.product Signed Signed)))
abbrev Record := Row Payload

/-- Canonical, injective declaration text, not a hash or a caller authorization.
    The adapter must derive this from the actual table/schema in its transaction. -/
def schemaText : String :=
  "Records{owner_id:SubjectId=Int[0,1000000];units:Units=Int[0,1000000];expires_at:UnixSecond=Int[0,4102444800];legal_hold:Bool[0,1];status:Status{Archived=0,Active=1};owned_by:owner_id;retention:expires_at,legal_hold}"
def schema : Checked Identity := sequence (schemaText.toList.map (fun c => Checked.nat c.toNat))

def bounded (maximum : Nat) (value : Checked Signed) : Bool :=
  match value.branch with
  | .inl _ => false
  | .inr n => decide (BinaryNatural.value n ≤ maximum)

def boundCode (maximum : Nat) : PureFunction Signed .boolean :=
  (cases (ref .zero) (literal (boolean false))
    (call BinaryNatural.lessEqual (pair (ref .zero) (literal (BinaryNatural.encode maximum))))).toFunction

private theorem signed_cases (x : Checked Signed) :
    (∃ n, x = Checked.left n) ∨ (∃ n, x = Checked.right n) := by
  obtain ⟨raw, typed⟩ := x
  cases typed with
  | left h => exact .inl ⟨⟨_, h⟩, rfl⟩
  | right h => exact .inr ⟨⟨_, h⟩, rfl⟩

theorem boundCode_spec (maximum : Nat) (x : Checked Signed) :
    (boundCode maximum).meaning x = boolean (bounded maximum x) := by
  rcases signed_cases x with ⟨n, h⟩ | ⟨n, h⟩ <;> subst x
  · rfl
  · change BinaryNatural.lessEqual.meaning (.pair n (BinaryNatural.encode maximum)) = _
    rw [BinaryNatural.lessEqual_checked, BinaryNatural.value_encode]
    rfl

def fieldMatches (number : Checked Number) (field : Checked Signed) : Bool :=
  match field.branch with
  | .inl _ => false
  | .inr n => BinaryNatural.value number == BinaryNatural.value n

def matchCode : PureFunction (.product Number Signed) .boolean :=
  (cases (second (ref .zero)) (literal (boolean false))
    (call BinaryNatural.equal (pair (first (ref (.successor .zero))) (ref .zero)))).toFunction

theorem matchCode_spec (number : Checked Number) (field : Checked Signed) :
    matchCode.meaning (.pair number field) = boolean (fieldMatches number field) := by
  rcases signed_cases field with ⟨n, h⟩ | ⟨n, h⟩ <;> subst field
  · rfl
  · simp only [matchCode, toFunction_meaning, cases_value, call_value, pair_value,
      first_value, second_value, ref_value, Environment.cons, Checked.parts_pair,
      Checked.branch_right]
    erw [BinaryNatural.equal_values]
    rfl

def ownerCode : PureFunction Record Signed :=
  (first (second (second (second (ref .zero))))).toFunction
def unitsCode : PureFunction Record Signed :=
  (first (second (second (second (second (ref .zero)))))).toFunction
def expiryFieldCode : PureFunction Record Signed :=
  (first (second (second (second (second (second (ref .zero))))))).toFunction
def holdFieldCode : PureFunction Record Signed :=
  (first (second (second (second (second (second (second (ref .zero)))))))).toFunction
def statusCode : PureFunction Record Signed :=
  (second (second (second (second (second (second (second (ref .zero)))))))).toFunction
def expiryCode : PureFunction Record Number :=
  (first (second (ref .zero))).toFunction
def holdCode : PureFunction Record Number :=
  (first (second (second (ref .zero)))).toFunction

/-- Source validate_row rules plus binding the query projections to payload.
    The primary key is not a SubjectId: SQLite's signed-i64 admission is external.
    Neither row IDs nor clocks are restricted to an artificial small bound. -/
def valid (row : Checked Record) : Bool :=
  let data := row.parts.2.parts.2.parts.2
  bounded 1000000 data.parts.1 &&
    (bounded 1000000 data.parts.2.parts.1 &&
      (bounded 4102444800 data.parts.2.parts.2.parts.1 &&
        (bounded 1 data.parts.2.parts.2.parts.2.parts.1 &&
          (bounded 1 data.parts.2.parts.2.parts.2.parts.2 &&
            (fieldMatches row.parts.2.parts.1 data.parts.2.parts.2.parts.1 &&
              fieldMatches row.parts.2.parts.2.parts.1 data.parts.2.parts.2.parts.2.parts.1)))))

def validate : PureFunction Record .boolean :=
  conjunction (ownerCode.compose (boundCode 1000000))
    (conjunction (unitsCode.compose (boundCode 1000000))
      (conjunction (expiryFieldCode.compose (boundCode 4102444800))
        (conjunction (holdFieldCode.compose (boundCode 1))
          (conjunction (statusCode.compose (boundCode 1))
            (conjunction ((fork expiryCode expiryFieldCode).compose matchCode)
              ((fork holdCode holdFieldCode).compose matchCode))))))

theorem validate_spec (row : Checked Record) :
    validate.meaning row = boolean (valid row) := by
  simp only [validate, conjunction_spec, PureFunction.compose_meaning, fork_spec,
    boundCode_spec, matchCode_spec, DomainAuthority.truth_boolean]
  simp only [valid, ownerCode, unitsCode, expiryFieldCode, holdFieldCode,
    statusCode, expiryCode, holdCode, toFunction_meaning, first_value, second_value,
    ref_value, Environment.cons]

def policy : Policy Payload := ⟨schema, valid, validate, validate_spec⟩

def client : PureFunction (Input Payload) Result := DomainRetention.client (some policy)
def absentClient : PureFunction (Input Payload) Result := DomainRetention.client none

theorem client_spec (x : Checked (Input Payload)) :
    client.meaning x = prepare (some policy) x := DomainRetention.client_spec _ _

theorem client_executes (x : Checked (Input Payload)) (world : World [] .unit) :
    evaluate (client.steps x + extraSteps) (client.cells x + extraCells)
      client.code (Environment.empty.cons x) world =
      .success (prepare (some policy) x) world extraSteps extraCells :=
  DomainRetention.client_executes _ _ _

end Ral.RetentionRecords
