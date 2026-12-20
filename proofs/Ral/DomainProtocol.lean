import Ral.ProtocolData
import Ral.DomainClientPolicy

namespace Ral.DomainProtocol
open Library ProtocolData PolicyConstruction PolicyConstruction.Calculation
set_option backward.isDefEq.respectTransparency.types false

/-- Version, table, optional transition (empty = absent), exact method. The wire
    parser must reject noncanonical version/ID spellings before this decoded API. -/
abbrev Route := Ty.product Number (.product Bytes (.product Bytes Bytes))
abbrev Selection := Ty.sum .nat Bytes

/-- Static declarations are library parameters, not caller-provided authorities.
    Identity contains the COMPLETE route, schema, bindings and operation contract. -/
structure Declaration where
  version : Nat
  table : String
  transition : String
  method : String
  identity : String
  format : Nat -- JSON 0, CBOR 1, Base64-CBOR 2, form 3, multipart 4
  bodyLimit : Nat
  keyed : Bool
  stream : Bool
  validVersion : 0 < version ∧ version ≤ 4294967295
  validLimit : 0 < bodyLimit ∧ bodyLimit ≤ 65536
  validFormat : format ≤ 4
  validMethod : method = "POST" ∨ (method = "GET" ∧ transition = "" ∧ format = 0 ∧ bodyLimit = 65536)
  validStream : stream = true → method = "GET" ∧ format = 0

def pathMatches (d : Declaration) (x : Checked Route) : Bool :=
  decide (x.parts.1 = BinaryNatural.encode d.version) &&
    (decide (x.parts.2.parts.1 = bytes d.table) &&
      decide (x.parts.2.parts.2.parts.1 = bytes d.transition))
def routeMatches (d : Declaration) (x : Checked Route) : Bool :=
  pathMatches d x && decide (x.parts.2.parts.2.parts.2 = bytes d.method)
def pathCalculation (d : Declaration) : Validator Route :=
  let x := inputVar (a := Route) .zero
  conjunction (same BinaryNatural.equality x.fst (binary d.version))
    (conjunction (same (sequenceEquality natEquality) x.snd.fst (constant (bytes d.table)))
      (same (sequenceEquality natEquality) x.snd.snd.fst (constant (bytes d.transition))))
def routeCalculation (d : Declaration) : Validator Route :=
  conjunction (pathCalculation d)
    (same (sequenceEquality natEquality) (inputVar (a := Route) .zero).snd.snd.snd
      (constant (bytes d.method)))
theorem path_model (d : Declaration) (x : Checked Route) :
    (pathCalculation d).model (Environment.empty.cons x) = boolean (pathMatches d x) := by
  simp only [pathCalculation, conjunction, same, inputVar, fst, snd, constant, binary,
    Environment.cons, DomainAuthority.truth_boolean, pathMatches]
theorem route_model (d : Declaration) (x : Checked Route) :
    (routeCalculation d).model (Environment.empty.cons x) = boolean (routeMatches d x) := by
  simp only [routeCalculation, conjunction, path_model, same, inputVar, snd,
    constant, Environment.cons, DomainAuthority.truth_boolean, routeMatches]

def knownCalculation (ds : List Declaration) : Validator Route :=
  ds.foldr (fun d rest => disjunction (pathCalculation d) rest) (flag false)
theorem known_model (ds : List Declaration) (x : Checked Route) :
    (knownCalculation ds).model (Environment.empty.cons x) = boolean (ds.any (fun d => pathMatches d x)) := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [knownCalculation, List.foldr_cons, disjunction, path_model,
      DomainAuthority.truth_boolean, List.any_cons]
    change boolean (pathMatches d x ||
      DomainAuthority.truth ((knownCalculation ds).model (Environment.empty.cons x))) = _
    rw [ih, DomainAuthority.truth_boolean]

def versionValid (x : Checked Route) : Bool :=
  decide (1 ≤ BinaryNatural.value x.parts.1) && decide (BinaryNatural.value x.parts.1 ≤ 4294967295)
def versionCalculation : Validator Route :=
  invoke (unsigned 1 4294967295).function (inputVar (a := Route) .zero).fst

private theorem version_model (x : Checked Route) :
    versionCalculation.model (Environment.empty.cons x) = boolean (versionValid x) := by
  simp only [versionCalculation, invoke, Calculation.function_spec, unsigned, conjunction,
    le, binary, constant, inputVar, fst, Environment.cons, BinaryNatural.value_encode,
    DomainAuthority.truth_boolean, versionValid]

private theorem choose_model (condition : Calculation context .boolean)
    (yes no : Calculation context a) (env : Environment context) :
    (choose condition yes no).model env =
      if DomainAuthority.truth (condition.model env) then yes.model env else no.model env := rfl

private theorem constant_model (value : Checked a) (env : Environment context) :
    (constant value).model env = value := rfl

/-- Unlike a generic allow flag, the method error is computed from the SAME
    declaration set used for selection. First exact declaration wins, as Rust. -/
def selectionCalculation (ds : List Declaration) : Calculation [Route] Selection :=
  let fallback := choose (knownCalculation ds) (constant (.left (.nat 405))) (constant (.left (.nat 404)))
  let selected := ds.foldr (fun d rest => choose (routeCalculation d)
    (constant (.right (bytes d.identity))) rest) fallback
  choose versionCalculation selected (constant (.left (.nat 400)))

def selectedModel (ds : List Declaration) (x : Checked Route) : Checked Selection :=
  ds.foldr (fun d rest => if routeMatches d x then .right (bytes d.identity) else rest)
    (.left (.nat (if ds.any (fun d => pathMatches d x) then 405 else 404)))
def selectionModel (ds : List Declaration) (x : Checked Route) : Checked Selection :=
  if versionValid x then selectedModel ds x else .left (.nat 400)

theorem fold_selection_model (ds : List Declaration) (fallback : Calculation [Route] Selection)
    (x : Checked Route) :
    (ds.foldr (fun d rest => choose (routeCalculation d)
      (constant (.right (bytes d.identity))) rest) fallback).model (Environment.empty.cons x) =
    ds.foldr (fun d rest => if routeMatches d x then .right (bytes d.identity) else rest)
      (fallback.model (Environment.empty.cons x)) := by
  induction ds with
  | nil => rfl
  | cons d ds ih => simp only [List.foldr_cons, choose_model, route_model,
      DomainAuthority.truth_boolean, constant_model, ih]

def select (ds : List Declaration) : PureFunction Route Selection := (selectionCalculation ds).function

private theorem selection_error_if (condition : Bool) :
    (if condition then (.left (.nat 405) : Checked Selection) else .left (.nat 404)) =
      .left (.nat (if condition then 405 else 404)) := by
  cases condition <;> rfl

theorem select_spec (ds : List Declaration) (x : Checked Route) :
    (select ds).meaning x = selectionModel ds x := by
  rw [select, Calculation.function_spec]
  simp only [selectionCalculation, choose_model, version_model, DomainAuthority.truth_boolean,
    fold_selection_model, known_model, constant_model, selectionModel, selectedModel,
    selection_error_if]

theorem invalid_version (ds : List Declaration) (x : Checked Route) (h : versionValid x = false) :
    (select ds).meaning x = .left (.nat 400) := by rw [select_spec]; simp [selectionModel, h]

theorem fold_selected (ds : List Declaration) (x : Checked Route) (error : Checked .nat)
    (identity : Checked Bytes)
    (h : ds.foldr (fun d rest => if routeMatches d x then .right (bytes d.identity) else rest)
      (.left error : Checked Selection) = .right identity) :
    ∃ d ∈ ds, routeMatches d x = true ∧ identity = bytes d.identity := by
  induction ds with
  | nil =>
    have impossible := congrArg Checked.branch h
    simp only [List.foldr_nil, Checked.branch_left, Checked.branch_right] at impossible
    cases impossible
  | cons d ds ih =>
    simp only [List.foldr_cons] at h
    by_cases matched : routeMatches d x = true
    · simp only [matched, ↓reduceIte] at h
      have identity_eq := congrArg Checked.branch h
      simp only [Checked.branch_right, Sum.inr.injEq] at identity_eq
      exact ⟨d, List.mem_cons_self, matched, identity_eq.symm⟩
    · simp only [matched, ↓reduceIte] at h
      obtain ⟨found, member, matchedFound, same⟩ := ih h
      exact ⟨found, List.mem_cons_of_mem _ member, matchedFound, same⟩

theorem selected_declared (ds : List Declaration) (x : Checked Route) (identity : Checked Bytes)
    (h : (select ds).meaning x = .right identity) :
    ∃ d ∈ ds, routeMatches d x = true ∧ identity = bytes d.identity := by
  rw [select_spec] at h
  unfold selectionModel at h
  split at h
  · exact fold_selected ds x _ identity h
  · have impossible := congrArg Checked.branch h
    simp only [Checked.branch_left, Checked.branch_right] at impossible
    cases impossible

theorem fold_no_match (ds : List Declaration) (x : Checked Route) (fallback : Checked Selection)
    (none : ∀ d ∈ ds, routeMatches d x = false) :
    ds.foldr (fun d rest => if routeMatches d x then .right (bytes d.identity) else rest)
      fallback = fallback := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    have head := none d List.mem_cons_self
    have tail : ∀ item ∈ ds, routeMatches item x = false := by
      intro item member; exact none item (List.mem_cons_of_mem _ member)
    simp only [List.foldr_cons, head, Bool.false_eq_true, ↓reduceIte, ih tail]

theorem method_not_allowed (ds : List Declaration) (x : Checked Route)
    (version : versionValid x = true) (known : ds.any (fun d => pathMatches d x) = true)
    (none : ∀ d ∈ ds, routeMatches d x = false) :
    (select ds).meaning x = .left (.nat 405) := by
  rw [select_spec]
  simp only [selectionModel, version, ↓reduceIte, selectedModel, known, fold_no_match ds x _ none]

theorem unknown_route (ds : List Declaration) (x : Checked Route)
    (version : versionValid x = true) (unknown : ds.any (fun d => pathMatches d x) = false)
    (none : ∀ d ∈ ds, routeMatches d x = false) :
    (select ds).meaning x = .left (.nat 404) := by
  rw [select_spec]
  simp only [selectionModel, version, ↓reduceIte, selectedModel, unknown,
    Bool.false_eq_true, fold_no_match ds x _ none]

/-- Decoded MIME retains all header occurrences and all parameters, including
    duplicates. Names/essences are ASCII-case-folded by the faithful decoder. -/
abbrev Media := Ty.product Bytes (.list (.product Bytes Bytes))
abbrev AcceptItem := Ty.product Bytes (.list Number)
abbrev Accept := Ty.list (.list AcceptItem)
abbrev Wire := Ty.product Bytes (.product Bytes (.list Media))
abbrev Arguments (a : Ty) := Ty.product (.list Bytes)
  (.product (.list Bytes) (.product (.list Bytes) a))
abbrev Request (a : Ty) := Ty.product Route
  (.product Wire (.product Accept (.product Bytes (.product Number (Arguments a)))))
abbrev Bound (a : Ty) := Ty.product Bytes (.product .nat (.product Number (.product Bytes a)))

def essence (format : Nat) : String := match format with
  | 1 => "application/cbor" | 2 => "application/base64+cbor"
  | 3 => "application/x-www-form-urlencoded" | 4 => "multipart/form-data"
  | _ => "application/json"

def mediaValidator (format : Nat) : Validator Media :=
  let x := inputVar (a := Media) .zero
  let eqText := fun (s : String) (v : Calculation [Media] Bytes) =>
    same (sequenceEquality natEquality) v (constant (bytes s))
  let parameter : Validator (.product Bytes Bytes) :=
    let p := inputVar (a := .product Bytes Bytes) .zero
    if format == 4 then
      conjunction (same (sequenceEquality natEquality) p.fst (constant (bytes "boundary")))
        (conjunction (le (binary 1) (size p.snd))
          (conjunction (le (size p.snd) (binary 70))
            (all (conjunction (atMost (natural 33) (inputVar .zero))
              (conjunction (atMost (inputVar .zero) (natural 126))
                (negation (equalNat (inputVar .zero) (natural 34))))) p.snd)))
    else conjunction (same (sequenceEquality natEquality) p.fst (constant (bytes "charset")))
      (same (sequenceEquality natEquality) p.snd (constant (bytes "utf-8")))
  conjunction (eqText (essence format) x.fst)
    (if format == 4 then conjunction (same BinaryNatural.equality (size x.snd) (binary 1))
      (all parameter x.snd)
    else if format == 0 || format == 3 then
      conjunction (le (size x.snd) (binary 1)) (all parameter x.snd)
    else same BinaryNatural.equality (size x.snd) (binary 0))

/-- Quality parameters are decoded thousandths; the syntax decoder must enforce
    exactly q=1, q=1.0{1,3}, or q=0.[0-9]{1,3}, preserving every parameter.
    Zero remains present and is rejected HERE, never dropped by the decoder. -/
def acceptsCalculation (media : String) : Validator Accept :=
  let x := inputVar (a := Accept) .zero
  let item : Validator AcceptItem :=
    let v := inputVar (a := AcceptItem) .zero
    conjunction (disjunction
      (same (sequenceEquality natEquality) v.fst (constant (bytes "*/*")))
      (same (sequenceEquality natEquality) v.fst (constant (bytes media))))
      (all (unsigned 1 1000) v.snd)
  let header : Validator (.list AcceptItem) := negation (all (negation item) (inputVar .zero))
  disjunction (conjunction (same BinaryNatural.equality (size x) (binary 0))
      (flag (media == "application/json")))
    (negation (all (negation header) x))

def responseFormat (format : Nat) : Calculation [Accept] .nat :=
  if format == 1 then choose (acceptsCalculation "application/cbor") (natural 1)
    (choose (acceptsCalculation "application/json") (natural 0) (natural 3))
  else if format == 2 then choose (acceptsCalculation "application/base64+cbor") (natural 2)
    (choose (acceptsCalculation "application/json") (natural 0) (natural 3))
  else choose (acceptsCalculation "application/json") (natural 0) (natural 3)

structure Contract (a : Ty) where
  declaration : Declaration
  body : List String
  query : List String
  headers : List String
  schema : Validator a
  /-- Source-selected scalar projections, checked in selected() order before
      any body decoding. Empty locations have the constant empty conjunction;
      nonempty locations must compute their declared value schema. -/
  queryValues : Validator a
  headerValues : Validator a

def requestGuards (c : Contract a) : List (Nat × Validator (Request a)) :=
  let x := inputVar (a := Request a) .zero
  let wire := x.snd.fst
  let accept := x.snd.snd.fst
  let key := x.snd.snd.snd.fst
  let id := x.snd.snd.snd.snd.fst
  let args := x.snd.snd.snd.snd.snd
  let contents := wire.snd.snd
  let d := c.declaration
  [(413, le (size wire.fst) (binary 65536)),
   (400, invoke versionCalculation.function x.fst),
   (404, invoke (pathCalculation d).function x.fst),
   (405, invoke (routeCalculation d).function x.fst),
   (400, le (size accept) (binary 1)),
   (406, atMost (invoke (responseFormat d.format).function accept) (natural 2)),
   (400, invoke (fieldNames c.query).function args.snd.fst),
   (400, invoke c.queryValues.function args.snd.snd.snd),
   (400, invoke (fieldNames c.headers).function args.snd.snd.fst),
   (400, invoke c.headerValues.function args.snd.snd.snd),
   (400, le id (binary 9223372036854775807))] ++
  (if d.method == "GET" then
    [(400, same BinaryNatural.equality (size wire.fst) (binary 0))]
   else
    [(413, le (size wire.fst) (binary d.bodyLimit)),
     (400, le (size contents) (binary 1)),
     (415, le (binary 1) (size contents)),
     (400, all (le (size (inputVar (a := Media) .zero).snd) (binary 1)) contents),
     (415, all (same (sequenceEquality natEquality) (inputVar (a := Media) .zero).fst
       (constant (bytes (essence d.format)))) contents),
     (if d.format == 4 then 400 else 415, all (mediaValidator d.format) contents)] ++
    (if d.format == 2 then [(413, le (size wire.snd.fst) (binary d.bodyLimit))] else []) ++
    (if d.keyed then
      [(400, conjunction (le (binary 1) (size key)) (invoke (text 128).function key))]
     else [(400, same BinaryNatural.equality (size key) (binary 0))])) ++
  [(400, invoke (fieldNames c.body).function args.fst),
   (400, invoke c.schema.function args.snd.snd.snd)]

def bindRequest (c : Contract a) : Calculation [Request a] (Bound a) :=
  let x := inputVar (a := Request a) .zero
  tuple (constant (bytes c.declaration.identity))
    (tuple (invoke (responseFormat c.declaration.format).function x.snd.snd.fst)
      (tuple x.snd.snd.snd.snd.fst (tuple x.snd.snd.snd.fst x.snd.snd.snd.snd.snd.snd.snd.snd)))

def request (c : Contract a) : PureFunction (Request a) (.sum .nat (Bound a)) :=
  guarded (requestGuards c) (bindRequest c)
def requestModel (c : Contract a) (x : Checked (Request a)) : Checked (.sum .nat (Bound a)) :=
  guardModel (requestGuards c) x ((bindRequest c).model (Environment.empty.cons x))
theorem request_spec (c : Contract a) (x : Checked (Request a)) :
    (request c).meaning x = requestModel c x := guarded_spec _ _ _
theorem accepted_schema (c : Contract a) (x : Checked (Request a)) (bound : Checked (Bound a))
    (h : (request c).meaning x = .right bound) :
    DomainAuthority.truth (c.schema.model (Environment.empty.cons
      x.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2.parts.2)) = true := by
  rw [request_spec] at h
  have every := accepted_guards (requestGuards c) x _ bound h
  have last := every (400, invoke c.schema.function
    (inputVar (a := Request a) .zero).snd.snd.snd.snd.snd.snd.snd.snd) (by
      simp [requestGuards])
  simpa only [invoke, Calculation.function_spec, inputVar, snd, Environment.cons] using last

/-- Typed responses and structured errors are validated independently of a
    network's success claim. Status, error code and message remain actual data. -/
abbrev Error := Ty.product Number (.product Bytes Bytes)
abbrev Response (a : Ty) := Ty.sum Error (.product Number a)
/-- Closed codes reachable from protocol/typed dispatch, transaction/schema and
    HTTP scope handling. Failure.json redacts dynamic diagnostic strings. -/
def errorCatalog : List (Nat × String) :=
  [(400, "invalid_input"), (413, "body_too_large"), (415, "unsupported_media_type"),
   (405, "method_not_allowed"), (404, "not_found"), (406, "not_acceptable"),
   (401, "unauthorized"), (403, "forbidden"), (500, "invalid_row"),
   (500, "invariant_violation"), (503, "resource_exhausted"), (409, "already_exists"),
   (409, "key_conflict"), (409, "guard_rejected"), (500, "internal_error"),
   (503, "database_busy"), (409, "constraint_conflict"), (500, "schema_mismatch"),
   (409, "history_mismatch"), (500, "outcome_unknown"), (499, "request_cancelled"),
   (504, "deadline_exceeded"), (503, "not_ready"), (400, "invalid_fence")]
def errorMessage (code : String) : String :=
  if code == "outcome_unknown" then "outcome unknown; inspect state before retrying"
  else if code == "deadline_exceeded" then "request deadline exceeded"
  else if code == "request_cancelled" then "request cancelled"
  else if code == "not_ready" then "declared component not ready"
  else if code == "invalid_input" then "request violates the declared input schema"
  else "operation failed; inspect error code"
def errorSchema : Validator Error :=
  let x := inputVar (a := Error) .zero
  errorCatalog.foldr (fun entry rest => disjunction
    (conjunction (same BinaryNatural.equality x.fst (binary entry.1))
      (conjunction (same (sequenceEquality natEquality) x.snd.fst (constant (bytes entry.2)))
        (same (sequenceEquality natEquality) x.snd.snd (constant (bytes (errorMessage entry.2)))))) rest)
    (flag false)
def responseSchema (schema : Validator a) : Validator (Response a) :=
  variant errorSchema (record (unsigned 200 201) schema)

def definition (c : Contract a) : Module.Definition (PureFunction (Request a) (.sum .nat (Bound a))) :=
  ⟨⟨"domain.protocol.request:" ++ c.declaration.identity, 1⟩, request c⟩
def specification (c : Contract a) : Module.Specification (PureFunction (Request a) (.sum .nat (Bound a))) :=
  ⟨(definition c).identity, fun f => ∀ x, f.meaning x = requestModel c x⟩
theorem certificate (c : Contract a) : Module.Certificate True (specification c) (definition c) :=
  ⟨fun _ => request_spec c⟩
def client (c : Contract a) : PureFunction (Request a) (.sum .nat (Bound a)) :=
  (Module.importDefinition (definition c) (specification c) (certificate c) True.intro).val
theorem client_spec (c : Contract a) (x : Checked (Request a)) :
    (client c).meaning x = requestModel c x :=
  Module.import_sound (definition c) (specification c) (certificate c) True.intro x
theorem client_executes (c : Contract a) (x : Checked (Request a)) (world : World [] .unit) :
    evaluate ((client c).steps x + extraSteps) ((client c).cells x + extraCells)
      (client c).code (Environment.empty.cons x) world =
      .success (requestModel c x) world extraSteps extraCells := by
  rw [← client_spec c x]
  exact (client c).executes x world

namespace Source

/-- Source-scoped versioned-protocol.ral contract, including the operation that
    the proposal names. Mutation/guard enforcement is not a protocol side effect. -/
def counterSchema : String :=
  "Counter{value:Count=Int[0,1000000];enabled:Bool;keyed add(delta:Count){require enabled:row.enabled;require room:delta<=1000000-row.value;set value=row.value+delta}}"
def counterDeclaration (version format : Nat) (binding : String)
    (hv : 0 < version ∧ version ≤ 4294967295) (hf : format ≤ 4) : Declaration :=
  ⟨version, "Counter", "add", "POST",
    counterSchema ++ ";route add_v" ++ toString version ++
      "{method:POST;table:Counter;transition:add;version:" ++ toString version ++
      ";format:" ++ essence format ++ ";body_limit:512;" ++ binding ++ "}",
    format, 512, true, false, hv, by decide, hf, .inl rfl, by intro h; cases h⟩
def counter1 := counterDeclaration 1 0 "body delta:Count" (by decide) (by decide)
def counter2 := counterDeclaration 2 3 "body delta:Count" (by decide) (by decide)
def counter3 := counterDeclaration 3 4 "body delta:Count" (by decide) (by decide)
def counter4 := counterDeclaration 4 1 "body delta:Count" (by decide) (by decide)
def counter5 := counterDeclaration 5 0 "query delta:Count" (by decide) (by decide)
def counter6 := counterDeclaration 6 0 "header delta:Count" (by decide) (by decide)
def counter7 := counterDeclaration 7 2 "body delta:Count" (by decide) (by decide)
def counterRead : Declaration :=
  ⟨1, "Counter", "", "GET", counterSchema ++
    ";route read_v1{method:GET;table:Counter;version:1;format:application/json;body_limit:65536;stream}",
    0, 65536, false, true, by decide, by decide, by decide,
    .inr ⟨rfl, rfl, rfl, rfl⟩, by intro _; exact ⟨rfl, rfl⟩⟩
def counterCreate : Declaration :=
  ⟨1, "Counter", "", "POST", counterSchema ++
    ";route create_v1{method:POST;table:Counter;version:1;format:application/json;body_limit:512;body value:Count,enabled:Bool}",
    0, 512, false, false, by decide, by decide, by decide, .inl rfl, by intro h; cases h⟩

/-- Negative decoded integers are represented, then rejected by executable code. -/
def count (maximum : Nat) : Validator Signed :=
  variant (flag false) (unsigned 0 maximum)
def magnitude : PureFunction Signed Number :=
  (PureTerm.cases (PureTerm.ref .zero) (PureTerm.ref .zero) (PureTerm.ref .zero)).toFunction

def counterContract (d : Declaration) (body query header : List String) : Contract Signed :=
  ⟨d, body, query, header, count 1000000,
    if query.isEmpty then flag true else count 1000000,
    if header.isEmpty then flag true else count 1000000⟩
def add1 := counterContract counter1 ["delta"] [] []
def add2 := counterContract counter2 ["delta"] [] []
def add3 := counterContract counter3 ["delta"] [] []
def add4 := counterContract counter4 ["delta"] [] []
def add5 := counterContract counter5 [] ["delta"] []
def add6 := counterContract counter6 [] [] ["delta"]
def add7 := counterContract counter7 ["delta"] [] []
def readCounter : Contract .unit :=
  ⟨counterRead, [], [], [], unitSchema, flag true, flag true⟩
def createCounter : Contract (.product Signed .boolean) :=
  ⟨counterCreate, ["value", "enabled"], [], [], record (count 1000000) booleanSchema,
    flag true, flag true⟩

/-- Full recursive schema from typed-wire.ral: field membership, UTF-8/byte
    bounds, signed integer bounds and Detail.capacity are executable checks. -/
abbrev DetailBody := Ty.product Bytes (.product Bytes (.product Signed Signed))
abbrev Detail := Ty.product (.list Bytes) DetailBody
def detailBody : Validator DetailBody :=
  let x := inputVar (a := DetailBody) .zero
  conjunction (record (text 128) (record (boundedBytes 128) (record (count 100) (count 100))))
    (le (invoke magnitude x.snd.snd.fst) (invoke magnitude x.snd.snd.snd))
def detail : Validator Detail := namedRecord ["label", "bytes", "used", "limit"] detailBody
def tagged (name : String) (schema : Validator a) : Validator (.product Bytes a) :=
  record (enumeration [name]) schema
abbrev Optional := Ty.sum (.product Bytes .unit) (.product Bytes Detail)
abbrev Outcome := Ty.sum (.product Bytes Detail) (.product Bytes Bytes)
abbrev Message := Ty.sum (.product Bytes .unit)
  (.sum (.product Bytes Detail) (.product Bytes Bytes))
def failure : Validator Bytes := enumeration ["Rejected", "Missing"]
def optional : Validator Optional := variant (tagged "None" unitSchema) (tagged "Some" detail)
def outcome : Validator Outcome := variant (tagged "Ok" detail) (tagged "Err" failure)
def message : Validator Message :=
  variant (tagged "Pending" unitSchema) (variant (tagged "Accepted" detail) (tagged "Failure" failure))
abbrev Command := Ty.product Detail (.product Outcome (.product Optional Message))
def command : Validator Command := record detail (record outcome (record optional message))
abbrev Document := Ty.product Detail (.product Optional (.product Outcome Message))
def document : Validator Document := record detail (record optional (record outcome message))
abbrev Row := Ty.product (.list Bytes) (.product Number Document)
def row : Validator Row := namedRecord ["id", "detail", "optional", "outcome", "message"]
  (record (unsigned 0 9223372036854775807) document)
def typedSchema : String :=
  "Documents{Count=Int[0,100];Label=Text[128];Payload=Bytes[128];Detail={label:Label,bytes:Payload,used:Count,limit:Count;invariant capacity:used<=limit};MaybeDetail=Option[Detail];Failure={Rejected,Missing};Outcome=Result[Detail,Failure];Message={Pending,Accepted(Detail),Failure(Failure)};fields={detail:Detail,optional:MaybeDetail,outcome:Outcome,message:Message};keyed replace(candidate:Detail,received:Outcome,update:MaybeDetail,status:Message){detail=match received{Ok(x)=>x,Err(_)=>candidate};optional=update;outcome=received;message=status}}"
def typedDeclaration (version format : Nat) (hv : 0 < version ∧ version ≤ 4294967295)
    (hf : format ≤ 4) : Declaration :=
  ⟨version, "Documents", "replace", "POST", typedSchema ++ ";route replace_v" ++
    toString version ++ "{method:POST;table:Documents;transition:replace;version:" ++
    toString version ++ ";format:" ++ essence format ++
    ";body_limit:2048;body candidate:Detail,received:Outcome,update:MaybeDetail,status:Message}",
    format, 2048, true, false, hv, by decide, hf, .inl rfl, by intro h; cases h⟩
def typed1 := typedDeclaration 1 0 (by decide) (by decide)
def typed2 := typedDeclaration 2 1 (by decide) (by decide)
def typed3 := typedDeclaration 3 3 (by decide) (by decide)
def typedContract (d : Declaration) : Contract Command :=
  ⟨d, ["candidate", "received", "update", "status"], [], [], command, flag true, flag true⟩
def replace1 := typedContract typed1
def replace2 := typedContract typed2
def replace3 := typedContract typed3
def typedCreate : Declaration :=
  ⟨1, "Documents", "", "POST", typedSchema ++
    ";route create_v1{method:POST;table:Documents;version:1;format:application/json;body_limit:2048;body detail:Detail,optional:MaybeDetail,outcome:Outcome,message:Message}",
    0, 2048, false, false, by decide, by decide, by decide, .inl rfl, by intro h; cases h⟩
def typedRead : Declaration :=
  ⟨1, "Documents", "", "GET", typedSchema ++
    ";route read_v1{method:GET;table:Documents;version:1;format:application/json;body_limit:65536}",
    0, 65536, false, false, by decide, by decide, by decide,
    .inr ⟨rfl, rfl, rfl, rfl⟩, by intro h; cases h⟩
def createDocument : Contract Document :=
  ⟨typedCreate, ["detail", "optional", "outcome", "message"], [], [], document,
    flag true, flag true⟩
def readDocument : Contract .unit :=
  ⟨typedRead, [], [], [], unitSchema, flag true, flag true⟩

/-- src/verify/tests.rs:911: exact query binding, not the counter's schema. -/
def move : Declaration :=
  ⟨1, "T", "move", "POST",
    "T{stock:Units=Int[0,10];keyed move(q:Units){require enough:row.stock>=q;set stock=row.stock-q}};route move_v1{method:POST;table:T;transition:move;version:1;format:application/json;body_limit:65536;query q:Units}",
    0, 65536, true, false, by decide, by decide, by decide, .inl rfl, by intro h; cases h⟩
def moveContract : Contract Signed := ⟨move, [], ["q"], [], count 10, count 10, flag true⟩
def routes : List Declaration := [counterCreate, counterRead, counter1, counter2, counter3,
  counter4, counter5, counter6, counter7, typedCreate, typedRead, typed1, typed2, typed3, move]
def selectionClient : PureFunction Route Selection :=
  calculationClient "domain.protocol.source-selection" (selectionCalculation routes)
def responseClient : PureFunction (Response Row) .boolean :=
  calculationClient "domain.protocol.typed-response" (responseSchema row)

end Source

/-- Decoder obligations retained until production compiler migration:
    * exact URL origin/path/query decomposition; canonical u32 version and i64 ID;
    * strict JSON/CBOR single-value decoding, rejecting trailing/duplicate/unknown
      envelope members, exact case-before-value order and payload presence;
    * canonical Base64, decimal/BigInt lexical rules, strict percent UTF-8,
      form/multipart parsing, no file parts, preservation of all duplicate fields;
    * source-declaration-order value slots, preserving every observed field name;
    * source-selected X-Ral header occurrences, with every selected duplicate
      retained; unrelated HTTP headers are ignored as in selected();
    * case-folded MIME essences/names and charset value (not boundary bytes),
      retaining every parameter/header occurrence; Accept grammar mapped exactly
      to thousandths, never filtering q=0 or accepting uppercase Q=;
    * decoded Base64-CBOR bytes are those of the raw body, not a second payload.
    None of these are asserted by an input Boolean. P0 checks decoded byte bounds,
    UTF-8, schema membership, recursive tags/bounds/invariants, route selection,
    MIME restrictions, negotiation and keyed envelopes. Host authority, TLS/DNS,
    transport, SQLite commit, row invariants after mutation and truthful lifecycle
    observations remain separate premises. -/
def decoderBoundary : String := "decoded ingress; faithful syntax decoder required; production compiler migration source cutover pending"

end Ral.DomainProtocol
