# Restricted API Language (RAL), implemented profile

This describes the integrated source/compiler/runtime surface, **not completion of every planned
construction**. Source programs compile to native HTTP/SQLite applications, not an AST interpreter
or mock database. Distinguish source declarations, closed CLI/runtime routes, and trusted Rust
helper APIs below. Executed evidence, failures and toolchain identities belong in
[VERIFICATION.md](VERIFICATION.md); a compiled descriptor or abstract theorem alone is not acceptance evidence.

## Scope and semantics

The accepted source includes nominal bounded Int, Decimal, BigInt, Text, Bytes, Bool, closed enums,
finite acyclic Option/Result, records and variants; pure first-order functions with contracts;
row-local and named bounded multi-row transitions; and closed declarations for routes, resources and
policies. Typed tables and routes use the existing recursive typed value representation for
supported finite values; multi-row transactions and clients retain narrower restrictions. Resources
select compiler-known native operations; they do not grant RAL arbitrary SQL, network access or FFI.
No recursive value types, raw SQL, user effects/callbacks, dynamic dispatch, arbitrary loops,
closures, floats, null, exceptions or implicit nominal conversion. A bounded declared transaction is
not a proof of arbitrary multi-row invariants. See the explicit composition and authority limits
below.

Integer literals may adopt a nominal Int type; Int arithmetic combines compatible nominal types, and
every evaluated intermediate must fit i64 even where its value temporarily exceeds the nominal
refinement. Multiplication needs a literal constant operand in the ordinary Int profile. Decimal raw
scaled units and signed-magnitude BigInt have their own explicit operations and proof bounds below;
neither is an implicit Int conversion. Bool/enum arithmetic and numeric ordering on enums are
rejected. Compatible scalar equality, short-circuit Boolean operators and branch-sensitive
`if`/exhaustive `match` are supported; sums have no general equality, ordering or arithmetic. Pure
calls form an acyclic graph. Without `require`, a pure function is total on its declared parameter
domain; with `require`, body/result/`ensure` are proved only under the checked, satisfiable
precondition, and callers must prove it.

A table invariant is a named Boolean expression over `row.FIELD`; it must be machine-safe for EVERY
row satisfying field type ranges (do not use the invariant itself to prove its own evaluation safe).
A transition has typed parameters, sequential named `require` predicates, optional named Boolean
`ensure` postconditions, and simultaneous `set` assignments. It reads immutable old `row` values;
absent assignments preserve their field. Guards execute in source order. `ensure` follows all guards
and precedes every `set`; it refers to old `row.FIELD` and new `after.row.FIELD`, including
unchanged fields. Named transactions likewise refer to old `ALIAS.FIELD` and new
`after.ALIAS.FIELD` for each participant. `after` is only a postcondition reference, not a
globally reserved keyword; parameters or participants named `after` cannot shadow it in an ensured
operation. A postcondition is a proof obligation, not a runtime guard or an assumption. Prove every
evaluated operation/call range under old row invariants, input ranges and preceding guards, with
branch-sensitive conditions for if, match, && and ||. Prove all
new field ranges, every invariant, and each postcondition under all guards. Reject duplicate
declarations/fields/parameters/guards/invariants/assignments, invalid identifiers, unknown members,
nonexhaustive/duplicate match arms, recursive calls, unsupported arithmetic and unproved
obligations. Reject vacuous table domains and transition guards (SMT satisfiability checks). No
emitted native code before verification succeeds.

Verification uses installed Z3 with explicit Boolean/enum encodings: QF_LIA for the original linear
scalar fragment, `ALL` when Text/Bytes string constraints or nonlinear Decimal support are present.
BigInt uses mathematical Int terms with proved declared bit bounds; proof obligations do not
establish native library refinement. UNSAT of each negated obligation admits it; SAT, UNKNOWN,
timeout, missing solver, malformed output or process failure do not. Solver inputs/outputs are
retained; VC generator, Z3, rustc, generated code, runtime, SQLite, adapters and boundary decoding
remain trusted. Abstract Lean models and restricted core-profile lowering validation are NOT a
source-to-native refinement certificate. Native runtime range/invariant checks are defense in depth.

Memory: ordinary scalar language values use i64/bool; finite sums and records are generated native
enums/structs with recursively typed payloads. Fixed-width BigInt has bounded native limbs;
Text/Bytes wrappers borrow validated backing bytes. This does **not** imply zero heap allocation in
HTTP/SQLite, CLI collections, owned streams, request/response buffers, runtime libraries or OS
internals. No user escape hatch or AST evaluator is emitted.

## Concrete grammar

```text
type Quantity = Int[0, 1000000];
enum Status { Open, Closed }
fn remaining(x: Quantity, y: Quantity) -> Quantity {
  if x >= y { x - y } else { 0 }
}
table Inventory {
  stock: Quantity;
  reserved: Quantity;
  total: Quantity;
  status: Status;
  invariant conservation: row.stock + row.reserved == row.total;
  transition reserve(q: Quantity) {
    require positive: q > 0;
    require open: row.status == Status.Open;
    require enough: row.stock >= q;
    ensure debited: after.row.stock == row.stock - q;
    set stock = row.stock - q;
    set reserved = row.reserved + q;
  }
}
```

`//` comments. Identifier `[A-Za-z_][A-Za-z0-9_]*`, language keywords cannot be declaration names.
Case-sensitive identifiers; table/field names that collide under SQLite ASCII case folding are
rejected. `id` is the implicit nonnegative i64 row key, cannot be a declared field. User names are
never inserted into Rust identifiers: generated symbols are indexed. SQL identifiers are quoted and
only parser-validated identifiers are allowed.

Expressions: signed decimal i64 and Bool literals; parameters, `row.field` and named multi-row
participant fields; nominal enum/sum/variant constructors; pure calls; record construction and
projection; parentheses; unary `-`/`!`; binary `*`, `+`, `-`, comparisons, equality, `&&`, `||` with
conventional precedence; `if CONDITION { EXPR } else { EXPR }`; exhaustive `match` without wildcard;
`convert[T]`, `narrow[T]`, `decimal[T]`, `big[T]`, `rescale[T]`, `round[T]`, `multiply[T]`,
`divide[T]`, `text[T]`, `bytes[T]`, `length[T]`. Intrinsics with explicit type arguments are
distinguished from ordinary declared function calls, including forward calls. Valid types depend on
the surface: typed table transitions and relational queries/batches admit finite typed row fields,
while named multi-row scalar callbacks retain their scalar-only ABI. Int range endpoints may include
i64::MIN; overflow is diagnosed.

### Pure Option/Result

```text
type Units = Int[0, 1000];
enum Failure { Empty, Insufficient }
type Requested = Option[Units];
type ReservationResult = Result[Units, Failure];
fn request(q: Units) -> Requested {
  if q > 0 { Requested.Some(q) } else { Requested.None }
}
fn remaining(result: ReservationResult, previous: Units) -> Units {
  match result {
    ReservationResult.Ok(stock) => stock,
    ReservationResult.Err(reason) => previous
  }
}
```

`Option` and `Result` are nominal type constructors with finite, acyclic payloads; named variants
and records may contain them recursively through other acyclic value declarations. Recursive shapes
and nested Secret/collection resources are rejected. The typed table/route ABI validates each nested
case and payload on ingress and persists typed values through SQLite; multi-row/client boundaries
retain their restricted ABI. Sums can also be constructed, matched and passed through pure function
arguments/results.

Option cases are `None`/`Some(EXPR)`; Result cases are `Ok(EXPR)`/`Err(EXPR)`. Every payload is
type-checked and its range proved on its evaluated path. Match requires each actual case exactly
once with an arm-local binder for payload cases and none for empty cases. There is no unchecked
unwrap or implicit payload conversion. Mandatory-result provenance follows Result-bearing parameters
and freshly constructed outcomes through finite acyclic pure calls, record construction/projection
and selected sum payloads. Matching the actual Result discharges its origin; a callee that only
forwards it transfers the obligation to its output. Returning or storing the containing value
preserves it; projecting another field, matching another arm or a short-circuit-only use does not.
All eager arguments are evaluated; ordered guards discharge only on paths that continue
successfully, and absent payload cases impose no fictitious obligation. This is **not** linear
ownership of duplicate aliases, proof that business errors receive desirable treatment, or a general
effect/transaction refinement.

Native finite sums and records are typed Rust enums/structs with nominal field/payload types;
ingress uses strict recursive `TypedValue` tags, record fields and payload shapes. Rust match
evaluates its scrutinee once and executes only the selected arm. SMT represents nested cases by
separate symbolic tag/payload terms, guards payload bounds by the selected tag and recursively
checks record invariants. The older scalar pair encoding remains only a restricted CLI/profile case;
no general compiler/runtime/SQLite refinement follows from this representation.

`proofs/Outcomes.lean` checks the abstract encoding/decoding and branch-selection model, including
malformed tags, payload validity, canonical None and Bool interpretation. It does **not** prove
parser/typechecker/SMT/native refinement or mandatory handling of every business failure. Executed
evidence and the real reservation example are linked from README.

### Pure records, variants, contracts and bounded literals

`record Command { id: OrderId; amount: Units; invariant positive: value.amount > 0; }` is a nominal
acyclic value; `Command { id: x, amount: y }` supplies each field once and proves field bounds and
invariants, and `command.amount` projects it. Record invariants over `value.FIELD` must be safe over
the full field domain and satisfiable; they cannot call pure functions or construct records.
`variant Decision { Accepted(Units), Closed }` has nominal, exhaustive cases, and payloads may
themselves be finite records/sums. Ordinary scalar and typed table routes have distinct backend
profiles; acceptance of one does not widen unsupported resource boundaries.

`fn f(x: Units) -> Units { require positive: x > 0; ensure nonzero: result > 0; x }` proves ordered
precondition safety/satisfiability, body safety/range under the precondition and postcondition over
the result. Callers discharge callee preconditions. For transition and transaction postconditions,
see [`examples/ensured-transfer.ral`](examples/ensured-transfer.ral); its ordinary check and optional
typed VC export use the same proofs and leave native transition behavior unchanged.
`convert[Wide](x)` admits a nominal Int domain that fits the destination; `narrow[Small](x)`
proves each actual expression fits; neither silently changes representation. `type Money = Decimal[2, -10000, 10000];` bounds **scaled i64 units**, scale
0..18. `decimal[Money](12.34)` is exact; `rescale` proves exact downscale or safe upscale, `round`
is explicitly half-away-from-zero toward a coarser scale, and `multiply`/`divide` require explicit
target decimal type, safe i128 intermediates and exact division (including nonzero divisor). No
implicit mixed Int/Decimal arithmetic or decimal HTTP ingress.

`type Wide = BigInt[192]; big[Wide]("18446744073709551616")` uses a bounded signed-magnitude native
limb array, 1..8192 bits; checked unary negation, add/subtract and multiplication by a literal
signed-i64 constant must remain within its declared bit domain. It is not unbounded
arbitrary-precision HTTP/DB data. `type Label = Text[16]; type Raw = Bytes[16];` caps byte lengths
at 4096; `text[Label]("🙂")` decodes UTF-8 source and `bytes[Raw]("00ff")` parses hex.
`length[Count](value)` proves the target nominal Int range. Equality is bytewise with no Unicode
normalization; only literals construct these pure borrowed wrappers, not untrusted runtime input.

### Keyed transitions

`keyed transition NAME(PARAMS) { ... }` uses the same guards, simultaneous assignments, type rules
and SMT obligations as `transition`. `keyed` is reserved. The modifier selects a closed runtime
operation: the source body cannot read/write the ledger, choose transaction boundaries, or publish
an acknowledgement. Ordinary and keyed transitions may coexist.

An unversioned keyed HTTP request is exactly `{"key":"operation-17","args":{"delta":5}}`; a fenced
transition wraps its own lease and operation arguments, and a declared versioned route adds its
fixed route/schema identity. Decoded key length is 1–128 UTF-8 bytes. Duplicate/extra/missing
envelope or argument fields are rejected. Legacy single-row identity is `(table name, numeric row
ID, transition name, decoded parameter vector)`, not raw JSON; case-sensitive keys are global to one
database, shared with multi-row keyed operations.

Within one `BEGIN IMMEDIATE` transaction, validate schema; **protected** tables (owner, tenant or
policy) authorize the CURRENT row before key lookup; public unowned/unprotected tables may look up
the key before reading the row. Restored-history generation must match before ledger access. Key
lookup precedes business guards:
- Existing key, equal identity: return the stored historical response without executing the body or
  changing application state.
- Existing key, different identity: `409 key_conflict`, no mutation.
- Missing key: execute the ordinary checked transition, then insert identity and response into the
  ledger; commit both together.
- Rejection or transaction abort: neither row change nor new ledger entry becomes visible. Rejected
  requests do not consume keys.

Fixed-width big-endian signed-i64 parameter encoding is injective for a decoded scalar vector, not a
hash. Bool and enum slots use the callback scalar representation. Parameter order, nominal meaning
and enum ordinals must remain stable in a deployed key namespace. Versioned routes bind nominal
schema separately; the migration feature offers restricted operator migration but old ledgers lack
enough nominal metadata to prove all cross-version interpretations. No automatic ledger expiry is
provided.

`ral_internal_operations` is the SQLite table that holds the keyed-transition replay ledger. Its
name is reserved, case-insensitively, even in programs without keyed transitions. Keyed
applications create it as the canonical `WITHOUT ROWID` ledger. `init` refuses incompatible/partial
schemas and never silently adds keyed support; migration is explicit and constrained by the
migration feature's old-layout/identity provenance. Connections use `synchronous=FULL`.

The guarantee is **at most one committed fresh application per key in one persistent, correctly
fenced history**, not delivery or eventual success. A lost response after commit can be recovered by
resubmitting exactly the same authorized key/identity; a new key denotes a new operation. Ordinary
transitions are non-deduplicated. This assumes SQLite isolation/durability and no external SQL
mutation or ledger deletion. Backup rollback without trusted externally distributed generation,
inconsistent migration of nominal meaning, and power-loss durability are not covered by the abstract
proof.

`proofs/Keyed.lean` proves properties of abstract atomic semantics, including the trace count of
fresh applications, retained history, replay and conflict. Atomic publication and persistent
recovery are model premises, not a proved implementation of SQLite. The compiler, lowering,
parameter encoding, runtime and DB remain trusted; native smoke checks exercise their integration
but do not establish a refinement theorem.

### Owned tables and authentication

Optional table-body declaration `owned by FIELD;` binds access to one ordinary field. The field must
exist and have a nominal Int range whose lower bound is nonnegative; Bool, enum, negative-domain and
duplicate ownership declarations are rejected. `owned` and `by` are reserved. Every `set` targeting
the owner is rejected, including identity assignments. Lowering records the field index; runtime
validates it, rejects changed-owner callback output and excludes the owner column from updates.

Any program with an owned/tenant/policy table or protected client/store/work/coordinator surface
requires `RAL_AUTH_FILE` on protected `serve`/`call` operations. A regular file of at most 65536
bytes (no Unix group/other bits) contains nonempty strict JSON credentials with unique tokens and
nonnegative subjects. Legacy entry `{"token":"...","subject":1}` remains accepted; optionally
`tenant`, `role`, `expires` define a scoped operator credential (tenant required for the
extensions). Tokens have 32–256 printable non-whitespace ASCII bytes and must be unpredictable.
Missing/unknown/duplicate fields and malformed credentials fail closed without echoing secrets.
Protected HTTP requests require exactly one `Authorization: Bearer TOKEN`; forwarded owner headers
are not identity. CLI obtains the bearer from `RAL_AUTH_TOKEN`. Programs with no protected surfaces
retain unauthenticated application routes.

Operator credentials are loaded on process start; file edits require server restart, while DB
revocation/rotation and session/capability expiry are checked inside protected transactions. The
credential comparator covers all configured entries using a fixed-width backend comparison; this is
**not** whole-service timing resistance. The built-in identity routes support scoped
sessions/challenges/capabilities and transaction-time revocation, but no remote issuer, TLS server
or guarantee of instantaneous revocation after transaction authorization.

Protected create checks the proposed owner/tenant and policy against the live principal; if the ID
already exists, the current row is authorized before a conflict is reported. Reads,
ordinary/keyed/fenced transitions authorize current row in the transaction. Missing/invalid bearer
gives 401; denied owner/tenant/role gives 403 without historical result. Denials cannot consume keys
or mutate rows. Historical replay bypasses business guards but **never** current-row authorization.
`init DB` remains a trusted operator action; direct filesystem/SQLite access is outside application
isolation.

`proofs/OwnedKeyed.lean` imports the keyed model and proves existing-row authorization/replay
composition, conditional owner preservation, and a negative witness for replay-first dispatch.
Authentication establishes the subject as a premise; accepted transitions preserve owners as a
premise. Create/missing-row semantics and native implementation refinement are not proved by that
model. `proofs/check_owned.py` retains both proof sources, toolchain identity, compiler hash and
checked axiom reports; native acceptance is separate.

### Bounded collections and CLI operations

`collection Add: Seq[Item, 4] = add(3);` names a closed native operation on a nominal bounded-Int
element type; `Set[Item, MAX]` and `Map[Key, Value, MAX]` likewise permit at most 4096 elements,
with unique canonical sorted keys. Supported operations are `add(X)`/map `add(K,V)`, `remove(X)`,
`find(X)`, `filter(X)` (key/element equality), `sort(asc)` or `sort(desc)` on sequences, `group` on
sequences, `join` on maps and `fold` (checked i64 sum). `join` is an inner join over unique map keys
and produces at most `MAX` triples. Results are CLI JSON, not RAL values usable inside pure
functions or HTTP/SQLite fields. `BINARY collect NAME JSON_ARRAY [JSON_RIGHT_MAP]` parses strictly
bounded arrays with nominal range checks; duplicates in sets/maps, wrong types, overflow and
oversize inputs fail. This closed syntax cannot supply a user callback; all traversals have a
declared maximum length.
Pure values admit `type Values = Seq[Item, 5]; fn Sorted(xs: Values) -> Values { sort_asc(remove(xs,
2)) }`. `items[Type](...)` constructs bounded nominal `Seq`/`Set`/`Map`, with Map entries `(key,
value)`; scalar arguments may supply elements, keys and lookup operands. `find[OptionType]` returns
a typed Option; `fold[NominalInt]` checks each intermediate sum, not just its final range.
`group[MapType]` yields sorted key/count entries; `join[SeqType]` inner-joins Maps to a sequence
whose element is a record with exactly `key`, `left`, `right` nominal fields. Pure collection
parameters/results move by value without implicit vector cloning; duplicate uses along one execution
path are rejected. Static bounds conservatively reject an add on a possibly full Seq/Set/Map, an
undersized join/group result or a group count range that may be exceeded. Concrete known
constructors keep exact cardinalities, keys and fold sums; Set/Map constructor uniqueness and scalar
argument ranges require proofs on all valid inputs. Conditional branches merge conservative upper
bounds.
For content-dependent scalar proofs, the checker additionally unrolls up to 32 native-order guarded
slots per symbolic collection parameter, constrains its length and every occupied nominal key/value,
and requires strictly increasing occupied Set/Map keys. Native-aligned find selects the first
occupied matching element or map value; fold sums occupied values in order and discharges a separate
nominal/i64 proof obligation for every prefix. Constructors, conditional branches, pure acyclic
calls, equality filter/remove, bounded add and small sorting can feed later find/fold and source
require/ensure claims; symbolic constructors requiring sort and Seq sorts beyond eight entries
remain outside the content proof profile. Larger or unsupported operations retain the existing
bounded native profile, but attempts to use their opaque output in dependent find/fold proofs fail
closed instead of substituting one sampled input or trusting an unproved range. The global source
capacity stays 1..4096; SMT content expansion is deliberately narrower and solver timeouts remain
proof failures. `examples/collection-content.ral` and `collection_content_smoke.py` specify native
distinct-value and negative regression scenarios; their presence does not itself establish that they
have run.
No collection wire ABI for HTTP/SQLite, nested sum/record collection payload, arbitrary
predicate/iteration, general resource ownership, complete bounded-collection composition or
source-to-native/compiler/SQLite refinement is claimed. `BINARY evaluate NAME` remains a
zero-argument native entry and can call parameterized pure functions whose source call sites
discharge their contracts.

`stream Bulk[4096] { borrow transfer as view; release view; move transfer to worker; finish worker;
}` defines a closed affine protocol; `stream Bulk[4096];` abbreviates move/finish. The grammar also
permits `cancel worker;` or `close transfer;` as terminal alternatives, with capacity 1..65536. The
checker rejects borrow escape, double close and use-after-move **inside this syntax**, not across
arbitrary functions/resources. `BINARY transfer Bulk INPUT NEW_OUTPUT [CANCEL_AFTER_ACCEPTED_BYTES]`
transfers two opened files to a worker; existing output is refused. The writer counts bytes actually
accepted and drains partial writes before further reads; errors/cancellation leave partial output
and report counts. `OwnedTransfer<R,W>` is a separate non-Clone Rust owner; blocking syscalls cannot
promise immediate cancellation. Heap/copy evidence requires measurements, not syntax alone.
`spawn_with_scope` moves both I/O owners and the one buffer into a worker with a separately
transferred deadline/cancellation scope; dropping its handle cancels and joins, so a blocking
adapter must unblock or impose an I/O timeout. Native transfer drops the original request scope
after moving ownership; output is complete only after drained EOF and successful flush. The native
measurement harness reports address preservation across ownership transfer, allocation count,
live-heap peak and process RSS for 64 KiB and 16 MiB inputs. Address preservation is a narrower
observed ownership-copy check, not proof of zero kernel/internal copies; external network receipt
and durable restart of a live handle are not promised.
`BINARY transfer-stdout STREAM INPUT` drives the same source-checked stream plan through an owned
stdout writer; closing a reader's pipe mid-transfer is a native disconnect scenario. The worker
reports accepted bytes and incomplete completion on `BrokenPipe`, not an HTTP peer-delivery
guarantee. `stream_measure.py` exercises normal transfer, accepted-byte cancellation and this
disconnect against a generated binary.

`ral_runtime::stream::OwnedChunks<R>` and `response_stream` are trusted Rust producer/HTTP adapter
facilities; they do not make `stream` a first-class RAL route value. A versioned `route ... stream;`
sends a scalar JSON row after its DB transaction, not a transferable bounded-collection file or a
database cursor. The native adapter owns bounded chunks, enforces a retained response deadline and
uses backpressure/cancellation checks, but network peer receipt, disconnect timing and arbitrary
source-level resource borrowing are not proved.

### Versioned HTTP protocols

`route Name { method: POST; table: Inventory; transition: reserve; version: 2; format: json;
body_limit: 512; query q: Quantity; header token: Quantity; }` binds an existing checked
create/read/transition at `/v2/Table/ID[/transition]`. `transition:` is omitted for create/GET. A
query field or one `X-Ral-FIELD` header replaces the matching body field, not the authenticated
principal. Admitted typed records/sums pass through the typed protocol decoder; scalar routes retain
their existing representation. Closed formats are `json`, `cbor`, `base64_cbor`, `form` and bounded
text-only `multipart`; GET is JSON only. Strict decoding rejects duplicate/extra fields, incomplete
input, invalid encoding and oversize bodies (global 65536 bytes, route-specific cap). `stream;` is
permitted only on JSON GET and streams an already-read row, not a file upload or cursor. Response
format and `Accept` negotiation remain runtime protocol decisions.

Versioned keyed identity binds route version, name, transition and declared schema, using decoded
canonical values rather than transport spelling; legacy unversioned identities remain distinct.
Typed-wire native scenarios exercise record/variant request decoding and stored historical replay.
This is not arbitrary network handling or multipart file support. Framing, socket deadlines,
disconnects and native parser refinement remain adapter-level obligations.

### Relational catalog and bounded database operations

Inside `table`, `version N;`, `unique(field, ...);`, `index(field, ...);`, `foreign(field, ...)
references Other(key, ...);` compile to a complete `relational::Catalog`, canonical SQLite
indexes/FKs and one consistent database schema version. Foreign keys target a declared exact unique
key or `id`; named non-ID keys must have the same source nominal type. They do **not** provide
source-language generic queries or an arbitrary SQL escape. Closed `/query` selects
table/filter/project/order/limit (1..100), optional declared-FK join, checked count/sum and snapshot
cursor (at most 1000 materialized rows, 8 MiB selected JSON, 100 active snapshots); a continuation
rechecks live authority, row provenance and restored generation before disclosure. `/batch` runs
1..100 closed typed `get`, `exists`, `create`, `create_if_absent`, `upsert`, `replace`, `patch`,
`delete`, `conditional`, `increment`, `cas`, `versioned` operations in one SQLite transaction. Batch
mutation validates row-local invariants and immutable owner/tenant; increment/version require an Int
field, sum requires Int or implicit `id`. **There is no proof of a cross-row theorem for arbitrary
batches**. It cannot mutate fenced tables without their coordinator protocol.
Batch operations remain **sequential in request order**: each step reads the state left by previous
steps, and SQLite checks UNIQUE on each mutation (so a direct two-step swap may fail). Deferred NO
ACTION foreign keys are checked against the final state before commit; this does not make `/batch` a
simultaneous transition.

Source-declared `query product_by_code on Products { filter code; project (id, code, stock); order
(id); limit 1; cardinality optional; }` emits a fixed descriptor. `POST /queries/product_by_code`
takes only `{"args":{"code":"Blue"}}` (or `cursor` for `many`); filter values are type-checked and
parameterized, while identifiers, join, projection and ordering cannot be supplied by clients.
`many` returns bounded `rows`/snapshot `cursor` and may declare checked `aggregate count;` or
`aggregate sum projected_field;`; `optional` and `one` return `{"value":row|null}` (missing `one` is
404, multiple matches 409). Source queries follow declared FK joins and use implicit `(root id,
joined id)` tie breaks. Snapshot continuation rechecks current protected source rows and generation.
The restricted core-profile lowering checker rejects query declarations rather than attributing an
unproved relational refinement to them.

Query and batch decode finite typed row fields using the same canonical JSON and SQLite value codecs
as typed routes: bounded text, bytes, decimal, bigint, record and sum fields retain their declared
wire and storage representations. Equality filters/CAS use schema-checked values, and snapshot
projections preserve typed JSON; no BLOB is reinterpreted as an integer. Ordering supports implicit
`id` and declared Int/Bool/enum/decimal fields only; unsupported typed orderings are rejected at
source admission and dynamic query input. Snapshots remain frozen across public-row mutations, but
live principal, owner, tenant, policy and history checks precede disclosure of protected frozen
results. Request bodies have a 64 KiB cap; large snapshots fail rather than spilling unbounded rows.
`python3 typed_relational_smoke.py --compiler target/debug/ralc --out NEW_DIRECTORY` exercises the
generated HTTP/CLI/SQLite path, retaining command/result receipts and database state while removing
temporary credentials. Named multi-row participants, schema evolution/backfill of typed fields,
arbitrary predicate ASTs, cross-row invariants for arbitrary `/batch` sequences and native
source-to-SQLite refinement remain outside this contract.

### Named multi-row, keyed, inbox and outbox effects

`[keyed] transaction transfer(from: Account, to: Account)(amount: Units) { require funds:
from.balance >= amount; preserve total: from.balance + to.balance; set from.balance = from.balance -
amount; set to.balance = to.balance + amount; }` has at least two participants, typed scalar
parameters, ordered guards and simultaneous updates. The compiler proves each participating row's
invariant and `preserve` equality before/after this named operation; aliases cannot name the same
physical `(table, id)` at runtime. `POST /transactions/transfer` accepts the declared `rows` and
`args` maps, mandatory `key` only for keyed form and optional closed `inbox`/`outbox`. Participant
rows are authorized before replay lookup. A keyed receipt binds participant IDs, arguments and event
identities in the shared key namespace, returning immutable history on matching replay and conflict
on changed meaning. Inbox deduplicates local effects; outbox publication commits with rows but
external delivery is separate. Status lookup also requires current target identity and
authorization. SQLite `BEGIN IMMEDIATE` orders participant reads; confirmed busy abort may retry a
whole attempt, whereas failed rollback/commit reports uncertain outcome without replay. Savepoint
helpers are trusted Rust APIs, not arbitrary RAL syntax. Fenced tables cannot participate in these
transactions.
For a named multi-row transition, changed declared UNIQUE keys are evaluated against the
**simultaneous final rows**: the runtime removes just the participating rows whose unique keys
change, inserts their complete validated final rows under the same `BEGIN IMMEDIATE`, then checks
the final declared foreign keys before receipts/audit and commit. Conflicts with unchanged
participants or nonparticipants still fail and roll back. Ordinary participants without changed
unique keys keep the direct UPDATE path. This native SQLite mechanism is not a proof of
compiler-to-runtime refinement.

Outbox publication records an immutable producer `(subject,tenant)` and all ordered source
`(table,id)` participants in the same commit as state, inbox, keyed receipt and audit. `from_outbox`
must revalidate the **current** producer and write authority for every source row before disclosing
payload, enqueuing or marking delivered, inside the same SQLite attempt; target authority alone
cannot consume a guessed event. Anonymous public producers use a reserved `(-1,-1)` identity only
when every source table is unprotected. Existing legacy outbox events do not carry reconstructible
authority: `BINARY migrate-outbox DB` accepts only an **empty** exact legacy outbox for programs
without table evolution; a declared table migration performs the same empty-legacy check at final
cutover. Existing events bearing the new immutable provenance remain intact across a declared table
migration. Neither this provenance nor an event ID proves downstream delivery exactly once.

### Authentication and limited authority

`owned by FIELD;`, `tenant by FIELD;` and `permit read|write role N [when FIELD = INTEGER];` attach
immutable nonnegative Int owner/tenant and disjunctive row policies. A policy-only table is
protected; tenant-only requires an explicit permit. Runtime authenticates bearer principals against
operator credentials or DB-backed scoped credentials, sessions and narrowed capabilities; it
rechecks authorization on the **current row inside the transaction before ledger/history
disclosure**, including retries and snapshot continuation. When policies exist, there is no implicit
owner-role grant; original owner-only role-0 access remains.
Identity/challenge/session/rotation/revoke and capability endpoints are fixed `/ral/...` runtime
operations, not source-language session constructors. Operator `RAL_AUTH_FILE`/`RAL_SECRET_FILE`,
active-process reload, credential expiry/rotation, issuer/revocation chain and trusted crypto
backends are authority assumptions; source cannot manufacture a `Principal`, choose a runtime secret
name or delegate arbitrary URLs. Credential issuance deliberately emits a token only to its
recipient; ordinary telemetry must never expose it. Revocation/expiry is checked at a transaction
authentication point, not continuously until network delivery. No whole-service constant-time or
native security refinement claim follows from a fixed-time comparison.

`type Key = Secret[64];` is an opaque bounded classification, not a `TypedValue`,
wire/table/record/ordinary-function value. `crypto tag(message: Message) -> Mac { permit write role
1; mac(secret(Key, mac_key), message) }` declares a native entry with a closed typed crypto
expression and nonempty role policy. Named key bytes come **only** from operator `RAL_SECRET_FILE`;
names and bounds are source literals, not caller-chosen key material. Public `Bytes` input is
classified nonsecret by the source contract; `open` always produces Secret (authentication does not
declassify plaintext). Secret output may only be consumed by checked `sha256` (explicit digest
declassification), `seal` (produces ciphertext), `secret_equal`, `password_hash` or
`password_verify`; direct output, nested records/sums, plain functions, DB, HTTP, JSON and format
conversion are rejected. Source operations include OS CSPRNG (opaque result), SHA-256, HMAC-SHA256,
Ed25519 sign/verify, AES-256-GCM seal/open, PBKDF2-HMAC-SHA256 salt+digest and constant-time backend
equality for equal-length Secret. Verification is a bounded static type/effect and information-flow
check, **not** an SMT/Lean crypto correctness or native refinement proof.

Cryptographic **key operands** (`mac`, `sign`, `seal`, `open`, `verify_mac`) must be syntactic
operator-provisioned `secret(Type, literal_name)` references; an `open` plaintext or random Secret
is classified data and cannot silently become a key. This constrains source provenance, not the
operator's responsibility for entropy, algorithm-purpose separation or rotation.

`APP crypto DB NAME` accepts only little-endian u32 length-prefixed public inputs from stdin (at
most three and at most 4096 bytes each) and publishes only lowercase hex public bytes or
`true`/`false` to stdout. The same generated closures are reachable on `POST /@crypto/NAME` only for
source-declared names: `Content-Type: application/json`, exactly the declared field names with
canonical base64 public Bytes, bounded JSON/body/field sizes, and `{"result": <base64 Bytes or JSON
Bool>}`. No Secret wire value or key name/value is returned. Both entry points recheck `crypto/NAME`
+ `write` + declared role and live tenant/credential/session/delegation/revocation inside the SQLite
transaction before history-generation inspection (`RAL_HISTORY_GENERATION` for CLI,
`X-RAL-Generation` for HTTP) and before key use; HTTP additionally checks RequestScope before work
and result publication. Sensitive material does not enter command arguments; operator credentials
come from protected `RAL_AUTH_FILE`/`RAL_AUTH_TOKEN` (CLI) or bearer header (HTTP), and operator
keys from `RAL_SECRET_FILE`. Invalid ciphertext and AEAD authentication failures are distinct closed
errors; malformed MAC/signature verification yields `false`. Random AES-GCM nonces rely on ring/OS
RNG and a bounded-use collision assumption rather than a persisted unique nonce counter; key
rotation/use limits are operator responsibilities. This direct native CLI/HTTP entry is not
arbitrary crypto composition in ordinary source functions or a password-authentication flow. Current
abstract semantics and restricted lowering validation explicitly reject crypto instead of proving
this module or its Rust/SQLite refinement.

Fixed-width bearer comparison and equal-length secret comparison use RustCrypto
`subtle::ConstantTimeEq` (v2.6) instead of ring's deprecated internal comparator;
HMAC/signature/AEAD/PBKDF2 still use ring's supported APIs. The constant-time claim covers only
those comparison calls, not credential parsing, loop cardinality, storage or HTTP timing. Operator
secret values have no ordinary Debug/Display/Serialize conversion; invalid secret configuration
produces a fixed public error and zeroizes fully parsed values on semantic rejection (serde's
partial parse allocations are not covered). These remain trusted-runtime adapters: no first-class
`Secret` or cryptographic effects in the RAL source language, and therefore the planned source-level
secret and cryptography constructions are not complete.

### Durable queues and jobs

`queue Incoming { message: Units; version 1; attempts 3; effect Inventory.reserve; }` and `job
Fulfillment { checkpoint: Units; attempts 3; period_ms 60000; effect Inventory.reserve; }` name a
**single compiler-checked ordinary transition** with one parameter of the same nominal scalar type.
Optional one-shot `compensate Inventory.undo;` cannot coexist with periodic jobs. Fixed
`/_work/NAME/OP` routes offer enqueue/claim/renew/ack/nack/status/from_outbox for queues and
schedule/claim/heartbeat/checkpoint/finish/stop/cancel/status/request_compensation/compensate for
jobs. Queue and job creator `(tenant,subject)`, history, bounded attempts and lease tokens persist
in SQLite. Claim searches only the current creator's scope; keyed order uses durable enqueue
ordinals rather than client-selected IDs or due times. Acknowledgement couples live creator and
target authorization, inbox receipt, checked row effect, mandatory audit where declared, and durable
work state in one write transaction; expired/stale leases fail, unsuccessful effects roll back.
`from_outbox` additionally verifies immutable source producer and authorization of **all current
source rows** before reading an event, then acknowledges source delivery in the same local
transaction as exact enqueue/duplicate recognition. The source outbox schema change requires an
explicit provenance-preserving migration, never assigning guessed old rows a producer. Compensation
is a separately checked new effect, not universal reversal. On SQLite backup restore into a
different history, queue leases become ready and job leases become ready/compensating or cancelled,
old tokens and old-generation claims lose authority, and copied inbox/outbox receipts remain; this
does not deduplicate effects in an external timeline after the backup or safely run the old history
concurrently. Scheduled due times and persisted lease expiries use trusted Unix wall time; durations
are measured monotonically inside a request and renewal cannot shorten an existing lease. Eventual
completion requires fair authorized workers, forward wall time, available durable SQLite, bounded
crashes relative to attempts, satisfiable guards and no concurrent old-history workers; wall-clock
jumps, power-loss durability and external delivery remain outside a safety/refinement theorem.
Composite typed values require a compiled typed transition/effect ABI and are rejected rather than
silently coerced to an i64 scalar.

`APP work DB NAME --once` performs exactly one generated, source-declared queue acknowledgement or
job completion/compensation using the same transactional route implementation, then returns a
committed result or `{"state":"idle"}`. It does not execute arbitrary user code or external network
effects. Claim and finalization are separate transactions; a crash between them leaves a reclaimable
lease, and a failed/unknown finalization is surfaced without an automatic retry. Operators must
invoke again for future work, within the bounded attempt and trusted-clock assumptions above.

### Scoped HTTP client declarations

`client Catalog { host: api.example; port: 443; timeout: 5000; tls: true; path: /items; method: GET;
ready: /health; request { } response { count: Quantity; } permit role 0; }` fixes an origin, method,
typed JSON field schema and explicit caller roles. `GET` forbids a body; timeout is 1..30000 ms.
Trusted operator `RAL_HTTP_APPROVED_IPS` pins network addresses and live named-resource
authorization is required for `/@client/NAME`; request data cannot choose a destination.
`RequestScope` owns absolute monotonic deadline/cancellation/correlation and child scopes may only
shorten the deadline. Maintained reqwest checks TLS identity, disables redirects/proxies, bounds
response bytes and dependency concurrency/waiters, and classifies uncertain remote outcomes; POST is
not automatically repeated. Optional `ready: /health;` declares a safe HEAD endpoint at the *same
pinned origin*. A declared client without it causes `/_ready` to fail closed; each probe inherits
the request deadline and permits at most one bounded attempt. HEAD 2xx checks the declared
dependency's health contract, not business-effect atomicity. Scope and streaming producer remain
runtime Rust, not first-class RAL effects or proved cancellation semantics; blocking SQLite and
transport calls are not instantaneously preempted.

The separate constrained source `crypto` declaration above has a native CLI
entry only, not a general effectful function or HTTP route.

### Bounded storage, cache and quotas

`object_store Assets(32768, 65536) { permit read role 0; permit write role 0; }` declares a checked
named store with per-object maximum 1..65536 bytes, per-(tenant, subject) quota and mandatory
explicit nonempty read/write role policies; no role is implicit. Operator credentials/session
identity is reauthorized against its declared action role in the same SQLite transaction before
every cache, quota, object or link operation; tenant-zero keeps legacy subject directories, while
nonzero tenants use a persistent, disjoint negative namespace ID for SQLite keys and private object
directories. Cache values and flight leases never grant authority; a generation increment
invalidates cached values and links for the applicable tenant namespace (legacy tenant-zero retains
its store-wide clock). `POST /_storage/Assets/delegate` accepts a closed body with id, action (read
or write), and seconds, and issues an object-scoped capability narrowed against its live parent and
action policy; it cannot grant cache, quota or another object. The ordinary object route rechecks
resource/action/ancestor revocation while holding `BEGIN IMMEDIATE`. A signed link HMAC binds store,
object, read action, absolute expiry, subject, tenant, epoch, issuer bearer/capability digest,
object version, namespace generation and history generation; opening also requires the same live
bearer/capability, never just the URL.

SQLite and the local filesystem are separate durability domains. `finish` commits quota plus a
`publishing` intent and returns 202; recovery validates the stage/final bytes against the committed
size/digest, renames stage to final if needed, syncs the directory and only then marks ready.
Startup reconciles pending publication before serving and removes orphan files/tombstones under the
DB write lock. Conditional replacement syncs a new version's file and directory before committing
its version/quota CAS; if the DB commit fails or a crash intervenes, startup removes the orphan,
leaving the old version authoritative. A missing/corrupt committed publication intent fails startup
rather than returning 200. Guarantees assume SQLite durable commit and trustworthy filesystem
`fsync`/rename and private directory permissions; power-loss behavior without these assumptions,
existing databases requiring schema migration, secret-key rotation and distributed object-store
consistency are not claimed. An existing `ral_internal_history` generation is MAC-bound, but an
unversioned legacy DB uses `legacy`: restoring the exact old DB/filesystem/secret snapshot without
external generation or key rotation cannot invalidate old URLs. Cache authorization covers the named
storage resource, not arbitrary underlying table policies a cached value may have summarized.
Storage APIs remain closed runtime routes for source-declared stores, not arbitrary first-class
object/cache expressions.

### Migration, retention and restore

`evolve Records { previous { owner: OwnerId; old: OldType; owned by owner; } map owner from owner;
map current from old; }` illustrates scalar mapping; enum conversions list each old case in ordinal
order. Protected previous schemas additionally declare `tenant by field;`, previous `permit
read/write role N [when field = value];`, `version N;`, previous `unique/index` and `foreign (...)
references ...` within `previous { ... }`. Identity mappings preserve authenticated owner and tenant
fields; old table/index/FK SQL and previous `user_version` are checked exactly before any stage. Old
access policies are source-provided operator attestations (SQLite did not persist their
definitions); the operator must compare the deployed old binary/source, not infer them from a
database checksum. A read/write-compatible old native binary may continue while migration metadata
is phase zero and old table layouts are intact. `BINARY migrate-step DB` commits one bounded
staging/reconciliation/cutover step; `migrate DB` resumes until completion. Staged old values are
reconciled under an immediate writer transaction when old writers change rows, insert below the
cursor or delete them; FK integrity is checked after each atomic table cutover. Once any table
switches, old binaries fail closed; multi-table readers/writers across *mixed* versions are not
promised. Legacy outbox provenance and external sidecar ABIs still require explicit compatible
migration, not invented metadata. `retention Records { expires expires_at; hold legal_hold; }` binds
an absolute expiry and Bool hold; `BINARY retain DB TABLE ABSOLUTE_TIME` tombstones eligible
non-held rows, intentionally ending replay for purged identities. `BINARY restore BACKUP NEW_DB
NEW_GENERATION` publishes a separate history; restored requests require matching generation
(`X-RAL-Generation` HTTP, `RAL_HISTORY_GENERATION` CLI). A generation stored only inside a backup
cannot detect rollback; external generation authority and fencing remain required. Old keyed enum
arguments have no attested nominal version, so migration refuses them rather than silently
reinterpreting ordinals. Native paths do not establish full source-to-SQLite refinement or an
arbitrary cross-service restore proof.

### Coordinator fencing and its expiry gap

`coordinator Leader { permit role 0; }` and `fenced Leader [keyed] transition reserve(...) { ... }`
designate a compiler-known coordinator for every transition on a tenant/owner-scoped table. The
coordinator declaration emits a nonempty role allowlist; `BINARY coord DB Leader JSON` checks the
current principal, capability scope and restored history generation before each closed etcd v3.5+
operation. `BINARY coord-delegate DB Leader read|write SECONDS` creates a narrowed revocable
named-resource capability. The operator-managed loopback TLS sidecar/cluster/namespace/epoch are
prerequisites, not generated. Etcd keys bind namespace, declaration, epoch, history generation,
tenant and subject; SQLite restore resets fence maxima together with the new generation, but safe
cross-store rollback requires externally unique generation/epoch and non-rolled-back authority.
Fenced HTTP updates require current row and named-resource authorization and a lease envelope; an
etcd owner read and the SQLite `(cluster, epoch, revision)` maximum occur before the same SQLite
business update transaction commits. Lower revisions cannot overwrite a higher accepted revision.
**Expiry counterexample:** a paused transaction commits its row value after lease expiry before any
newer token is accepted; the etcd read and SQLite commit are not atomic. Repeated reads/client clock
checks do not solve it. A full expired-holder guarantee requires authoritative resource effects and
lease/effect admission in one atomic resource-side step; keyed ledger and audit need redesign with
that step, including authority/revocation, reads, receipts and restore. This cannot be achieved by
reinterpreting a later SQLite projection commit as a protected SQLite effect without explicitly
changing the contract. Named multi-row/work/retention/batch mutation of fenced tables remains
rejected, not silently treated as fenced. `proofs/Coordination.lean` models the actual max-revision
relation and the split-read counterexample only; no native refinement or time/quorum fairness is
proved.

### Audit and observability

`audit;` and `observe;` are optional table declarations with different failure semantics. Audit
appends an internal record of the changed row with current subject, tenant and authority epoch **in
the same SQLite transaction** for declared writes; failure blocks commit, and keyed replay must not
invent another change/audit record. Existing audited databases need trusted `APP migrate-audit DB`
against the exact old schema before serving; historical tenant/epoch remain NULL because their
provenance cannot be reconstructed. No silent upgrade or invented history. Immutability depends on
DB access controls, not a signed or replicated external ledger. `observe;` emits a typed closed
mutation event with only declared table/operation names and trace identifier, **never row values,
tenant, principal, arbitrary error text or secret material**; spans, bounded counters, gauges and
histograms remain optional. A bounded 128-event nonblocking queue isolates the collector from
business responses; full queues, failed file writes and process termination can lose optional
events, unlike mandatory audit. W3C `traceparent` parser/propagator rejects duplicate or invalid
context. `GET /_ready` checks SQLite/schema, declared clients through bounded pinned HEAD probes and
object-store root/store writability plus pending publication intents; it does not verify every
existing object or promise DB/filesystem atomicity. Public `GET /_metrics` is refused for protected
applications absent a separate operator policy. Neither `audit;` nor `observe;` makes arbitrary
log/metric/span construction a RAL expression.

**Composition boundary:** these declarations generate one `ral_runtime::Application` containing
tables, `relational::Catalog`, multi-transitions, routes, clients, stores, queues, jobs,
coordinators, evolutions, retentions and observed-table flags. A static scalar transition can be
named by work; this does not make its function body a transaction script, allow a user-specified
network side effect, prove migration of its historical identity, or permit an unfenced auxiliary
mutation of a fenced row. Core-profile lowering validation covers only its restricted original
scalar lowering subset; no other feature family inherits its refinement claim. Abstract models of
keyed/owned/work/outbox transactions assume atomic durable publication, not an executable proof of
the generated application. Full first-class compound ingress/composition, reliable authority
propagation across every auxiliary surface, native source-to-binary refinement, post-expiry fencing,
complete migration provenance and all 240 catalog IDs remain open acceptance questions.

## Runtime surface

The interface between generated code and the runtime crate is documented separately in
[docs/internals/runtime-abi.md](docs/internals/runtime-abi.md).

Compiler commands: `ralc check SOURCE` and `ralc build SOURCE -o BINARY`. Build preserves a sibling
`BINARY.build/` with generated Cargo project, SMT receipts and source. No compiler executes
application requests during checking. Tool errors return nonzero with useful diagnostics.

Native application commands: `BINARY init DB`, `migrate-auth DB`, `migrate-outbox DB` (empty exact
legacy outbox only), `migrate-step DB` (one bounded operator step), `migrate DB` (resume to
completion), `retain DB TABLE ABSOLUTE_TIME`, `restore BACKUP NEW_DB GENERATION`, `coord DB NAME
JSON`, `serve DB [127.0.0.1:PORT]` (default loopback port 8080), and `call DB PATH JSON` (POST
only). `collect NAME JSON_INPUT [JSON_RIGHT_MAP]` exists only when collections are declared;
`transfer NAME INPUT NEW_OUTPUT [CANCEL_AFTER_ACCEPTED_BYTES]` only when streams are declared.
`call` uses the authenticated handler and publishes JSON to stdout after commit; an output failure
does not undo a committed operation. Port 0 is permitted for smoke scenarios; non-loopback binds are
rejected. Untrusted network deployment needs external TLS termination. Coordinator/restore/migration
commands require trusted operator access and corresponding configuration.

HTTP:
- `POST /Table/ID`: create one row from exactly its declared fields. JSON integers must be exact
  signed integers in range, Bool actual booleans, enums strings exactly matching a case. Reject
  missing, extra and duplicate keys. No implicit coercion or silent truncation. Create-only,
  conflict on existing ID.
- `GET /Table/ID`: typed JSON object containing id and all fields; 404 if absent.
- `POST /Table/ID/transition`: ordinary transitions accept exactly their parameters; keyed
  transitions accept the envelope above. Returns the committed row, or the historical row on replay.
  Guard rejection/key conflict 409; unknown operation 404. Invalid input 400. SQLite contention 503.
  Invariant/internal/schema violations 500, no successful mutation reported. Successful create 201;
  successful read/transition 200. Stable JSON error object.

Real SQLite transactions: `BEGIN IMMEDIATE` for writes, read and authorize current row, validate old
row, guard, compute simultaneous new values, validate new row, update and commit. No externally
visible write on confirmed precommit failure; bounded retries are limited to confirmed
whole-transaction aborts. A commit failure/failed rollback reports `outcome_unknown` conservatively
and discards uncertain connections, never replays an uncertain attempt. Missing rows are not zero
values. Concurrent requests use bounded workers/connections and explicit busy timeout; global
request body cap is 64 KiB. HTTP framing is handled by a library and remains within its transport
assumptions.

Schema: scalar application tables have `id INTEGER PRIMARY KEY`, INTEGER NOT NULL fields and checked
Int/Bool/enum bounds; the relational catalog adds canonical unique indexes, foreign keys and
`user_version`. Internal tables for selected
keyed/multi/outbox/inbox/security/work/storage/evolution/fencing/audit/snapshot descriptors are
admitted only when the application expects them. Runtime compares actual definitions to canonical
SQL and rejects unexpected objects, application triggers and partial/incompatible schemas inside
each request transaction. User tables may not claim `sqlite_*` or `ral_internal_*` namespaces. No
exposed raw DB handle, arbitrary trigger/cascade/UDF/default SQL or invariant guarantee against
external writers. DB permissions, deployment ownership and snapshot/durability correctness are
trusted assumptions.

## Core semantics and lowering validation

`src/semantics.rs` is an executable typed-input model for expression evaluation
(i64 intermediate overflow fails, lazy Boolean/conditional branches), sequential
guards, old-row simultaneous assignments, immutable owner, creation, ordinary
operations, keyed identity/replay/conflict, abort/lost response and both possible
durable outcomes of a failed/unknown commit (never a published success).
It is a **model**, not the application or a proof that SQLite implements it.
`proofs/RalSemantics.lean` specializes the existing `Keyed.Trace` theorems to
the actual bounded keyed-counter guards and update, including row creation and
ordinary disable steps. It assumes atomic durable publication; unlike the Rust
model, that Lean specialization does not model commit-unknown branching.
Historical results are not recomputed from the current row.
`ralc check SOURCE --validate-lowering` and
`ralc build SOURCE -o BINARY --validate-lowering` discharge the existing
Z3 obligations, require admission by the executable scalar model, and compare
the **entire** emitted Rust unit to a separate closed template. Builds compile
the same bytes. This optional route admits bounded i64/Bool/closed-enum
table fields, single-row invariants, ordinary/keyed guards and simultaneous
assignments, scalar pure functions/calls, contracts, and an optional immutable
owner. Option/Result, composites and application extensions fail closed.
Native pre/postcondition checks also cover enum-valued pure functions:
previously their contracts were silently omitted by the native lowering;
source verification alone was not evidence of native contract execution.
Ordinary `check`/`build` without these flags have no core-profile correspondence claim.

`proofs/ScalarLowering.lean` defines distinct source and emitted-Rust
operational evaluators returning `Except Failure Scalar`. Arithmetic overflow,
invalid enum/slot/call, fuel exhaustion, type mismatch and the first named
failed requirement/ensurance/transition guard remain distinguishable. Both
sides evaluate eager arguments in order, short-circuit Boolean expressions
and selected branches, and stop at the first failed contract check; a false
early contract cannot be overridden by a later arithmetic error. Equality
proves success **and exact first-failure** preservation for expressions and
simultaneous old-row updates, with row validation as an explicit predicate
premise. Closed enum matches select one explicit discriminant or reject an
invalid ordinal. Exhaustiveness, nominal source types and valid input
ordinals belong to source verification and native ingress, not this theorem.
Recursive function graphs are rejected; equality holds at every fuel level,
while an actual admitted execution requires enough finite fuel.
`proofs/check.py` checks abstract model theorem/axiom reports with pinned Lean.

`--certify-scalar` additionally appends the entire RAL document as a Rust
string constant and validates the emitted *full unit* byte-for-byte against
an independent restricted template. `src/scalar_certificate.rs` separately
decodes emitted enum discriminants, match arms and scrutinee, pure functions,
guards/contracts, call arguments and callbacks into target Lean constructors;
source constructors derive from parsed RAL. It rejects unknown indices,
operators, casts, incomplete callback/function bodies and unconsumed syntax.
Full-unit equality covers table/range/enum/owner/keyed metadata, wiring
and non-expression Rust. The
source constant also covers unused declarations. The generated proof carries
raw source/Rust byte bindings checked against the frozen inputs. Pinned Lean
proves `functions_reify`, `actions_reify` and `rules_reify` by reduction and
`functions_eval`, `rules_eval`, `checked_actions` by the operational theorem,
retaining hashes and axiom reports in
`BINARY.build/scalar-certificate-proof/manifest.json`. The certified profile
is bounded i64/Bool/closed enum pure functions (including guards and contracts)
and scalar table operations; other language constructs remain unsupported.

Native scalar pure-function contracts panic with a validated function-specific
message when violated, whereas the Rust semantic model reports a corresponding
named `Failure.require`/`Failure.ensure`. The source checker/Z3 must make
native overflow and contract-panic branches unreachable for admitted inputs;
the Lean equality itself does not prove this premise or native panic behavior.
The transition adapter converts guard names into HTTP `guard_rejected` and
redacts their details; the abstract model keeps the name and differentiates
it from an arithmetic intermediate failure. Nor does the theorem prove that
rustc, the runtime, HTTP, or SQLite refine either evaluator.
`src/semantics.rs` retains its older public `Failure::Guard(name)` for
preconditions, postconditions and transition guards; its typed-input
transition model is **not** identified with Lean's finer failure taxonomy.
In particular, neither model specifies which native Rust panic handler,
SQL error string or HTTP redacted body is observed after a rejected input.

The RAL parser/AST reifier, emitted-Rust textual decoder/printer, complete-
unit template validator, original Rust code generator, Rust string/Lean
printing, Lean checker and filesystem snapshot are trusted boundaries.
Structural byte equality is not a proof of these printer/parser algorithms
or rustc semantics; Lean's reductions prove equality of the **reified**
source/target instances, not that native Rust realizes the target evaluator.
The `valid` predicate in `checked_actions` is shared on both sides: its
construction from actual field/range/invariant descriptors and runtime
callback remains a trusted adapter obligation. `RalSemantics.sourceStep`
remains a manually specialized keyed counter; no theorem derives it from
this generic parsed source. The native runtime/SQLite protocol, JSON
decoding, Z3 VC generator and Z3 solver, C/Rust toolchains, SQLite and
persistent storage remain outside this certificate. Native refinement,
power-loss durability, restore of older history, cross-version identities
and external SQL mutation are not proved. `keyed_smoke.py` records a
disposable effect-only SQL mutation counterexample to dropping that premise.

Proof toolchain is pinned to `leanprover/lean4:v4.36.0` (historical observed
compiler commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`); the proof
runner checks the exact version and retains input hashes/axiom reports.
Original scalar arithmetic validity trusts Z3 QF_LIA, not SMT certificates;
Text/Bytes and Decimal use Z3 `ALL` as described above.
For native reproduction the integration owner must record `rustc -vV`,
`cargo --version`, `z3 --version`, Cargo.lock hashes, linked SQLite library
identity and SQLite runtime version; a mutable `stable` alias is insufficient.
The earlier keyed build receipts reported rustc 1.94.0, commit
`4a4ef493e3a1488c6e321570238084b38948f6db` on aarch64-apple-darwin;
that historical snapshot cannot identify the later integrated binary. Source
authorship or a passing abstract Lean model alone is not native evidence;
consult README for actual integration executions and their failures.

## Self-hosting target and kernel/library boundary

The agreed target is a compiler implemented in RAL, retaining the Rust backend
and external Z3. The source baseline is published R7 plus the verified R8
operational-failure and typed relational changes. Frozen source snapshots,
hashes, original failures and publication receipts are retained under
`verification/self-hosting/`. This target does not declare every feature family complete.

The computational kernel owns typing, nominal records/variants, function and
module boundaries, sequencing, safe bounded traversal, ownership, explicit
resource failure and effect/capability restrictions. Compiler libraries are
RAL implementations of buffers, tokens, arenas, symbol tables and diagnostics.
Backend protocols such as keyed/inbox/outbox/queues remain domain libraries or
declarative frontends over a separately identified trusted adapter boundary.
Moving a protocol into a library must not make transaction atomicity,
authorization or a forbidden transaction effect an unenforced convention.

The executable core limits each buffer to 64 MiB and each process to 20 million
charged steps. Charges cover generated function entries, loop iterations and
mutating host primitives; they are not a byte-operation or wall-clock count.
`append_bytes_to(&mut out, input, start, count)` is a trusted bounded byte-copy
primitive: it checks the complete source range and remaining destination
capacity before reservation or mutation, then appends directly without a
temporary buffer. An empty range at the source end is valid. It charges one
step per call, not one per byte; like `slice` and `sha256`, its internal work
is bounded by the byte limits. `Buffers.append` and `append_range` use this
primitive. Parsing, checking, VC construction and code generation remain RAL
code. The pinned host ABI and both compiler backends include this primitive.

The RAL domain checker keeps structural/range bounds separate from recursive
record validity. It checks every invariant's evaluation safety under raw bounds,
before assuming any invariant predicate; one invariant cannot justify another's
unsafe evaluation. Typed parameters carry recursive validity assumptions, and
every evaluated record constructor must establish validity under its path
condition, including constructors inside sums or projected immediately to a field.
Mandatory-Result analysis copies completed frontiers at their actual size rather
than multiplying a state count into an invalid capacity reservation. Pending
and completed worklists are bounded at 262,144 states within the pinned host's
per-buffer byte limit; exhausting storage or traversal work fails closed.
Storage sizing does not remove branches or reduce the traversal allowance.

Self-hosting acceptance requires the Rust seed to compile `compiler/ralc.ral`
to C1, C1 to compile the same source closure to C2, and C2 to produce C3. Every
generation must implement lexer, parser, checker/VC generator, codegen and
driver in RAL; calling the old native compiler or moving a compiler stage into
a trusted native helper is not self-hosting. Existing runtime source templates
and pinned proof-tool assets are data, not permission for such delegation.

The evaluator is `cargo test --workspace --locked && python3 bootstrap_verify.py`.
It must exercise the existing positive and negative corpus, native/proof
contracts and compiler-internal malformed-AST regressions across generations,
then compare normalized generated artifacts and check results. Normalization
may remove identified build-path/time noise, not source binding, SMT
assertions, SQL, failure order or other semantic differences. Binary
reproducibility is a separate requirement from this artifact comparison.

The existing API profile's verification rules remain intact. New executable
core resource/effect semantics must be explicit and cannot silently replace
existing static obligations with unchecked runtime execution. A successful
bootstrap is not proof of checker soundness, lowering correctness, absence of
a shared implementation error, or constraints obeyed by a live LLM agent.
The Rust/OS/storage/solver and any approved native host primitives remain
explicit trusted components.

