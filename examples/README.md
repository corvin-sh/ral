# Examples

Every file in this directory must pass `ralc check`; every file under `rejected/`
must fail it. `just examples` checks both.

## Start here

| Order | File | What it shows |
|---|---|---|
| 1 | [hello-world.ral](hello-world.ral) | the smallest program: a table, an enum, a transition |
| 2 | [inventory.ral](inventory.ral) | a named invariant and `require` guards proved by Z3; run it with [inventory/demo.sh](inventory/demo.sh) |
| 3 | [rejected/contracts/oversell.ral](rejected/contracts/oversell.ral) | the same program without one guard, rejected with a counterexample |
| 4 | [transfer.ral](transfer.ral) | a keyed transaction over two rows with a preserved total |
| 5 | [service-inventory.ral](service-inventory.ral) | rows owned by authenticated callers |

## All accepted examples

| File | Feature shown |
|---|---|
| [ProofNative.ral](ProofNative.ral) | executable Core byte patch: ordered effects, disjoint mutable arguments and collection bounds |
| [ParserCheck.ral](ParserCheck.ral) | run the RAL parser on bounded input; zero indicates a successful parse, not a verified program |
| [agent-tasks.ral](agent-tasks.ral) | authenticated agent task queue with atomic lifecycle transactions |
| [audited-inventory.ral](audited-inventory.ral) | audit records written with each change |
| [bounded-collections.ral](bounded-collections.ral) | finite collections with closed operations |
| [collection-content.ral](collection-content.ral) | proofs about the contents of collections |
| [durable-orders.ral](durable-orders.ral) | durable work queues and an outbox |
| [evolution-legacy.ral](evolution-legacy.ral) | the old schema for the `evolution` migration |
| [evolution.ral](evolution.ral) | an explicit schema migration from `evolution-legacy` |
| [fenced-inventory.ral](fenced-inventory.ral) | writes fenced by an etcd coordinator |
| [hello-world.ral](hello-world.ral) | the smallest program |
| [constraint-solver.ral](constraint-solver.ral) | pairwise finite-domain constraint solver kernel |
| [inventory.ral](inventory.ral) | invariants and guards |
| [keyed-counter.ral](keyed-counter.ral) | idempotent keyed transitions |
| [multi-tenant.ral](multi-tenant.ral) | tenant-scoped rows |
| [nested-result.ral](nested-result.ral) | `Result` values through nested commands and replay |
| [observed-order.ral](observed-order.ral) | authentication, durable work, outbound HTTP, storage and audit together |
| [outbound-count.ral](outbound-count.ral) | a typed outbound HTTP client |
| [outbox-origin.ral](outbox-origin.ral) | outbox ownership across tables |
| [outcomes.ral](outcomes.ral) | typed outcomes of a rejected operation |
| [protected-migration-legacy.ral](protected-migration-legacy.ral) | the old schema for `protected-migration` |
| [protected-migration.ral](protected-migration.ral) | a migration of owned, protected rows |
| [protocol-owned.ral](protocol-owned.ral) | versioned routes over owned tables |
| [quota.ral](quota.ral) | a prepaid usage quota with keyed consumption |
| [relational-reservations.ral](relational-reservations.ral) | relational queries, batches and constraints |
| [reservation-atomic.ral](reservation-atomic.ral) | one atomic change across two tables |
| [scalar-calls.ral](scalar-calls.ral) | pure function calls and contracts |
| [scalar-enums.ral](scalar-enums.ral) | enum state and enum-valued contracts |
| [scalar-failures.ral](scalar-failures.ral) | ordered guards and contract failures |
| [service-inventory.ral](service-inventory.ral) | authenticated ownership |
| [source-crypto.ral](source-crypto.ral) | hashing, signatures and encryption with secrets kept out of outputs |
| [storage-upload.ral](storage-upload.ral) | filesystem storage with SQLite metadata |
| [stream-transfer.ral](stream-transfer.ral) | streaming file transfer with a bounded buffer |
| [transfer.ral](transfer.ral) | a keyed two-row transaction |
| [typed-collections.ral](typed-collections.ral) | collections of typed records |
| [typed-command.ral](typed-command.ral) | nominal types that keep IDs and money apart |
| [typed-relational.ral](typed-relational.ral) | compound values in relational tables |
| [typed-wire.ral](typed-wire.ral) | typed records over versioned HTTP routes |
| [unicode-bytes.ral](unicode-bytes.ral) | UTF-8 text and raw bytes |
| [unique-swap.ral](unique-swap.ral) | UNIQUE and foreign keys across a multi-row swap |
| [validation.ral](validation.ral) | validation in a record constructor |
| [versioned-protocol.ral](versioned-protocol.ral) | API versioning |
| [wide-integer.ral](wide-integer.ral) | arithmetic beyond 64 bits |

## Rejected examples

`rejected/` is grouped by the rule each file breaks:

| Folder | Rule |
|---|---|
| `contracts/` | a guard or invariant that does not hold |
| `types/` | nominal type mixing, precision loss, unsafe conversion, unhandled errors |
| `ownership/` | use after move, double close, escaping borrows |
| `collections/` | capacity, overflow and key rules for collections |
| `crypto/` | secrets reaching outputs, records or tables |
| `wire/` | invalid or unhandled typed HTTP input |
