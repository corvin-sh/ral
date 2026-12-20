# Changelog

All notable changes to RAL are documented here. The format follows
[Keep a Changelog](https://keepachangelog.com/en/1.1/); versioning is
[SemVer](https://semver.org/) with 0.x meaning "language surface may still
shift".

## [0.1.0] - 2026-12-20

Initial public release, source-available under FSL-1.1-ALv2. A research release:
not hardened for production use.

### Examples

- Add an authenticated agent task queue with atomic idempotent lifecycle
  transactions and bounded open/agent-specific queries.
- Add a pairwise finite-domain constraint solver kernel with typed constraints,
  numeric intervals, conflict kinds, and explicit `Unknown` results.

### Language

- Nominal bounded `Int`, `Decimal` (scaled i64, scale 0–18), fixed-width
  `BigInt` (1–8192 bits), UTF-8 `Text` and `Bytes` (≤ 4096 bytes), `Bool`,
  closed enums, finite acyclic `Option`/`Result`, records and variants.
- Pure first-order functions with `require`/`ensure` contracts; named table
  invariants; ordinary and keyed transitions with sequential guards and
  simultaneous assignments; every obligation discharged by Z3 (`unsat`
  admits; `sat`/`unknown`/timeout/missing solver rejects).
- Typed tables and multi-row transactions; typed relational queries, joins,
  projections, ordering, aggregates, snapshot pagination, CAS, UNIQUE/FK,
  inbox/outbox.
- Owned tables (`owned by`), bearer-token authentication, per-row
  authorization, keyed replay/conflict ledger.
- JSON, form, CBOR, multipart and streaming bodies; API versioning; storage,
  migration/backfill, retention/legal hold, restore, audit, observability.

### Toolchain

- Add `--typed-evidence` to both compilers' `check` and `build` commands
  for exporting typed verification conditions over integer ranges, enums and `Bool`.

- `ralc check` and `ralc build`, which keep the solver queries and answers as
  receipts; `--validate-lowering` for structural lowering validation;
  `--certify-scalar` for an independent certificate of the scalar profile.
- Programs without `Result` declarations skip irrelevant `Result` provenance
  analysis, avoiding exponential Boolean path expansion during admission.
- A compiler written in RAL itself, in `compiler/`. The Rust compiler built it,
  and it then rebuilt itself twice with matching results.
- A Lean 4 foundation in `proofs/` covering the language core, modules, the
  standard library, checker and VC generation, state and effects, domain
  libraries and constructive generation. Moving the production compiler onto
  this foundation is in progress; end-to-end acceptance has not started.
- End-to-end tests for the language, service authentication, ownership and
  concurrency, and the self-hosting reproduction (macOS only).
