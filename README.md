# RAL

[![CI](https://github.com/corvin-sh/ral/actions/workflows/ci.yml/badge.svg)](https://github.com/corvin-sh/ral/actions/workflows/ci.yml)
[![License: FSL-1.1-ALv2](https://img.shields.io/badge/license-FSL--1.1--ALv2-blue)](LICENSE.md)

RAL (Restricted API Language) is a restricted language for stateful APIs. If the
compiler cannot prove your program correct, it does not compile.

It is for teams that let AI agents or less experienced developers write stateful
backends and want the compiler, not a code review, to catch broken business rules.
`ralc` checks every rule with the Z3 solver, then generates a native HTTP + SQLite
service.

## The idea in 30 seconds

An inventory row must never go negative. This transition forgets to check stock
([`examples/rejected/contracts/oversell.ral`](examples/rejected/contracts/oversell.ral)):

```ral
// Start-here example 3 of 5. inventory.ral without the `require enough` guard.
// `ralc check` must reject it: Z3 finds q = 1 with stock = 0, which would make
// stock negative. No binary is produced.
type Quantity = Int[0, 1000000];
table Inventory {
  stock: Quantity;
  reserved: Quantity;
  total: Quantity;
  invariant conservation: row.stock + row.reserved == row.total;
  transition reserve(q: Quantity) {
    require positive: q > 0;
    // Missing stock >= q: this must fail before a binary is generated.
    set stock = row.stock - q;
    set reserved = row.reserved + q;
  }
}
```

`ralc check` rejects it and names the input that breaks the rule:

```text
$ ralc check --no-receipts examples/rejected/contracts/oversell.ral
examples/rejected/contracts/oversell.ral:13:5: error[RAL0100]: Inventory.reserve output stock range: unproved obligation
   |
13 |     set stock = row.stock - q;
   |     ^^^
  = counterexample: q = 1, row.stock = 0, row.reserved = 0, row.total = 0
  = help: add a `require` guard or tighten a type range so the obligation holds for every input; the counterexample shows one input that breaks it
```

With `q = 1` and a row whose `stock` is 0, `stock` would become -1. Add the
missing guard and the program compiles:

```ral
    require enough: row.stock >= q;
```

`ralc build` then produces a native binary. The full program is
[`examples/inventory.ral`](examples/inventory.ral).

## Install

Install the dependencies for your system:

```sh
brew install z3 sqlite                              # macOS
sudo apt install z3 libsqlite3-dev build-essential  # Debian, Ubuntu
sudo dnf install z3 sqlite-devel gcc                # Fedora
```

Tested with z3 4.16.0. You also need a Rust toolchain
([rustup](https://rustup.rs)); `ralc build` uses cargo to compile the generated code.

To work from a clone you also need [`just`](https://github.com/casey/just) (the
quickstart and test recipes) and Python 3 (the demo and end-to-end tests). The
Lean toolchain pinned in `proofs/lean-toolchain` is needed only for `just proofs`.

Then install `ralc`:

```sh
cargo install --git https://github.com/corvin-sh/ral --locked ral-lang
```

## Quickstart

From a clone of this repository:

```sh
just demo
```

This builds `examples/inventory.ral`, serves it on loopback, stores a row with
10 units, reserves 3, then asks for 8 of the remaining 7. The last request fails
the proved `require enough` guard with `409 Conflict` and changes nothing. The
script is [`examples/inventory/demo.sh`](examples/inventory/demo.sh); read it to
run the same steps by hand.

## Export typed verification conditions

For an ordinary API check without typed export, the Rust compiler records
`proofs/obligations.json` (`ral.obligations.v1`) alongside the solver run.
`count` covers all numbered primary queries. `domains` lists the one-based
existential occurrences; all others require proof of the positive goal under
the preceding assertions. Never infer polarity from `sat`, `unsat` or a
trailing negation. An empty inventory proves no application property.

With the Rust compiler, run:

```sh
ralc check examples/transfer.ral --typed-evidence --format json
```

Look under the result's `receipts` directory for `proofs/typed-vc.json`.
`ralc build --typed-evidence` writes the same file under `BINARY.build/`.
The export is optional and requires retained receipts. It covers API queries
over integer ranges, closed enums and `Bool`, including scalar `if` and enum
`match`, addition, subtraction, comparisons and logical connectives. A `Bool`
binder uses `"sort":"Bool","type":null`, a `Prop` variable node and a JSON
boolean witness. `ite` nodes carry a proposition then two same-sort branches.
Unsupported formulas or binder types fail the export;
omit the flag for ordinary verification.

`ral.typed-vc.v1` records the source, compiler and Cargo.lock SHA-256 digests,
nominal types, and a shared graph of `Int` and `Prop` expressions. Each query
has a one-based occurrence ID, ordered binders and premises, and the digest
of its primary SMT query. Node and type indices start at zero. `exists` means
the premises must have a witness (values follow binder order). `forall`
means the premises imply the **positive** goal. Consumers must check the
witnesses and prove the implications. The packet does not certify source
translation or native execution, or indicate whether a later build succeeded.

For the self-hosted typed API export use
`C1 check SOURCE.ral --typed-evidence` or `C1 build SOURCE.ral -o OUT --typed-evidence`.
Use the usual Core source/output roots and tool grants. The check source must also
be under the output root. The driver reports the proofs directory on stderr.
This option is separate from `--validate-lowering`, `--certify-scalar` and `--proof-native`.

The self-hosted packet (`ral.typed-vc.self-hosted.v1`) records the source and
running binary digests; retain the compiler build's `Cargo.lock`,
`compiler-closure.json` and `core-source-closure.json` independently. The
closure producer identifies the compiler that built this one. Do not substitute
the seed's lock or binary digest. C1 supports the same Boolean binders and
conditional nodes described above. The verifier converts its internal prefix
expressions to graph nodes while premises and positive claims are still separate.
This conversion is trusted; the packet does not independently establish that it
preserved source semantics.

The self-hosted compiler built from `compiler/ralc.ral` also supports
`C1 emit-sequence SOURCE.ral COPY FIND -o NEW_DIR`. It emits `SequenceProvider.lean`,
`SequenceClient.lean` and finally `sequence.json` for the restricted sequence
proof bank. This is a separate Core parser and proof-generation operation, not
`check` or `build`. Use granted source and output roots. Only two canonical
private function forms are supported: `copy_result_items` and
`result_find_variable` from `compiler/verify.ral`, including their formatting.
The two function names may vary; both capacity literals must be the same
nonnegative decimal integer. The names must identify unique declarations.
The output requires the matching `SequenceRules` and `SequenceSemantics`
modules and independent Lean checking; it establishes no native refinement.

## Proof packages (opt-in)

`ralc proof COMMAND ...` forwards the arguments to the RPP Python driver, which
is not part of this repository. Set `RAL_RPP` to its **absolute** path; without
it, proof-package commands fail. The compiler launches `python3 -I -B` with the driver
path and sets `RPP_RALC` to the current compiler executable. It never searches
the working directory or `PATH` for a proof-package script.

`ralc check SOURCE --rpp PACKAGE` and `ralc build SOURCE -o OUT --rpp PACKAGE`
retain receipts, export `proofs/typed-vc.json`, then invoke `proof pack SOURCE
--evidence RECEIPT/proofs/typed-vc.json -o PACKAGE` (a build also includes
`--artifact` pointing to the freshly compiled binary). RPP is not run for
ordinary checks or builds. Executable core modules and `--no-receipts` are
unsupported with `--rpp`; a package failure returns an error and does not
publish a new output binary. A build's evidence and compiled artifact remain
in `OUT.build/`. RPP package admission is distinct from native-code refinement.

## Proof-Native v2

`--proof-native` on `check` or `build` evaluates `append_to`, `set_at` and
`push_to` in explicit steps. The destination is borrowed first, then the index
(if any), then the item, then the host operation. For example, `set_at` must
not skip a second read just because the first read returned an invalid index.
An operand failure stops later steps. A failed write does not undo earlier
operand effects. No new syntax or annotations are needed.

```sh
ralc build examples/ProofNative.ral -o patch --proof-native
printf 'A\000Z' | ./patch  # Z
python3 proofs/check_proof_native.py examples/ProofNative.ral \
  --compiler /absolute/path/to/ralc --compiler-pin "$COMPILER_SHA256" \
  --build-dir patch.build --pin "$PACKET_SHA256" --artifact patch \
  --require-contract ral.byte-patch.v1 \
  --function ProofNative.patch --function Cursor.read --certificates patch.contracts.json
```

Use the Rust seed for this command. Pin the approved compiler and the exact
`patch.build/proofs/proof-native.json` bytes independently, not from claims in
the packet. For `check` use the returned receipt directory and omit `--artifact`.
Replay requires Python 3.10+, the original workspace paths, offline Cargo
dependencies and the repository's Lean toolchain. It compiles the source twice,
never runs the candidate, and requires exact recovery of ordinary generated Rust
after removing the three normalization templates. Empty closures without any
calls or writes are refused. `--seq-layout` and `--no-receipts` are incompatible.
Regenerate v1 packets; v1 mutation step codes are unchanged inside v2.

**Application contract.** `--require-contract ral.byte-patch.v1` asks a
different question from `--function`: what can `examples/ProofNative.ral`
return and write? For every byte list, with successful modeled reserves:

| Input | Result | Stdout |
|---|---|---|
| Exactly `x, 0, y` | 0 | just `y`, including NUL |
| Three bytes, nonzero index | `bounds: index out of range` | empty |
| Fewer than three bytes, even with an invalid index | `source: byte cursor exhausted` | empty |
| More than three bytes | `resource: input too large` | empty |

Lean checks both complete bodies against the [byte pipeline](proofs/Ral/ProofNativePatch.lean)
and proves its result, output, cursor position, committed indexed writes and
reserve attempts, including denial of any required growth. A denied output
reserve retains the earlier store but prints nothing. The theorem uses the
pinned Cursor model, sufficient ticks, in-memory input and successful IO.
It is not a universal proof that the full Core VM, Cursor implementation or
native binary implements the projection. Every `--model-input` separately
checks the VM observation against the contract. A changed call, return,
unrecognized statement or unreviewed Cursor fails the requested profile;
equivalent rewrites can require a new proof. `lean.source.application` is
null without the flag. Keep the same requirement on registry restore.

`lean.source.execution_profile = ral.core.execution.v4` is required. Lean
reconstructs the Rust module bodies, declarations and entry wrapper from
the original Core files and compares every byte with the seed target. The
driver separately checks the host declaration and sorted source comments.
`lean.source.target` gives the SHA-256 and full and body byte counts. A
target mismatch reports the first differing body byte. A build also requires
an identical SHA-256 after a clean offline release rebuild from the original
source, not a manifest in the packet. `rebuilt_sha256` is null for `check`.
Use the same toolchain, dependencies, flags and target; a non-reproducible
build is refused, not silently reduced to a source check. Self-hosted site
agreement remains a separate, narrower comparison.

`lean.source` reports the reference extractor digest and counts of modules,
functions and static events. Lean reads the original UTF-8 data, lexes it,
follows imports within the pinned snapshot and parses Core independently of
the seed. It compares all declarations in import order, including empty bodies.
It checks each signature and each ordered call, collection operation, field
assignment and mutation. This includes repeated occurrences, argument places,
nested operand intervals, step codes and lines where the packet records them.
Both branches, all arms and each loop body contribute syntax, not execution
counts. Plain local rebinding and untracked intrinsics contribute only their
nested events; the profile does not model all effects of Core.

`lean.source.static_profile = ral.core.static.v1` requires a second derivation
for every declaration, including unused functions and bodies with no events.
The [name rules](proofs/Ral/ProofNativeNames.lean) check declarations, imports
and public access. [Typing](proofs/Ral/ProofNativeTyping.lean) synthesizes
types from lexical bindings, operators, constructors, patterns and
[built-in signatures](proofs/Ral/ProofNativeBuiltins.lean), not packet rows.
An accepted call has matching argument and result types; a return expression
has the declared result type.

[Ownership](proofs/Ral/ProofNativeLoans.lean) checks whole and partial moves,
shared and exclusive loans through later operands, branch joins, loop
back-edges and exits. A borrowed element retains its sequence as the loan
root. Rebinding an owned local restores it; assigning through a shared loan
is forbidden. A conservative join can reject a safe program. On `static:`
inspect the named declaration before debugging its events. These rules
specify a static Core profile, not a preservation or progress theorem for
the VM, a proof of termination or a replacement for the compiler's checks.

The [control VM](proofs/Ral/ProofNativeControl.lean) lowers every body to
typed requests and continuations. Every step preserves the return type and
any store invariant preserved by the individual requests, on success and
failure. Every accepted entry has a run ending in a typed return or explicit
error, assuming requests answer. An unhandled jump or fall-through is not
an error alternative. Direct evaluation and the stack machine agree for
related stores when corresponding operations give the same replies and
preserve the relation. Requests include evaluation of expressions, calls,
simple statements, scope management, match selection, bounds and ticks.
For an arbitrary host this is **conditional** on these operations.

The [Core evaluator](proofs/Ral/ProofNativeEvaluation.lean) supplies a
concrete host for the same checked declarations. Its two implementations
agree for every modeled input and call depth. [Arithmetic](proofs/Ral/ProofNativeArithmetic.lean)
compares signed 64-bit results against checked mathematical integers,
including truncation toward zero, division by zero and `MIN % -1`.
[Indexed access](proofs/Ral/ProofNativeAccess.lean) compares array reads
and updates against lists. [Field writes](proofs/Ral/ProofNativeAtoms.lean)
read back the new value and preserve disjoint siblings at arbitrary depth.
[Calls](proofs/Ral/ProofNativeInvocation.lean)
evaluate arguments left to right, bind names to values or addresses and
restore the caller's locals while retaining shared effects on error. A
failed operand suppresses the rest of the arguments and the callee body.
The two models share the parser, dispatch, record projection, image and
lifetime checks, allocator and IO. Agreement is not an independent proof of
those shared definitions or of the implementations in Rust.

Add `--model-input FILE` to replay to simulate `main` on a binary stdin
snapshot. Repeat up to 32 times (1 MiB per file); each run starts fresh.
`lean.source.model_runs` reports the input hash, signed return value or first
Core error, stdout as bytes, ticks, function entries including main, checked
arithmetic attempts, indexed loads and successful indexed stores. Return
values precede OS exit-code conversion. Without inputs the list is empty:
the universal model proofs are checked, but no path was executed. Inputs and
outputs are not stored in the reusable certificate. Keep reports private.

The simulator requires 64-bit indexing and models in-memory stdin in
8192-byte chunks and successful stdout. It refuses unknown host operations,
non-UTF8 failure messages, call depth beyond 256 or stdout over 1 MiB.
A `model:` refusal rejects the requested run, not the source program.
A modeled Core error is an observation, **not** a successful program result.

**Layout and allocation.** Replay asks `rustc` to emit a constant table in
an object file of the freshly regenerated crate. It does not execute the
program. `lean.source.layout.rows` lists Rust type names with size, alignment
and record offsets in declaration order. Record fields can be reordered;
the [layout checker](proofs/Ral/ProofNativeLayout.lean) checks containment,
alignment, nonoverlap and variant payload fit, not a fixed discriminant
encoding. Lean checks the inventory against the module closure including
local `seq[T]` constructors. The table, compiler version, pointer width and
build profile are pinned by `layout_sha256`; a stale root cannot supply a
verdict. The observed ABI is trusted, not a theorem about `rustc`.

[Storage](proofs/Ral/ProofNativeStorage.lean) separates logical element
limits, physical capacity and initialized slots. The 64 MiB request bound
uses the measured stride. [Addresses](proofs/Ral/ProofNativeAddress.lean)
identify typed slots, not the contents of Rust padding. Zero-sized values
use logical indices. Growth first reserves another interval, preserving
the live prefix. A failed reserve leaves the old allocation intact.

**Slot bytes.** For positive-width sequences, `append_to` and `set_at`
also store a [portable image](proofs/Ral/ProofNativeImage.lean) per initialized
slot. `at` and `pop` check the image against the logical element and return
the decoded value. `truncate` removes discarded images. Int payloads are
eight little-endian bytes, Bool is 0 or 1, and byte strings carry a length.
Records, sums and buffers include their field names, case, or descriptor
and contents as applicable. Stack loans are not storable. Encoding and
owner traversal refuse depth above 256. `encoded_bytes` and `decoded_bytes`
count sequence image traffic, not Rust object sizes. These images are not
a Rust ABI, a public interchange format or evidence about native padding.

**Lifetime.** [The pool](proofs/Ral/ProofNativePool.lean) reuses vacant
regions of the exact size and compatible alignment under a fresh generation.
Old handles do not revive; stack slots also carry generations. At completed
statements, tests and scope exits the [model](proofs/Ral/ProofNativeLifetime.lean)
keeps owners reachable through cells, nested values, returned data and
suspended caller operands. This is conservative: moved-from cells and
earlier generations may delay release. It does not predict Rust drop order.
On return or Core error, integer `main` releases the remaining pool. Require
`allocations == releases` and `live_blocks == 0`. `exit_releases` is the
subset freed by final cleanup, not earlier in the run. `reuses` counts grants
using retired regions, `arena_bytes` the high-water extent including gaps,
not OS memory, RSS or peak live data. The trusted host probe separately
checks actual Rust drops on replacement, pop, truncation and error exit.

The [allocator](proofs/Ral/ProofNativeAllocator.lean) uses an admissible
amortized grant, not a prediction of `Vec` or the OS. Add `--fail-growth N`
with `--model-input` to deny the Nth required reserve in each run, starting
at 1. Logical limit errors, borrowed literals and spare slots consume no
grant. Compare `growth_attempts`, `relocations`, first error and retained
output to the normal run. A denial is simulated, never native OOM. The
fixed Rust host probe separately checks real stride, field offsets, live
values across growth, and capacity-overflow rejection without a large allocation.

The [ownership machine](proofs/Ral/ProofNativeLoanVM.lean) separately covers
all finite prefixes of certified abstract paths, widening at joins and loop
back edges. It does not interpret values. [Register steps](proofs/Ral/ProofNativeSteps.lean)
preserve bounds, frame and loan identity and cannot dispatch with missing
operands. [Block refinement](proofs/Ral/ProofNativeRefinement.lean) compares
the three generated mutation forms with their register plans, including
the first error, destination contents, frame, loan and ticks. It assumes
the selected store, disjoint operand effects and post-operand allocation
decision. The two interpreters model specific Rust forms, not arbitrary
Rust; exact target matching and reproducible builds do not verify `rustc`.

[Source replay](proofs/Ral/ProofNativeSource.lean) proves that a successful
comparison gives one [derivation](proofs/Ral/ProofNativeExtraction.lean) per
declaration. Each child interval selects exactly that child's events. This
is translation validation for the supplied closure relative to the reference
grammar and event rules, not a proof that every version of the compiler
implements the grammar on every input. An unsupported parse or unresolved
event is a refusal, never an empty trace.

The compiler emits one `may_write` bound per function for its exclusive
parameters, including effects of callees on both successful and failed prefixes.
It unions branches and loops; the list is not a trace. Local writes matter for
operand safety but do not escape the call. A callee writing `cursor.position`
with actual `state.reader` contributes `state.reader.position`. Sibling fields
can be disjoint; parents and children cannot. Argument intervals are half-open
indices into the caller's postorder events. Named loans and moved arguments are
checked against overlapping arguments and later operand writes. Temporaries,
liveness, moves inside expressions and underlying alias separation still depend
on the frontend and Rust ownership checks.

`--function` selects diagnostic output, not coverage. The example uses one
`Cursor.read` contract three times. A failed `set_at` leaves `out.data` unchanged
by that operation, not by the whole function. The cursor may already have moved.
`--certificates` creates a fresh dependency index with reusable rule IDs, bound to
the witness, compiler, host, checker and Lean model. Changing a callee body changes
its key and dependent keys even if the write set is unchanged. The index is not
a standalone proof or permission to skip replay.

The self-hosted compiler accepts the same trailing flag and marks direct writes,
resolved user calls, exclusive actuals and ordered mutations. Use its receipt
directory and independently pinned `compiler-closure.json` as `--self-hosted DIR
--self-pin SHA256` to compare these multisets and normalized blocks. The seed
supplies the typed contracts, not the self-hosted comments.

Lean checks [order and errors](proofs/Ral/ProofNative.lean), [substitution and
frames](proofs/Ral/ProofNativeContracts.lean), [buffer representation](proofs/Ral/ProofNativeMemory.lean)
and, for the pinned library, [cursor laws](proofs/Ral/ProofNativeCursor.lean).
For each function, Lean computes the export set from direct writes and bound
callee summaries with one path numbering for the body. The frame holds for
arbitrary interleavings and failed prefixes of these effects. The [primitive
bridge](proofs/Ral/ProofNativeBridge.lean) relates the order and buffer models
after operands: result or first error, contents, frame and tick. Allocation can
fail only when growth is necessary. All six modeled updates preserve the
initialized-prefix relation over finite runs. The checker still supplies path
numbering and the link from checked occurrences to the body and loan rules.
A local trusted probe exercises the pinned host, checking initialized contents,
capacity, tick and failure observations. These are concrete observations, not
a universal Rust refinement proof. The Core reference grammar, local event
rules, full typing and ownership checks, JSON/IO bridge, correspondence of
library and host code to the models, verifier and toolchains remain trusted.
The check does not establish I/O effects, absence of failures, a functional
postcondition for every callee, or source-to-machine-code equivalence.

## Inspect native sequence layouts

The Rust bootstrap compiler accepts `ralc build MODULE.ral -o APP --seq-layout`
for executable core programs. Only that opt-in binary reserves the single
argument `--ral-seq-layout-v1`: it reports the target, byte budget and each
record's `Seq` field, element type, size, alignment and maximum count as TSV.
It calls the actual host constructor at −1, 0, the limit and limit + 1 before
reporting each field. Other invocations enter the original program. Retain
`APP.build/seq-toolchain.json` together with the executable and source receipts.
These measurements are specific to that build, not a portable Rust ABI.

## Agent and solver examples

- [`examples/agent-tasks.ral`](examples/agent-tasks.ral) provides an
  authenticated HTTP/SQLite task queue with atomic, idempotent `claim`,
  `complete`, `fail`, and `reopen` transactions plus open/agent-specific queries.
- [`examples/constraint-solver.ral`](examples/constraint-solver.ral) implements
  the pairwise kernel of a finite-domain requirements solver. It persists
  two compiled constraints and reports `Sat`, `Unsat`, or `Unknown` with a
  conflict kind and unsupported-operator count.

Build either example with `ralc build examples/NAME.ral -o OUT`, initialize its
SQLite database with `OUT init DB`, then serve it with `OUT serve DB
127.0.0.1:8080`. The agent queue uses the credential format documented in
[`docs/deploying.md`](docs/deploying.md). The solver accepts compiled
constraints, not ReqSpec source; its numeric values are six-place fixed-point
decimals. Callers enumerate claim pairs: any `Unsat` wins, then any `Unknown`.

## Status

RAL 0.1 is a research release and is not hardened for production use.

- **Implemented:** the compiler checks every program with Z3 before generating code.
- **Proved under premises:** a Lean 4 foundation for the language core and
  standard library; moving the production compiler onto it is in progress.
- **Executed on a corpus:** generated binaries are exercised by end-to-end tests.

These are three different claims. [VERIFICATION.md](VERIFICATION.md) states what
each covers and what stays trusted (the Z3 solver, rustc, SQLite, the runtime).

## Learn more

- [Examples](examples/README.md), with a suggested reading order
- [Language design and grammar](DESIGN.md)
- [Verification evidence](VERIFICATION.md)
- [Roadmap](ROADMAP.md)
- [Contributing](CONTRIBUTING.md) and [instructions for coding agents](AGENTS.md)
- [Security policy](SECURITY.md) and [deployment notes](docs/deploying.md)
- [License FAQ](docs/license-faq.md)

## License

RAL is source-available under the [Functional Source License 1.1, ALv2 Future
License](LICENSE.md) (`FSL-1.1-ALv2`): you may use it for any purpose except a competing product, and
each version becomes available under Apache 2.0 two years after its release. See the
[license FAQ](docs/license-faq.md). The licence grants no rights in the names or
marks of RAL or Corvin Georgia LLC.
