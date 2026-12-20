# AGENTS.md

Instructions for coding agents that write RAL programs or work on this repository.

## Build and check

```sh
cargo build --release --locked                  # builds target/release/ralc (package ral-lang)
target/release/ralc check FILE.ral              # prove the program
target/release/ralc check --format json FILE.ral
target/release/ralc build FILE.ral -o OUT
just test                                       # Rust tests + every example through ralc check
```

`ralc` needs `z3` on `PATH`; `ralc build` also needs cargo, a C compiler and SQLite.
Exit codes: 0 accepted, 1 rejected (proof or type error), 2 usage error, 3 environment
error (missing z3 or cargo, I/O). Receipts (solver queries and answers) go to
`./.ral/receipts/` unless `--receipts DIR`, `RAL_RECEIPTS_DIR` or `--no-receipts` is
given.

For a typed proof handoff use `C1 check FILE.ral --typed-evidence` for the
self-hosted compiler, or `ralc check FILE.ral --typed-evidence --format json`
for the seed. Keep the actual compiler's build closure and lock separately
from its parent's. Retain `proofs/typed-vc.json` alongside the
original receipts. See [the export profile](docs/proof-evidence.md#export-typed-verification-conditions).
Bind the source and compiler hashes independently. Preserve every occurrence,
including domain checks. Use `kind` and the positive `goal`, not the sign of the
last SMT assertion or the solver's answer. A typed packet is not a proof.

For Core memory effects use [Proof-Native v2](docs/proof-evidence.md#proof-native-v2).
Request `--function Module.name` for the callee and its consumers in one replay.
Check `may_write`, `bindings`, `frames` and retained operand effects, including
the error path. Reuse only the approved dependency closure, not names or old v1
packets. Never hoist checks across a call, infer purity from an empty write set,
or equate the memory model with a native proof. Keep API typed VCs separate.
Require `lean.source` for the whole closure. A fresh seed matching itself is
not an independent check. Preserve a mismatch with module, function and event
index. Require `lean.source.static_profile = ral.core.static.v1` before
using a contract. On `static:` inspect name visibility, inferred argument
types and live loans, including branches and loop exits. Keep independent
typing and ownership derivations separate from VM preservation and execution.
Require `lean.source.execution_profile = ral.core.execution.v4`. On a target
difference retain the first Rust body byte and both fragments. For `build`
require `rebuilt_sha256` to equal the executable hash; never replace a failed
build comparison with `check`. For a requested execution pass `--model-input`
and match the input digest, first error or result and output prefix in
`lean.source.model_runs`. Distinguish model refusal, modeled error and
native observation. Match `layout_sha256` with the registry. Probe growth
with `--fail-growth N` on the same input. A simulated denial is not native
OOM. Check balanced allocation/release counts and zero live blocks on
both exits. Challenge a stale generation after same-address reuse. Portable
slot images do not certify Rust padding, pointer provenance or drop order.
For the byte-patch task require `--require-contract ral.byte-patch.v1` on
publication and restore. Report `lean.source.application`, the pinned Cursor
assumption, and VM/native comparisons separately. Never silently omit the
requirement on a changed source or treat generic `checked` as task success.

With the trusted RPP driver installed, `ralc check FILE.ral --rpp NEW.rpp`
packages the source and proofs. Before editing, obtain the recipient-owned lock.
Use `ralc proof obligations NEW.rpp`, `ralc proof context NEW.rpp CLAIM_ID` and
`ralc proof impact OLD.rpp NEW.rpp` to find required occurrences and callers.
`ralc proof verify NEW.rpp --against requirements.lock` checks the whole package;
also pass `--artifact OUT` for `ralc build FILE.ral -o OUT --rpp NEW.rpp`.
Never replace the requirements on a mismatch. A preview is not verification,
and checking the file hash is not a proof of native refinement.

## Reading a rejection

Use `--format json`. Each diagnostic is one JSON object per line, followed by one
result line:

```text
$ ralc check --no-receipts --format json examples/rejected/contracts/oversell.ral
{"code":"RAL0100","col":5,"counterexample":{"q":"1","row.reserved":"0","row.stock":"0","row.total":"0"},"file":"examples/rejected/contracts/oversell.ral","line":13,"message":"Inventory.reserve output stock range: unproved obligation","obligation":"Inventory.reserve output stock range","receipt":null,"severity":"error","type":"diagnostic"}
{"exit_code":1,"file":"examples/rejected/contracts/oversell.ral","output":null,"receipts":null,"status":"rejected","type":"result"}
```

`counterexample` maps source names to the values Z3 found: here `q = 1` with
`row.stock = 0` would make `stock` negative. Codes: `RAL0001` parse, `RAL0002` type or
check error, `RAL0100` unproved obligation, `RAL0101` vacuous specification, `RAL0102`
solver could not decide, `RAL0103` lowering validation, `RAL0200` native backend,
`RAL0300` environment. Add `-v` to see the raw SMT model.

The same diagnostic in text form:

```text
examples/rejected/contracts/oversell.ral:13:5: error[RAL0100]: Inventory.reserve output stock range: unproved obligation
   |
13 |     set stock = row.stock - q;
   |     ^^^
  = counterexample: q = 1, row.stock = 0, row.reserved = 0, row.total = 0
  = help: add a `require` guard or tighten a type range so the obligation holds for every input; the counterexample shows one input that breaks it
```

Fix the program by adding a guard (`require`), narrowing a type, or correcting the
invariant; never by weakening the property you were asked to keep.

## Rules that matter when writing RAL

1. Every integer type has explicit bounds: `type Quantity = Int[0, 1000000];`. Types are
   nominal: two `Int` types with the same bounds do not mix.
2. Every intermediate value must fit in `i64`, and multiplication needs a literal
   constant operand.
3. There are no floats, `null`, exceptions, closures, loops, recursion or raw SQL.
4. Pure functions may declare `require` and `ensure`; callers must prove the `require`.
5. A table `invariant` must hold for every row; each transition must prove it is kept.
6. A transition reads the old `row`, checks `require` guards in order, then applies all
   `set` assignments at once. Fields without a `set` keep their value. Optional
   `ensure LABEL: BOOL;` clauses follow guards and precede sets: old
   `row.FIELD`/`ALIAS.FIELD` and new `after.row.FIELD`/`after.ALIAS.FIELD` are proved
   under the guards, not executed as runtime guards. See `examples/ensured-transfer.ral`;
   run `ralc check examples/ensured-transfer.ral`, or add `--typed-evidence --format json`
   to export typed VCs. Build with `ralc build examples/ensured-transfer.ral -o ensured-transfer`.
7. `match` must be exhaustive; enums are closed.
8. `keyed` transitions apply at most once per request key; retries replay the result.
9. `owned by FIELD` ties each row to an authenticated caller; the owner cannot be set
   from a request.
10. If `ralc check` rejects the program, there is no binary. Do not work around it.

The full rules are in [DESIGN.md](DESIGN.md).

## Where to look

- Examples, with a reading order: [examples/README.md](examples/README.md)
- Programs that must be rejected, grouped by rule: `examples/rejected/`
- What is proved and what is trusted: [VERIFICATION.md](VERIFICATION.md)
- Repository layout and contribution rules: [CONTRIBUTING.md](CONTRIBUTING.md)

## Working on this repository

- Run `just test` before proposing a change.
- An accepted example must keep passing and a rejected example must keep failing.
- Do not edit files under `proofs/` to make a check pass; report the failure instead.
