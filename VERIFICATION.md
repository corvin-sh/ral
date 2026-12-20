# Verification evidence: structure, status, reproduction

RAL keeps three claims strictly separate: **implemented** (the compiler does
it), **proved under premises** (a machine-checked theorem over an explicit
model), and **executed on a corpus** (real generated binaries observed doing
the right thing). Nothing on this page merges them into one "done" mark.

The repository ships the checkers, proofs and runners. The retained run
receipts are hundreds of gigabytes of machine-local artifacts and are not
distributed; every number below is reproducible with the commands given.

## Milestones

The language, its libraries and its compiler are being rebuilt compositionally
from an explicit foundation: `proofs/Ral/` contains the executable core
calculus, module composition, derived language forms and library programs whose
specifications are linked to real CEK transitions.

The project tracks this work as twelve milestones:

| Milestone | What it delivers | Status |
|---|---|---|
| Foundation contract | Chosen basis, exact theorems and premises | accepted |
| Primitive calculus | Formal rules and executable semantics | accepted |
| Proof-carrying modules | Modules with conservative extension | accepted |
| Derived language forms | Surface forms with proved elaboration | accepted |
| Proven standard library | Nat arithmetic, sequences, bounded buffers, finite maps, framing, sorting, structural equality | accepted |
| Checker and VC generation | `Std.WP` over the actual core `execute`; Z3 for linear goals, then `omega` proves the original Lean goal after `unsat`, so solver output never becomes an axiom | accepted |
| Compiler transformations | The compiler's own transformations, proved correct in the Lean model | accepted |
| State and effects | State, effect and runtime composition rules | accepted |
| Domain libraries | Transactions, authorization, history and replay, resources, protocols, work, storage, migration, collections, relational operations, sagas | accepted |
| Constructive generation | Two proved schemes that build a program together with its certificate (specialization, typed composition) | accepted |
| Production compiler migration | Move all of RAL and its compiler onto the foundation; repeat the full bootstrap | **in progress** |
| End-to-end acceptance | End-to-end acceptance chain and an extensibility trial | not started |

Scale of the retained acceptance run for the domain-library milestone (re-checked at
constructive-generation acceptance): 180 modules compiled; 1,845 theorems and 2,589
definitions re-admitted by the independent pinned kernel checker in 101,933 s
(about 28 hours); seven negative substitutions rejected; one correct
alternative proof admitted. A full relational corpus ran 152 inputs and 608
budget scenarios without errors or missed cases, including numeric and
UTF-8/byte boundaries. These figures come from that retained run, not from a
recount of the current tree.

## Self-hosting

**Self-hosting reproduction runs on macOS only: it needs `sandbox-exec`.** A
Linux path is not available yet.

The Rust seed compiled the RAL-written compiler (`compiler/` together with
`stdlib/`) into a first-generation compiler, C1; C1 compiled the same source
closure into C2; C2 into C3. Generated artifacts and normalized results were
compared: in the retained run, 236 of 237 inventory files were identical (the
one difference was the README) and all 45 files of the compiler source closure
matched a repeat production run.

This demonstrates that the working profile suffices to express the compiler
itself. It does **not** prove checker soundness, every lowering step, or the
absence of a shared C1/C2/C3 fault. Byte-for-byte binary reproducibility is
not claimed. Reproduce with `python3 bootstrap_verify.py` from the repository
root (sandbox and toolchain guards live in `bootstrap_support/`). It also needs
the frozen baseline under `verification/self-hosting/`, which is not part of
this repository.

## How a full run is structured

`proofs/check_ral.py` executes, per profile:

1. **Freeze inputs** — copy selected Lean sources, pin SHA-256 and the Lean
   version, compute dependency order. Not "whatever is in the folder now".
2. **Check proofs** — Lean compiles the modules; the runner compares exact
   declaration lists and axiom reports; errors and `sorry`/admitted proofs
   fail the run.
3. **Check rejections** — deliberate substitutions of code, specifications,
   proofs and bindings must be rejected for the expected reason. A timeout is
   not an accepted rejection.
4. **Execute programs** — generate Rust, build real native binaries, compare
   values, state and effects against a Lean reference compiled through C and
   an independent Python oracle corpus, including fault scenarios and budget
   limits (CEK steps / logical cells).
5. **Re-admit certificates** — data-only admission re-checks NDJSON
   certificate packages against a caller-owned challenge and fixed
   definitions with the pinned kernel; the candidate cannot pick an easier
   task or swap a fixed dependency.
6. **Reconcile** — verify source SHA-256s are unchanged, collect full results
   and errors, write the final manifest.

Host watchdogs (`--command-timeout`, default 900 s) bound wall time; logical
budgets are separate and unchanged. A watchdog timeout blocks acceptance as
an incomplete check — it is not a semantic counterexample, and there are no
automatic retries or partial-credit acceptance.

Each profile needs the Lean toolchain pinned in `proofs/lean-toolchain`. A
passing run exits with status 0 and writes its final manifest into the output
directory; any failed check exits non-zero. The `domains` profile took about 28
hours in the retained run above; runtimes for the other profiles are not yet
recorded here.

```sh
python3 proofs/check_ral.py --profile primitives --output verification/RUN1
python3 proofs/check_ral.py --profile modules   --output verification/RUN2
python3 proofs/check_ral.py --profile stdlib    --output verification/RUN3
python3 proofs/check_ral.py --profile automation --output verification/RUN4
python3 proofs/check_ral.py --profile domains --command-timeout 900 \
  --output verification/RUN5
```

## Proof versus experiment

| Layer | Gives | Does not give |
|---|---|---|
| Formal theorem (Lean) | The stated property for all inputs of the formal model, under explicit premises | Cannot fix a wrong specification; says nothing about the external world |
| Native/reference/oracle corpus | Checked agreement of real executions on chosen cases and boundaries | Not a correctness proof of rustc, LLVM, SQLite, filesystem or network |
| Data-only admission | Independent re-verification of proof data bound to the trusted challenge | Not a second, independently implemented logic; not an OS sandbox |
| Retained production/bootstrap runs | Evidence the shipped compiler and C1/C2/C3 worked on the full corpus | Not completion of the production compiler migration; not soundness by self-hosting |

## Explicit open boundaries

- The abstract Lean models are **not** a source-to-native refinement
  certificate; `--validate-lowering` is a structural check, not a semantics
  proof.
- Trusted components: VC generator, Z3, rustc/LLVM, generated code, runtime,
  SQLite, adapters, boundary decoding, and the caller-owned challenge in
  admission.
- Nonlinear multiplication/division/remainder are not covered by the
  automation front-end in the Lean foundation.
- Distributed coordination (etcd lease expiry versus a late SQLite commit, in
  coordinator fencing) keeps a stored negative witness; that stronger
  guarantee is not proved.
- Local keyed replay is not global exactly-once delivery of remote effects.
- CEK steps/cells are abstract cost, not RSS, wall time or latency.

See [DESIGN.md](DESIGN.md) for the exact semantics of every accepted construct
and [ROADMAP.md](ROADMAP.md) for what comes next.
