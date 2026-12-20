# What RAL claims, and how to check it

Each claim below comes with its evidence, a command to reproduce it, and what it does
not prove. "Measured" numbers were produced on 2026-12-20 on a Linux laptop (AMD
Ryzen 7 8745H, 16 threads) from this repository. "Retained run" numbers come from an
earlier full run whose receipts are not distributed. They are marked as such and come
with the command that reruns them.

## The first caveat: a wrong rule is still proved

`ralc` proves that a program satisfies the rules written in it: types and ranges,
`require` guards, `ensure` postconditions and table invariants. It cannot know
whether those rules are the ones your business needs. If you forget to write a rule,
nothing proves it. If you write the wrong rule, RAL proves the wrong rule.

## 1. Every rule is checked by Z3 before code is generated

**Evidence.** `ralc check` turns every rule into SMT queries and accepts a program
only if Z3 answers `unsat` for each. `sat`, `unknown`, a timeout or a missing solver
all reject. The queries and answers are kept as receipts under `.ral/receipts/`.

**Reproduce.**

```sh
ralc check examples/rejected/contracts/oversell.ral   # rejected, with a counterexample
ralc check examples/inventory.ral                     # accepted
ls .ral/receipts/*/proofs/                            # the SMT queries and Z3 answers
```

**Measured.** All 44 accepted examples pass and all 35 rejected examples fail:

```sh
cargo build --release --locked
for f in $(find examples -name '*.ral' -not -path 'examples/rejected/*'); do
  target/release/ralc check --no-receipts "$f" >/dev/null 2>&1 || echo "FAIL $f"; done
for f in $(find examples/rejected -name '*.ral'); do
  target/release/ralc check --no-receipts "$f" >/dev/null 2>&1 && echo "FAIL $f"; done
```

The workspace test suite has 179 tests: `cargo test --workspace --locked`.

**Not proved.** That Z3 itself is correct, or that the queries `ralc` generates say
exactly what the source says. The translation from source to SMT is implemented and
tested, not proved.

## 2. A counterexample is an input that really breaks the rule

**Evidence.** The counterexample is Z3's model of the failing query, mapped back to
source names. For `oversell.ral` it is `q = 1, row.stock = 0`, and reserving 1 from a
row with 0 in stock does leave -1.

**Reproduce.** `examples/inventory/demo.sh` (needs Python 3) builds the fixed program,
serves it and shows the guard refusing an oversell with `409 Conflict` and no change
to the row.

**Not proved.** That the counterexample is the only bad input, or the smallest one.

## 3. A Lean 4 foundation for the language core and standard library

**Evidence.** `proofs/` holds Lean 4 models of the core calculus, modules, derived
forms and the standard library, plus Python runners that build them with the pinned
Lean toolchain and refuse `sorry`, hidden axioms and counterfeit theorems.

**Reproduce (minutes).** Needs the Lean toolchain in `proofs/lean-toolchain`, which
`elan` installs on first use:

```sh
python3 proofs/check_ral.py --profile stdlib --output verification/stdlib-run
jq '{status, theorems: (.theorem_names | length), elapsed_seconds}' verification/stdlib-run/manifest.json
```

**Measured:** status `passed`, 470 theorems, 187 seconds including the first Lean
download.

**Reproduce (about 28 hours).** The `domains` profile adds the domain libraries
(transactions, authorization, history, resources, protocols, storage, relational
operations):

```sh
python3 proofs/check_ral.py --profile domains --output verification/domains-run
jq '{status, theorems: (.theorem_names | length), elapsed_seconds}' verification/domains-run/manifest.json
```

**Retained run, not re-run for this page:** 180 modules, 1,845 theorems and 2,589
definitions re-admitted by the independent kernel checker in 101,933 s (about 28
hours). The minutes-long `stdlib` run and the 28-hour `domains` run are different
profiles of the same runner: the second contains the first.

**Not proved.** The theorems hold for the Lean model under the premises each file
states. The production compiler in `src/` is not yet built on this foundation; that
migration is in progress ([VERIFICATION.md](../VERIFICATION.md)).

## 4. The compiler can rebuild itself

**Evidence.** The Rust compiler built the RAL-written compiler (`compiler/`), which
then rebuilt itself twice; the retained run compared the generations.

**Reproduce.** `python3 bootstrap_verify.py`. It runs on macOS only (it needs
`sandbox-exec`) and needs a frozen baseline under `verification/self-hosting/` that
is not part of this repository, so it cannot be reproduced from this repository alone
today.

**Retained run, not re-run for this page:** 236 of 237 inventory files identical (the
difference was a README), and all 45 files of the compiler source closure matched.

**Not proved.** Checker soundness, every lowering step, or the absence of a fault
shared by all generations. Byte-for-byte reproducible binaries are not claimed.

## What is trusted

The Z3 solver, rustc and cargo, SQLite, the operating system, the Python runners in
`proofs/`, and the Rust runtime (`runtime/`) that every generated service links
against. [VERIFICATION.md](../VERIFICATION.md) lists the open boundaries in detail.
