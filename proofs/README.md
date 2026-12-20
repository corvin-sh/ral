# proofs/

The Lean 4 foundation for RAL and the Python runners that check it.

- `lean-toolchain` pins the Lean version. Install it with
  [elan](https://github.com/leanprover/elan).
- `Ral/` holds the core calculus, module system, derived forms, standard library,
  domain libraries and their proofs. The top-level `*.lean` files are the models used
  by the compiler's optional checks (for example `ScalarLowering.lean` for
  `--certify-scalar`).
- `check_ral.py` is the main runner. Other `*_checks.py` files check one area each and
  are called by it or by the compiler.
- `native/` (a Cargo manifest for the runtime build used by the checks) and
  `native_runtime.rs` support building native executables for comparison with
  generated binaries.

## Running one profile

```sh
python3 proofs/check_ral.py --profile stdlib --output verification/stdlib-run
```

Profiles build on each other in this order: `primitives`, `modules`, `surface`,
`stdlib`, `automation`, `native`, `effects`, then `domains` or `constructive`. A
passing run exits 0 and writes a final manifest into the output directory. The
`domains` profile took about 28 hours in the retained acceptance run. What each step
does is described in [VERIFICATION.md](../VERIFICATION.md#how-a-full-run-is-structured).

Some files in this directory are pinned by path (and some by SHA-256) from the Rust
compiler, so moving or renaming them needs a matching change in `src/`.
