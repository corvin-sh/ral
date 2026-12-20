# Running the checks

This page lists the commands. What each check establishes, and what it does not, is in
[VERIFICATION.md](../VERIFICATION.md).

| Command | What it runs | Needs |
|---|---|---|
| `just test` | `cargo test --workspace`, then every example through `ralc check` | Rust, z3 |
| `just smoke` | end-to-end language and HTTP test against generated binaries | Rust, z3, C toolchain, SQLite, Python 3 |
| `just smoke-service` | authentication, ownership and concurrency test | as above |
| `just proofs PROFILE` | Lean foundation checks for one profile (default `stdlib`) | Lean (`proofs/lean-toolchain`), Python 3 |
| `just bootstrap` | self-hosting reproduction | macOS (`sandbox-exec`), the frozen baseline |

Other end-to-end tests live in `tests/smoke/`. Each one documents its arguments in its
first lines; most take `--compiler PATH --out NEW_DIRECTORY`.

Every check writes receipts (commands, environment, outputs, solver queries and
answers) into its output directory, under `verification/` by default, so results can
be inspected rather than trusted.
