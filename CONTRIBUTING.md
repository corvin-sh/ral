# Contributing to RAL

Issues and security reports are welcome; pull requests are accepted from
collaborators only for now. If you found a bug or want a change, open an issue with
the program and the output. Security problems go through [SECURITY.md](SECURITY.md).

RAL 0.1 is a research release. No support is promised and there is no bug bounty.

## Licence

RAL is source-available under the Functional Source License 1.1, ALv2 Future License
(`FSL-1.1-ALv2`; [LICENSE.md](LICENSE.md), [FAQ](docs/license-faq.md)). Terms for
outside contributions have not been chosen yet, which is why pull requests are
limited to collaborators.

## AI-assisted changes

Collaborators may use AI coding tools; [AGENTS.md](AGENTS.md) gives such tools the
build and test commands. The human author is responsible for every line of an
AI-assisted change, reviews it like their own code and runs the checks below. Mark
the commit with an `Assisted-by:` trailer naming the tool. Never include session
links or transcripts in commits or pull requests.

## Setup

You need Rust (see `rust-toolchain.toml` when present, otherwise stable), z3, a C
toolchain and the SQLite development library (install commands are in the
[README](README.md#try-it-in-2-minutes)), Python 3 for the end-to-end tests, and
[`just`](https://github.com/casey/just). The Lean toolchain pinned in
`proofs/lean-toolchain` is needed only for the proof checks.

```sh
just build     # cargo build --release
just test      # Rust tests for the workspace + every example through ralc check
just smoke     # end-to-end language and HTTP test
just proofs    # Lean foundation checks for one profile (slow)
just demo      # build and serve the inventory example
```

Collaborators run `just test` before opening a pull request. Run `just smoke` when you change the
code generator or the runtime.

## Repository layout

| Path | Contents |
|---|---|
| `src/` | `ralc`: parser, verifier (Z3 obligations), code generator, driver |
| `runtime/` | the Rust runtime embedded in generated binaries (HTTP, SQLite, auth, streaming) |
| `compiler/` | the compiler written in RAL itself; see [compiler/README.md](compiler/README.md) |
| `stdlib/` | standard library in RAL; see [stdlib/README.md](stdlib/README.md) |
| `examples/` | accepted programs and the `rejected/` corpus; see [examples/README.md](examples/README.md) |
| `proofs/` | Lean 4 models and the Python runners that check them; see [proofs/README.md](proofs/README.md) |
| `tests/smoke/` | end-to-end tests that build and run generated binaries |
| `bootstrap_verify.py`, `bootstrap_support/` | self-hosting reproduction (macOS only) |
| `scripts/` | measurement helpers |
| `docs/` | user and internal documentation |

## Pull requests (collaborators)

- Keep one change per pull request and explain why it is needed.
- A language change needs an accepted example and, where it adds a rule, a rejected
  example under `examples/rejected/` that shows the rule firing.
- Do not weaken a proof obligation to make a program pass. If the checker rejects a
  program you believe is correct, open an issue with the program and the output.
- Sign off every commit (`git commit -s`, [DCO](https://developercertificate.org)).
- Write commit messages in the imperative mood ("Add …", "Fix …").
- Documentation is English, plain and precise. State what is implemented, what is
  proved and what is only tested as separate claims (see
  [VERIFICATION.md](VERIFICATION.md)).

## Conduct

See [CODE_OF_CONDUCT.md](CODE_OF_CONDUCT.md) for how to raise a conduct concern. Report security
problems as described in [SECURITY.md](SECURITY.md), not in public issues.
