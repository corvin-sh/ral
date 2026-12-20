# RAL

[![CI](https://github.com/corvin-sh/ral/actions/workflows/ci.yml/badge.svg)](https://github.com/corvin-sh/ral/actions/workflows/ci.yml)
[![License: FSL-1.1-ALv2](https://img.shields.io/badge/license-FSL--1.1--ALv2-blue)](LICENSE.md)

**Programs that cannot be proved correct do not compile.**

Claude Code writes the stateful backend; RAL's compiler is the referee. `ralc` proves
each business rule with the Z3 solver for every input, or returns the exact input that
breaks it. Programs that pass become a native HTTP + SQLite service.

![ralc rejects an oversell, the guard is added, ralc accepts](docs/assets/demo.gif)

## The idea in 30 seconds

An inventory row must never go negative. This transition forgets to check stock
([`oversell.ral`](examples/rejected/contracts/oversell.ral)):

```ral
type Quantity = Int[0, 1000000];
table Inventory {
  stock: Quantity;
  reserved: Quantity;
  total: Quantity;
  invariant conservation: row.stock + row.reserved == row.total;
  transition reserve(q: Quantity) {
    require positive: q > 0;
    set stock = row.stock - q;
    set reserved = row.reserved + q;
  }
}
```

`ralc check` rejects it and names an input that breaks the rule:

```text
$ ralc check oversell.ral
oversell.ral:13:5: error[RAL0100]: Inventory.reserve output stock range: unproved obligation
   |
13 |     set stock = row.stock - q;
   |     ^^^
  = counterexample: q = 1, row.stock = 0, row.reserved = 0, row.total = 0
```

Reserving 1 from a row with 0 in stock would leave -1. Add the guard and it compiles:

```ral
    require enough: row.stock >= q;
```

## Try it in 2 minutes

Measured on a clean Ubuntu 24.04 container: 64 seconds from a bare image to the
second check, most of it installing Rust and z3.

```sh
sudo apt install z3 libsqlite3-dev build-essential curl   # macOS: brew install z3 sqlite
curl -sSf https://sh.rustup.rs | sh -s -- -y && . "$HOME/.cargo/env"
cargo install --git https://github.com/corvin-sh/ral --locked ral-lang

curl -sSfO https://raw.githubusercontent.com/corvin-sh/ral/main/examples/rejected/contracts/oversell.ral
ralc check oversell.ral        # rejected, with the counterexample above
sed -i 's/    require positive: q > 0;/&\n    require enough: row.stock >= q;/' oversell.ral
ralc check oversell.ral        # checked
ralc build oversell.ral -o inventory   # a native HTTP + SQLite binary
```

On macOS use `sed -i ''`, or add the line by hand. Tested with z3 4.8.12 and 4.16.0.
To see a running service, clone the repository and run
[`examples/inventory/demo.sh`](examples/inventory/demo.sh) (needs Python 3).

## Status

| | |
|---|---|
| Release | 0.1, a research release; not hardened for production |
| Target | HTTP + SQLite services only |
| Platforms | Linux and macOS; no Windows |
| Licence | source-available, [FSL-1.1-ALv2](LICENSE.md) |

## What RAL does not prove

- **That your rule is the right rule.** The checker proves the rules you wrote. It
  cannot know whether they are the rules your business needs.
- **The tools it trusts:** the Z3 solver, rustc, SQLite, the operating system and the
  Rust runtime that generated services link against.
- **The compiler itself, fully.** A Lean 4 foundation for the language core and standard
  library is proved under stated premises; moving the production compiler onto it is in
  progress.

[VERIFICATION.md](VERIFICATION.md) separates what is implemented, what is proved and
what is only tested, and [docs/trust.md](docs/trust.md) gives a command to reproduce
each claim.

## Learn more

- [Examples](examples/README.md), with a suggested reading order
- [Language design and grammar](DESIGN.md)
- [Verification evidence](VERIFICATION.md) and [how to check each claim](docs/trust.md)
- [Proof evidence and opt-in exports](docs/proof-evidence.md) (typed VCs, proof packages, Proof-Native)
- [Roadmap](ROADMAP.md)
- [Contributing](CONTRIBUTING.md) and [instructions for coding agents](AGENTS.md)
- [Security policy](SECURITY.md) and [deployment notes](docs/deploying.md)

Building from a clone needs [`just`](https://github.com/casey/just) and Python 3; the
proof checks need the Lean toolchain in `proofs/lean-toolchain`. See
[CONTRIBUTING.md](CONTRIBUTING.md).

## Licence

RAL is source-available under the [Functional Source License 1.1, ALv2 Future
License](LICENSE.md) (`FSL-1.1-ALv2`): use it for any purpose except a competing
product; each version becomes available under Apache 2.0 two years after its release.
See the [licence FAQ](docs/license-faq.md). The licence grants no rights in the names
or marks of RAL or Corvin Georgia LLC.
