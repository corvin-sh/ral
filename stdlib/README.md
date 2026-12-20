# stdlib/

The RAL standard library, written in RAL. Programs import a module by path, for
example `import "stdlib/buffers.ral";`.

| Module | Contents |
|---|---|
| `buffers.ral` | bounded byte buffers: append, range compare, UTF-8 validation, JSON and Rust string quoting |
| `cursor.ral` | owning byte reader: `new`, `remaining`, `read`, `advance`, `take`; invalid ranges leave position unchanged |
| `numbers.ral` | `i64` parsing and formatting |
| `encoding.ral` | hex encoding |
| `symbols.ral` | bounded symbol interning (`new`, `find`, `intern`, `text`) |
| `diagnostics.ral` | diagnostic message formatting built on `buffers` and `numbers` |
| `wide.ral` | wide-integer and decimal literal handling over 32-bit words, used by the compiler |

`stdlib/examples/` holds regression programs for these modules, not user examples:
each one states in a comment whether it must build, run, or fail with a given message.

The compiler in `compiler/` imports these modules, so they are part of the
self-hosting source. The machine-checked standard library (arithmetic, sequences,
bounded buffers, finite maps, framing, sorting, structural equality) is the Lean
development under `proofs/Ral/`; see [VERIFICATION.md](../VERIFICATION.md).
