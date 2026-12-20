# compiler/

The RAL compiler written in RAL itself. The Rust compiler in `src/` (the *seed*)
compiles this source into a native compiler; that compiler can then compile the same
source again.

- **Entry point:** `ralc.ral`. Modules import each other by repository-relative path
  (`import "compiler/driver.ral";`), and also import modules from `../stdlib/`.
- **Main stages:** `lex.ral` and `parser.ral` (source to AST), `verify.ral` and
  `semantics.ral` (checks), `codegen*.ral` (Rust code generation), `core*.ral` (the
  executable core used for the self-hosting path), `loweringvalidation.ral` and
  `scalarcertificate.ral` (the optional `--validate-lowering` and `--certify-scalar`
  checks), `driver.ral` (file handling and the command line).
- **Tests:** the `selftest*.ral` files are the compiler's own regression programs.
- **`host-abi.json`:** the interface the compiled compiler expects from its host.
- **`--proof-native`:** trailing Core option. The self-hosted backend emits ordered
  mutations and resolved effect markers for [cross-checking the seed](../docs/proof-evidence.md#proof-native-v2);
  neither these comments nor the build alone certify a function.

## How it is built and checked

1. The seed (`cargo build`) compiles `compiler/` and `stdlib/` into compiler C1.
2. C1 compiles the same source into C2, and C2 into C3.
3. `bootstrap_verify.py` compares the generated artifacts and results of each
   generation.

This reproduction currently runs on macOS only (it needs `sandbox-exec`). See
[VERIFICATION.md](../VERIFICATION.md#self-hosting) for what the comparison shows and
what it does not.

File names here are run together (`codegendescriptors.ral`); they are part of the
recorded self-hosting evidence, so renaming them is planned together with the next
bootstrap run.
