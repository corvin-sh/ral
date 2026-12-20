# Task runner for RAL. Install `just` from https://github.com/casey/just.
# Every recipe runs from the repository root.

ralc := "target/release/ralc"
out := "verification"

# List recipes
default:
    @just --list

# Build ralc in release mode
build:
    cargo build --release --locked

# Rust tests for the whole workspace, then every example through ralc check
test: build
    cargo test --workspace --locked
    just examples

# Accepted examples must pass `ralc check`; rejected ones must fail it
examples: build
    #!/usr/bin/env bash
    set -euo pipefail
    fail=0
    # Check in place: some examples need the repository's Cargo workspace.
    for f in $(find examples -name '*.ral' -not -path 'examples/rejected/*' | sort); do
        if ! {{ralc}} check --no-receipts "$f" >/dev/null 2>&1; then echo "expected accept: $f"; fail=1; fi
    done
    for f in $(find examples/rejected -name '*.ral' | sort); do
        if {{ralc}} check --no-receipts "$f" >/dev/null 2>&1; then echo "expected reject: $f"; fail=1; fi
    done
    exit $fail

smoke: build
    python3 tests/smoke/language_smoke.py --compiler {{ralc}} --out {{out}}/smoke-$(date +%s)

# Service auth, ownership and concurrency regression
smoke-service: build
    python3 tests/smoke/service_smoke.py --compiler {{ralc}} --out {{out}}/service-$(date +%s)

# Lean foundation checks for one profile (needs the toolchain in proofs/lean-toolchain; slow)
proofs profile="stdlib":
    python3 proofs/check_ral.py --profile {{profile}} --output {{out}}/proofs-{{profile}}-$(date +%s)

# Self-hosting reproduction (macOS only: needs sandbox-exec and the frozen baseline)
bootstrap:
    cargo test --workspace --locked
    python3 bootstrap_verify.py

# Build the inventory example, serve it and show a proved guard returning 409
demo: build
    RALC={{ralc}} examples/inventory/demo.sh
