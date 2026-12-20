#!/usr/bin/env bash
# Build examples/inventory.ral, serve it on loopback, create one row,
# reserve 3 units, then try to reserve 8 of the remaining 7.
# The second reserve fails the proved `require enough` guard: 409, no state change.
#
# Usage: examples/inventory/demo.sh        (from the repository root)
# Needs: z3, cargo, a C toolchain, SQLite, curl.
set -euo pipefail

ralc="${RALC:-target/release/ralc}"
[ -x "$ralc" ] || cargo build --release --locked
work="$(mktemp -d)"
server=""
cleanup() { [ -n "$server" ] && kill "$server" 2>/dev/null; rm -rf "$work"; }
trap cleanup EXIT

cp examples/inventory.ral "$work/inventory.ral"
"$ralc" build "$work/inventory.ral" -o "$work/inventory"
"$work/inventory" init "$work/inventory.sqlite"
"$work/inventory" serve "$work/inventory.sqlite" 127.0.0.1:0 > "$work/address" &
server=$!
for _ in $(seq 50); do [ -s "$work/address" ] && break; sleep 0.1; done
base="http://$(head -n1 "$work/address")"

echo; echo "== create row 1: stock 10"
curl -sS -X POST "$base/Inventory/1" -H 'Content-Type: application/json' \
  -d '{"stock":10,"reserved":0,"total":10,"status":"Open","enabled":true}'
echo; echo "== reserve 3"
curl -sS -X POST "$base/Inventory/1/reserve" -H 'Content-Type: application/json' -d '{"q":3}'
echo; echo "== reserve 8 (only 7 left)"
curl -sS -w '\nHTTP %{http_code}\n' -X POST "$base/Inventory/1/reserve" \
  -H 'Content-Type: application/json' -d '{"q":8}' || true
echo; echo "== row 1 after both requests"
curl -sS "$base/Inventory/1"
echo
