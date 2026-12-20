# Deploying a RAL service

RAL 0.1 is a research release. Generated services are **not production-hardened**.
Treat this page as the list of things you must provide yourself.

## What the generated binary does

- `BINARY init DB` creates the SQLite schema; `BINARY serve DB ADDRESS` serves HTTP.
- `serve` accepts only loopback addresses (`127.0.0.1`, `::1`). To reach it from
  other machines, put a reverse proxy in front of it.
- Every write runs in one SQLite `BEGIN IMMEDIATE` transaction. A failed guard returns
  `409 Conflict` and changes nothing.
- A program with `owned by` tables will not start `serve` without `RAL_AUTH_FILE`
  (a JSON credential file). Requests without a valid bearer token get `401`; there is
  no default token.

## What you must provide

- **TLS.** The binary speaks plain HTTP. Terminate TLS in front of it.
- **Credentials.** Tokens and secret material come from environment variables or files
  you supply (for example `RAL_AUTH_TOKEN`, `RAL_AUTH_FILE`, `RAL_SECRET_FILE`). Keep
  those files readable only by the service user.
- **Host security.** Filesystem permissions on the SQLite database, backups, process
  isolation and network policy are outside RAL's guarantees.

## What the proofs do not cover

The compiler proves the properties you write in the program, under the premises in
[VERIFICATION.md](../VERIFICATION.md). It does not prove rustc, SQLite, the operating
system or the network, and it cannot tell you that your specification is the one you
should have written.

To report a security problem, see [SECURITY.md](../SECURITY.md).
