# Security policy

## Supported versions

| Version | Supported |
|---|---|
| 0.1.x | yes |

RAL 0.1 is a research release and is not hardened for production use. See
[docs/deploying.md](docs/deploying.md) for what a deployment must provide itself
(TLS, credentials, host security).

## Reporting a vulnerability

Please report vulnerabilities privately through GitHub:
[report a vulnerability](https://github.com/corvin-sh/ral/security/advisories/new).
Do not open a public issue.

Include the RAL version or commit, the program or request that triggers the problem,
and what you expected to happen. We aim to acknowledge a report within 5 working days
and to agree a disclosure date with you once the problem is understood. There is
no bug bounty.

## Scope

In scope: `ralc` accepting a program that violates a property it reports as proved,
the runtime (`runtime/`) mishandling authentication, authorization, secrets or
request input, and generated binaries behaving differently from the checked program.

Out of scope: problems in z3, rustc, SQLite or the operating system themselves, and
deployments that expose the service without the protections listed in
[docs/deploying.md](docs/deploying.md).
