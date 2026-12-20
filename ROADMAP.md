# Roadmap

What comes after RAL 0.1, in rough order. There are no dates. Progress is tracked in
the [issue tracker](https://github.com/corvin-sh/ral/issues).

1. **Error reference.** A page per error code with examples, linked from each diagnostic.
2. **Prebuilt releases.** Binaries for Linux and macOS with checksums, so trying RAL
   does not require building from source.
3. **Self-hosting on Linux.** The self-hosting reproduction runs on macOS only today;
   add a Linux sandbox so it can run in CI.
4. **Compiler on the verified foundation.** Move the production compiler onto the
   Lean foundation in `proofs/` and repeat the full self-hosting run.
5. **End-to-end acceptance.** An acceptance chain from source program to running
   service, and a trial of extending the language under it.
6. **Documentation site.** A tutorial and a reference split out of
   [DESIGN.md](DESIGN.md).
