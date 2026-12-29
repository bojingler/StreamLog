# What lies where

| Path | Contents |
| --- | --- |
| `spec/` | The specification. Normative; not edited by implementation work |
| `crates/streamlog-core` | Syntax trees, types, values, the canonical order `≺`, mgu, substitution |
| `crates/streamlog-memory` | The memory limit: an allocator that counts the bytes in use |
| `crates/streamlog-signal` | Two calls of the system: SIGTERM and Ctrl-C noted, so that a run ends by itself, and the end of a read or write that is blocked on a closed connection (Windows) |
| `crates/streamlog-syntax` | The standard library (`lib/`: `listkit`, `mapkit`, `numkit`, `textkit` and `host`, built into the binary); parsers and printers of both syntaxes, operator and list notation included; the translation of patterns and clause sets, with the proof that a clause set covers every value; the loader of included files |
| `crates/streamlog-check` | Well-formedness and the static semantics of §2; the elaboration of operator notation into the program that runs |
| `crates/streamlog-psi` | The reference machine, its validator, exhaustive exploration, test mode |
| `crates/streamlog-harness` | The controlled and the uncontrolled harness of §5, independent of the machine |
| `crates/streamlog-gen` | Generators of well-typed programs |
| `crates/streamlog-pim` | The parallel runtime: compiled programs, tasks, scheduler, wake protocol, test mode |
| `crates/streamlog-delta` | The bulk engine: batcher, device contract, the `cpu` and `cores` devices, kernels, `ext(p)` on a device, device conformance tests |
| `crates/streamlog-devices` | The GPU devices (Metal, OpenCL, CUDA), `xpu`, and the pool of threads of `cores` |
| `crates/streamlog-host` | **The interface for hosts in Rust**, the one crate that is meant for others: programs, runs, values, queries, and the services of the module `host` |
| `crates/streamlog` | The command line |
| `crates/streamlog-web` | The checker and the reference machine for the browser, as `check`, `ref run` and `ref explore` give them |
| `conformance/` | Every normative example and case of the specification as a file, with this implementation's contract and notation cases; see its README |
| `corpus/` | The compatibility corpus: accepted programs with the traces they may show, to which every version from Beta on is held; see its README |
| `examples/` | The classic programs that release 0.2 names, and in `knowledge/` the programs of 0.3 with their data, each with its trace; see its README |
| `public-data/` | Three programs of 0.3 on public data sets at pinned releases, and the script that fetches those whose licences keep them out of the repository |
| `lib/tests/` | The tests that hold the standard library to its answers; its modules lie in `crates/streamlog-syntax/lib/` |
| `proofs/` | The Lean 4 development; its README maps §4 of the specification to the proofs |
| `docs/` | What works (`status.md`), how fast (`speed.md`), how to run programs (`running.md`) and how to build and test StreamLog (`building.md`), and whose work it rests on (`credits.md`); what the language and its tools have, in detail (`features.md`); what the specification leaves open: concrete syntax, operator notation and host I/O (`syntax.md`), and the device contract (`device-abi.md`); `docs/guides/`, the first steps and the guides for programmers who come from Prolog, KL1, actors and Datalog; `docs/evaluations/`, the evaluation of the skills at each release |
| `web/` | The browser page, its worker and the glue to the WebAssembly module; `build.sh` builds the module, `test.js` and `selftest.sh` test it |
| `editors/` | Syntax highlighting: TextMate grammars of both syntaxes, as an extension that Visual Studio Code loads from the directory |
| `.claude/skills/` | Claude Code skills for developers of StreamLog applications; `.claude/.claude-plugin/` makes them the plugin `streamlog` |
| `.claude-plugin/` | The plugin marketplace of this repository |
| `.github/workflows/` | Continuous integration on Linux, macOS and Windows, and the build of release binaries |
| `.github/ISSUE_TEMPLATE/` | The forms for a new issue |
| `CONTRIBUTING.md` | Where to report, ask and propose something, and what a change to the code has to keep |
| `SECURITY.md` | What to report in private and how, and what a StreamLog program can do |
| `THIRD-PARTY-NOTICES.txt` | The software of others that StreamLog uses, and what of it is in a build |
