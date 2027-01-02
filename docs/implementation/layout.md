# What lies where

| Path | Contents |
| --- | --- |
| `spec/` | The specification. Normative; not edited by implementation work |
| `crates/streamlog-core` | Syntax trees, types, values, the canonical order `≺`, mgu, substitution; the rows of tables, by columns if they come from a file |
| `crates/streamlog-memory` | The memory limit: an allocator that counts the bytes in use; how much memory and how many processors there are; large pages, and freed memory given back, under Linux |
| `crates/streamlog-signal` | Two calls of the system: SIGTERM and Ctrl-C noted, so that a run ends by itself, and the end of a read or write that is blocked on a closed connection (Windows) |
| `crates/streamlog-syntax` | The standard library (`lib/`: `listkit`, `mapkit`, `numkit`, `textkit` and `host`, built into the binary); parsers and printers of both syntaxes, operator and list notation included; the translation of patterns and clause sets, with the proof that a clause set covers every value; the loader of included files |
| `crates/streamlog-check` | Well-formedness and the static semantics of §2; the elaboration of operator notation into the program that runs |
| `crates/streamlog-psi` | The reference machine, its validator, exhaustive exploration, test mode |
| `crates/streamlog-harness` | The controlled and the uncontrolled harness of §5, independent of the machine |
| `crates/streamlog-gen` | Generators of well-typed programs |
| `crates/streamlog-pim` | The parallel runtime: compiled programs, tasks, scheduler, wake protocol, test mode |
| `crates/streamlog-delta` | The bulk engine: batcher, device contract, the `cpu` and `cores` devices, kernels, `ext(p)` on a device, device conformance tests |
| `crates/streamlog-devices` | The GPU devices (Metal, OpenCL, CUDA), the Neural Engine through Core ML (`ane`), `xpu`, and the pool of threads of `cores` |
| `crates/streamlog-host` | **The interface for hosts in Rust**, the one crate that is meant for others: programs, runs, values, queries, and the services of the module `host` |
| `crates/streamlog` | The command line |
| `crates/streamlog-web` | The checker and the reference machine for the browser, as `check`, `ref run` and `ref explore` give them |
| `conformance/` | Every normative example and case of the specification as a file, with this implementation's contract and notation cases; see its README |
| `corpus/` | The compatibility corpus: accepted programs with the traces they may show, to which every version from Beta on is held; see its README |
| `examples/` | The classic programs of 0.2 and the programs of 0.4, and in `knowledge/` those of 0.3 and 0.4 with their data, each with its trace; see its README |
| `apps/` | Applications that use StreamLog as somebody outside would: a gate for the tool calls of AI agents, and authorization models of OpenFGA with reasons; see its README |
| `experiments/` | `lowering/`: type checkers written from the specification alone; `outside-check/`: a check of StreamLog by another model, with the results so far |
| `public-data/` | Three programs of 0.3 on public data sets at pinned releases, and the script that fetches those whose licences keep them out of the repository |
| `lib/tests/` | The tests that hold the standard library to its answers; its modules lie in `crates/streamlog-syntax/lib/` |
| `proofs/` | The Lean 4 development; its README maps §4 of the specification to the proofs |
| `docs/` | The documentation, by what a reader wants; [`docs/README.md`](../README.md) lists every page. `guides/`: first steps, coming from another language, running programs. `language/`: what the language has, and its concrete syntax. `reference/`: commands, queries, files, library, host interface, tests, diagnostics, and what is promised. `performance/`: choosing a form that is fast, and the measurements. `integrations/`: Rust, Claude Code, the workspace server, the browser, an editor. `implementation/`: building, this page, the device contract. `verification/`: what is proved and what is tested. `white-paper.md`: the whole in one paper, for researchers. `credits.md`: whose work it rests on. `syntax.md` is a signpost for the messages of older versions |
| `web/` | The browser page, its worker and the glue to the WebAssembly module; `build.sh` builds the module, `test.js` and `selftest.sh` test it |
| `editors/` | Syntax highlighting: TextMate grammars of both syntaxes, as an extension that Visual Studio Code loads from the directory |
| `.claude/skills/` | Claude Code skills for developers of StreamLog applications; `.claude/.claude-plugin/` makes them the plugin `streamlog` |
| `.claude-plugin/` | The plugin marketplace of this repository |
| `.github/workflows/` | Continuous integration on Linux, macOS and Windows, and the build of release binaries |
| `.github/ISSUE_TEMPLATE/` | The forms for a new issue |
| `CONTRIBUTING.md` | Where to report, ask and propose something, and what a change to the code has to keep |
| `SECURITY.md` | What to report in private and how, and what a StreamLog program can do |
| `THIRD-PARTY-NOTICES.txt` | The software of others that StreamLog uses, and what of it is in a build |
