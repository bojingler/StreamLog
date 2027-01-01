# Reporting, asking and contributing

StreamLog is in beta, and what helps it most is hearing from people who try it. You need no fix and no finished
analysis: *I expected this, and that happened* is a good report.

| You have | Go to |
| --- | --- |
| a crash, a wrong answer, a program refused or accepted by mistake, a mistake in a text | [a new issue](https://github.com/bojingler/StreamLog/issues/new/choose) |
| something missing, awkward or surprising in `streamlog-host` | [a new issue](https://github.com/bojingler/StreamLog/issues/new/choose), soon: with `1.0.0` its interface is frozen |
| something you made with StreamLog, however small | [Show and tell](https://github.com/bojingler/StreamLog/discussions/categories/show-and-tell): `1.0.0` waits for the first of these ([`ROADMAP.md`](ROADMAP.md), *Decided*, item 50) |
| a question | [Q&A](https://github.com/bojingler/StreamLog/discussions/categories/q-a) |
| an idea, for the language too | [Ideas](https://github.com/bojingler/StreamLog/discussions/categories/ideas) |
| a problem that somebody could use against somebody else | in private: [`SECURITY.md`](SECURITY.md) |

## A good report

- **The version**: what `streamlog --version` prints.
- **The program**, as small as you can make it, with its input and the command.
- **What happened and what you expected.** If the run depends on the order of things, say how often it happens.

If you can't share the program, describe it. If you don't know whether it is a mistake, ask.

A useful check: `streamlog ref run` runs a program on the reference machine, which follows the specification rule by
rule. If `streamlog run` shows an outcome that the reference machine cannot reach, that is a mistake of ours. A program with
several possible outcomes may show another one each time; `streamlog ref explore` lists them all for a small program.

## What can change

- **The language is settled** since `1.0.0-beta.1`: a program that a version accepts is accepted by every later one and means
  the same. So extensions of the language wait until after `1.0.0`. Ideas for them are welcome now.
- **The specification** is its author's text, and open for corrections again since 2027-01-01. A place where it is wrong or can be read in two
  ways is worth an issue: it is recorded in [`spec/ERRATA.md`](spec/ERRATA.md). You need not know the program to find one, and it is better not to:
  readers who had only the text found the last three ([one](experiments/lowering/RESULTS.md), [two](experiments/outside-check/TRIAL.md)). If you want to try it with a
  model of your choice, there is a [package](experiments/outside-check/owner/README.md) for that.
- **`streamlog-host`** may change until `1.0.0`. The other crates are the inside and change at any time.

## Code

- **A small correction** is welcome as a pull request right away: a mistake with a test that shows it, a
  message, a text.
- **Anything larger** starts as an issue, before you put work into it, so that we can agree on whether and how.

What a change has to keep, and what continuous integration checks on Linux, macOS and Windows:

```
cargo fmt --all --check
cargo clippy --workspace --all-targets -- -D warnings
cargo test --workspace
```

- Rust 1.85 builds it, and no crate from outside comes in.
- `unsafe` stays in the four crates that have it (`streamlog-devices`, `streamlog-memory`, `streamlog-signal`,
  `streamlog-web`).
- A new behaviour has a test that fails without it, and the texts that describe it change with it: README, `docs/`, the skills
  in `.claude/skills/` (*What moves with what*, below). [`docs/implementation/building.md`](docs/implementation/building.md) says more.
- The records of the [compatibility corpus](corpus/README.md) are never edited. If one of them fails, the change is wrong.

## What moves with what

A page that no longer says what the program does is a mistake like any other. `cargo test -p streamlog --test documents --test skills` finds what a test can find: programs that no
longer run, links that lead nowhere, commands, options, statuses, devices and built-ins that a page lacks or invents, a way of evaluation without an example, a rule that the
specification doesn't have. What a sentence means, only a reader sees. So look at these pages when you change these sources:

| You change | Look at |
| --- | --- |
| `crates/streamlog-syntax/src` | `docs/language/syntax.md`, `editors/vscode/syntaxes`, `.claude/skills/streamlog-programming/references/syntax.md` |
| `crates/streamlog-syntax/lib` | `docs/reference/standard-library.md`, `.claude/skills/streamlog-programming/references/syntax.md` |
| `crates/streamlog-core/src/builtin.rs` | `docs/reference/standard-library.md`, `.claude/skills/streamlog-programming/references/syntax.md` |
| `crates/streamlog-check/src` | `docs/reference/diagnostics.md`, `.claude/skills/streamlog-programming/references/rejections.md` |
| `crates/streamlog-psi/src` | `docs/reference/testing.md`, `docs/verification/README.md` |
| `crates/streamlog-pim/src` | `docs/reference/cli.md`, `docs/language/README.md`, `docs/verification/README.md` |
| `crates/streamlog-delta/src` | `docs/performance/choosing-a-form.md`, `docs/reference/queries.md`, `docs/implementation/device-contract.md`, `.claude/skills/streamlog-bulk-queries/SKILL.md` |
| `crates/streamlog-devices/src` | `docs/implementation/device-contract.md`, `docs/guides/running.md`, `.claude/skills/streamlog-bulk-queries/SKILL.md` |
| `crates/streamlog-host/src` | `docs/integrations/rust.md`, `docs/reference/host-protocol.md`, `crates/streamlog-host/README.md`, `.claude/skills/streamlog-embedding/SKILL.md` |
| `crates/streamlog/src` | `docs/reference/cli.md`, `docs/reference/queries.md`, `docs/reference/testing.md`, `docs/reference/files.md`, `.claude/skills/streamlog-run-and-test/SKILL.md` |
| `crates/streamlog/src/mcp` | `docs/integrations/workspace-server.md`, `docs/integrations/claude-code.md`, `.claude/skills/streamlog-run-and-test/SKILL.md` |
| `crates/streamlog-web/src` | `docs/integrations/browser.md`, `web/index.html` |
| `tools` | `docs/integrations/souffle.md`, `public-data/souffle/README.md` |
| `proofs/StreamLog` | `proofs/README.md`, `docs/verification/README.md` |
| `spec` | `conformance/coverage/README.md`, `docs/README.md`, `docs/verification/README.md` |
| `conformance` | `conformance/README.md`, `docs/verification/README.md` |
| `experiments` | `docs/verification/README.md` |
| `apps/gate`, `apps/openfga`, `apps/common` | `apps/README.md`, `apps/gate/README.md`, `apps/openfga/README.md` |
| `.github/workflows` | `docs/implementation/building.md` |

`README.md`, `docs/README.md` and `CHANGELOG.md` belong to every change that somebody can notice.

Your contribution comes under the license of the project, [MIT](LICENSE).
