# Reporting, asking and contributing

StreamLog is in beta, and what helps it most is hearing from people who try it. You need no fix and no finished
analysis: *I expected this, and that happened* is a good report.

| You have | Go to |
| --- | --- |
| a crash, a wrong answer, a program refused or accepted by mistake, a mistake in a text | [a new issue](https://github.com/bojingler/StreamLog/issues/new/choose) |
| something missing, awkward or surprising in `streamlog-host` | [a new issue](https://github.com/bojingler/StreamLog/issues/new/choose), soon: with `1.0.0` its interface is frozen |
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

- **The language is closed** since `1.0.0-beta.1`: a program that a version accepts is accepted by every later one and means
  the same. So extensions of the language wait until after `1.0.0`. Ideas for them are welcome now.
- **The specification** is its author's text. A place where it is wrong or can be read in two ways is worth an issue: it is
  recorded in [`spec/ERRATA.md`](spec/ERRATA.md).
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
  in `.claude/skills/`. The README says more under [*Building and testing*](README.md#building-and-testing).
- The records of the [compatibility corpus](corpus/README.md) are never edited. If one of them fails, the change is wrong.

Your contribution comes under the license of the project, [MIT](LICENSE).
