# Guides

## First steps

For programmers who know no logic programming and no StreamLog: from a first line to a
server that several callers use at the same time, with programs that grow from page to page.

| Part | What it is about |
| --- | --- |
| [1. first-steps.md](first-steps.md) | Facts, questions, rules, modes, `once`, `if` and `all`, lists, input, tests |
| [2. first-steps-tasks.md](first-steps-tasks.md) | Tasks, futures and promises, channels, deadlock reports, `ref explore`, a task that fails |
| [3. first-steps-knowledge.md](first-steps-knowledge.md) | Tables from files, `tabled all`, `explain`, negation and counting, facts that change, devices |
| [4. first-steps-systems.md](first-steps-systems.md) | Channel ends, groups, the host and its permissions, time limits, a server on TCP |

## From a language you know

Each idiom of a related language with its StreamLog form, or the reason why it has none.

| Guide | For |
| --- | --- |
| [from-prolog.md](from-prolog.md) | Prolog: modes and types, `findall` and `setof`, cut, negation, `is`, assert, I/O |
| [from-kl1.md](from-kl1.md) | KL1, GHC and Flat GHC: guards, streams, shared variables, merge, shoen, search |
| [from-actors.md](from-actors.md) | Erlang, Akka, goroutines: mailboxes, request and reply, futures, supervision, stopping |
| [from-datalog.md](from-datalog.md) | Datalog: tables, rules, bottom-up queries on the CPU and on devices, aggregates |

Every program in the guides is complete, and the repository's test suite checks it, runs those that state their
events on both machines and holds them to these (`crates/streamlog/tests/skills.rs`). It runs
the commands of the first steps too, and compares what they print.

The language itself is described in [`../language/`](../language/README.md); the specification is
[`../../spec/foundation_specification.md`](../../spec/foundation_specification.md).
