# Guides

For programmers who know a related language: each idiom of theirs with its StreamLog
form, or the reason why it has none. Every program in them is complete, and the
repository's test suite runs it on both machines and holds it to the events it states
(`crates/streamlog/tests/skills.rs`).

| Guide | For |
| --- | --- |
| [from-prolog.md](from-prolog.md) | Prolog: modes and types, `findall` and `setof`, cut, negation, `is`, assert, I/O |
| [from-kl1.md](from-kl1.md) | KL1, GHC and Flat GHC: guards, streams, shared variables, merge, shoen, search |
| [from-actors.md](from-actors.md) | Erlang, Akka, goroutines: mailboxes, request and reply, futures, supervision, stopping |
| [from-datalog.md](from-datalog.md) | Datalog: tables, rules, bottom-up queries on the CPU and on devices, aggregates |

The language itself is described in [`../syntax.md`](../syntax.md); the specification is
[`../../spec/foundation_specification.md`](../../spec/foundation_specification.md).
