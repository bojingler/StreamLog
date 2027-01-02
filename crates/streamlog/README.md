# streamlog

The command line of [StreamLog](https://github.com/bojingler/StreamLog), a small language in which rules decide and tasks act: logic as in Prolog
and Datalog, asked by concurrent tasks that talk over channels, in the tradition of the Fifth Generation project and its language KL1. It is
for study, teaching and experiment; [what for, and what not](https://github.com/bojingler/StreamLog#what-it-is-good-for-and-what-not).

```
cargo install streamlog --version 1.0.0-beta.34
```

It needs Rust 1.85 and no other crate. Ready-made programs for macOS, Linux and Windows are with the
[releases](https://github.com/bojingler/StreamLog/releases).

```
:- data node = a | b | c | d.
:- ext report : ch(set(node)).

:- table edge(-node, -node) = {(a,b), (b,c), (c,d)}.
:- pred path(-node, -node).
path(X, Y) :- edge(X, Y).
path(X, Y) :- edge(X, Z), path(Z, Y).

main :- S = @gpu all(Y : path(a, Y)), report ! S.
```

In a file `reach.kl1`:

| Command | What it does |
| --- | --- |
| `streamlog check reach.kl1` | checks types, modes and the use of promises |
| `streamlog run reach.kl1` | runs it on the parallel runtime: `report!{b,c,d}` |
| `streamlog ref run reach.kl1` | runs it on the reference machine, one rule of the specification at a time |
| `streamlog query reach.kl1` | asks it queries at a prompt |
| `streamlog devices` | lists the devices for bulk queries on this machine |
| `streamlog mcp` | serves a workspace to an assistant over the Model Context Protocol |

This is a beta. The language is settled: a program that this version accepts is accepted by every later one, and means
the same, unless it was accepted by mistake, against the specification.

Something wrong, missing or unclear? Please
[say so](https://github.com/bojingler/StreamLog/issues/new/choose), or
[ask](https://github.com/bojingler/StreamLog/discussions).

To learn it: [first steps](https://github.com/bojingler/StreamLog/blob/main/docs/guides/first-steps.md). To run
programs from Rust: [`streamlog-host`](https://crates.io/crates/streamlog-host).
