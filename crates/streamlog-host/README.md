# streamlog-host

Runs programs in [StreamLog](https://github.com/bojingler/StreamLog) from a host in Rust. StreamLog is a concurrent
logic language in the tradition of the Fifth Generation project and its language KL1: tasks that communicate over
channels, logic variables, encapsulated search, and bulk queries that may run on a GPU.

```toml
[dependencies]
streamlog-host = "=1.0.0-beta.25"
```

A program talks to the outside through its environment channels alone. This crate is that outside:

```rust
use streamlog_host::{Event, Options, Outcome, Program, Syntax};

fn main() -> Result<(), streamlog_host::Error> {
    let program = Program::from_text(
        ":- ext name : ch(string), greeting : ch(string).
         main :- name ? N, once string::concat(\"Hello, \", N, G), greeting ! G.",
        Syntax::Kl1,
    )?;
    let run = program.start(Options::new())?;
    for event in run.events() {
        match event {
            Event::Waiting => run.offer("name", "world")?,
            Event::Output(channel, value) => println!("{channel}: {value}"), // greeting: "Hello, world"
            Event::Halted(outcome) => assert_eq!(outcome, Outcome::Completed),
            other => panic!("{other:?}: {}", run.report()),
        }
    }
    Ok(())
}
```

- **Programs** are read and checked before they run; an error names the place in the program and the reason.
- **Runs** work on their own threads. The host takes events, offers inputs, and stops a run when it likes.
- **Queries** give their answers one at a time: `Program::ask`.
- **Clock, files and network** are closed to a program until the host opens them: `Services`.
- **Devices**: bulk queries run on all cores, or on a GPU over Metal, CUDA or OpenCL. No SDK is needed to build it; CUDA needs NVIDIA's
  run-time compiler, NVRTC, when it runs.

It needs Rust 1.85 and nothing but the other crates of StreamLog, which are its inside.

## This is a beta

The language is settled: a program that this version accepts is accepted by every later one, and means the same, unless it was accepted by mistake, against
the specification. The
interface of this crate may still change until `1.0.0`, and the
[changelog](https://github.com/bojingler/StreamLog/blob/main/CHANGELOG.md) says so when it does; `=` in front of the
version keeps an update from surprising you. From `1.0.0` on it follows semantic versioning. What you miss in it, or
trip over, is best said [now](https://github.com/bojingler/StreamLog/issues).

To learn the language: [first steps](https://github.com/bojingler/StreamLog/blob/main/docs/guides/first-steps.md), or
[in the browser](https://bojingler.github.io/StreamLog/), with nothing installed.
