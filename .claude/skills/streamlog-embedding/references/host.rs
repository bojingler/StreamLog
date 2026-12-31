//! A host that runs a StreamLog program in-process: it feeds inputs to the program's
//! environment channel `inp` whenever the run waits for them, and prints what the
//! program sends: each input plus the number of inputs before it (`5`, `7`, `9` for the
//! inputs 5, 6, 7). Then it asks the same program a query.

use std::process::ExitCode;
use streamlog_host::{Error, Event, Options, Outcome, Program, Stop, Syntax};

const PROGRAM: &str = "
:- ext inp : ch(int).
:- ext out : ch(int).
:- pred double(+int, -int).
double(X, Y) :- Y = 2 * X.
:- proc loop(+int).
loop(N) :- inp ? X, out ! X + N, loop(N + 1).
main :- loop(0).
";

/// Runs the program with these inputs. The status is that of `streamlog run`, but for one: here the end of the inputs is
/// a success, and `streamlog run` gives 4.
fn run(program: &Program, inputs: &[i64]) -> Result<u8, Error> {
    let mut options = Options::new();
    // Optional: the device that computes bulk queries, instead of the cores of the CPU.
    if let Ok(device) = std::env::var("STREAMLOG_DEVICE") {
        options = options.device(device);
    }
    let run = program.start(options)?;
    let mut inputs = inputs.iter();
    let mut errors = false;
    // Every event as it comes, until the run is over.
    for event in run.events() {
        match event {
            // The program sent a value. Turn it into a type of Rust, or print it as it is.
            Event::Output(channel, value) if channel == "out" => println!("{}", i64::try_from(value)?),
            Event::Output(channel, value) => println!("{channel}!{value}"),
            // Nothing moves without an input: give the next one, or end the run.
            Event::Waiting => match inputs.next() {
                Some(n) => run.offer("inp", *n)?,
                None => run.stop(),
            },
            // A task failed. The others go on.
            Event::Error(error) => {
                errors = true;
                eprintln!("a task failed: {error}");
            }
            Event::Halted(Outcome::Completed) => return Ok(if errors { 1 } else { 0 }),
            Event::Halted(Outcome::Deadlocked) => {
                eprint!("{}", run.report());
                return Ok(if errors { 3 } else { 2 });
            }
            // We ended it ourselves, when the inputs had run out.
            Event::Stopped(Stop::Asked) => return Ok(0),
            Event::Stopped(why) => {
                eprintln!("{why:?}");
                // A limit is 5; a fault of StreamLog itself is 70.
                return Ok(if matches!(why, Stop::Limit(_)) { 5 } else { 70 });
            }
            // `Event` may get further cases: whoever lists them needs one for the rest.
            other => eprintln!("{other:?}"),
        }
    }
    Ok(0)
}

fn main() -> ExitCode {
    let result = Program::from_text(PROGRAM, Syntax::Kl1).and_then(|program| {
        let status = run(&program, &[5, 6, 7])?;
        for answer in program.ask("double(21, X)")? {
            println!("{answer}");
        }
        Ok(status)
    });
    match result {
        Ok(status) => ExitCode::from(status),
        // The messages of the checker, each with its place and the line of the source.
        Err(why) => {
            eprintln!("{why}");
            ExitCode::from(65)
        }
    }
}
