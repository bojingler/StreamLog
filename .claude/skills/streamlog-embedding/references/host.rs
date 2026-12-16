//! A host that runs a StreamLog program in-process: it feeds inputs to the program's
//! environment channel `inp` whenever the run waits for them, and prints what the
//! program sends on its environment channels: each input plus the number of inputs
//! before it (`5`, `7`, `9` for the inputs 5, 6, 7).

use std::process::ExitCode;
use streamlog_core::{Label, Outcome, Symbol};
use streamlog_pim::{Config, Event, Machine, Stop};
use streamlog_syntax::{Syntax, load, parse_value};

const PROGRAM: &str = "
:- ext inp : ch(int).
:- ext out : ch(int).
:- proc loop(+int).
loop(N) :- inp ? X, out ! X + N, loop(N + 1).
main :- loop(0).
";

fn main() -> ExitCode {
    // Parse (KL1-flavoured syntax here; Syntax::Formal for .sl), type-check, and expand
    // the operators (`X + N`) into calls of the built-ins.
    let mut prog = match load(PROGRAM, Syntax::Kl1) {
        Ok(prog) => prog,
        Err(diags) => {
            for d in diags {
                eprintln!("{d}");
            }
            return ExitCode::from(65);
        }
    };
    if let Err(errors) = streamlog_check::elaborate(&mut prog) {
        for e in errors {
            eprintln!("{e}");
        }
        return ExitCode::from(65);
    }
    // Compile: ext(p) of the GPU-eligible predicates is computed here, on the CPU.
    let code = match streamlog_pim::load(&prog) {
        Ok(code) => code,
        Err(why) => {
            eprintln!("{why}");
            return ExitCode::from(70);
        }
    };
    // Optional: evaluate the batches of `@gpu all` on a device instead of `cpu`.
    let mut config = Config::default();
    if let Ok(device) = std::env::var("STREAMLOG_DEVICE") {
        match streamlog_devices::engine(&device, &code.extensions(), code.instances()) {
            Ok(engine) => config.engine = Some(engine),
            Err(why) => {
                eprintln!("device {device}: {why}");
                return ExitCode::from(69);
            }
        }
    }

    let mut machine = Machine::start(code, config);
    let inp = Symbol::new("inp");
    let mut inputs = ["5", "6", "7"].into_iter();
    loop {
        match machine.wait_event() {
            // `c!v` on an environment channel, or `err(e)`.
            Event::Label(label @ Label::Out(..)) => println!("{label}"),
            Event::Label(label) => eprintln!("{label}"),
            // Nothing can move without the environment: offer the next input, or stop.
            Event::Quiescent => match inputs.next() {
                Some(text) => {
                    let value = parse_value(&prog, text).expect("an int literal");
                    if let Err(why) = machine.offer(&inp, &value) {
                        eprintln!("input refused: {why}");
                    }
                }
                None => {
                    eprint!("no more input; {}", machine.interrupt());
                    return ExitCode::from(4);
                }
            },
            // Only a run started with a budget of transitions (`Config::budget`) pauses:
            // grant it more to go on.
            Event::Paused => machine.resume(100_000),
            Event::Halt(Outcome::Completed) => return ExitCode::SUCCESS,
            Event::Halt(Outcome::Deadlocked) => {
                eprint!("{}", machine.deadlock_report());
                return ExitCode::from(2);
            }
            Event::Stopped(Stop::Resource(why)) => {
                eprintln!("resource stop: {why}");
                return ExitCode::from(5);
            }
            Event::Stopped(Stop::Fault(why)) => {
                eprintln!("internal error: {why}");
                return ExitCode::from(70);
            }
        }
    }
}
