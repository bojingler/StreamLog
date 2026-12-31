//! Run StreamLog programs from a host in Rust.
//!
//! StreamLog is a concurrent logic language: `docs/guides/first-steps.md` in its repository introduces it. A program
//! talks to the outside through its environment channels (`ext`) alone. This crate lets a program in Rust be that
//! outside:
//!
//! ```
//! use streamlog_host::{Event, Options, Outcome, Program, Syntax};
//!
//! let program = Program::from_text(
//!     ":- ext name : ch(string), greeting : ch(string).
//!      main :- name ? N, once string::concat(\"Hello, \", N, G), greeting ! G.",
//!     Syntax::Kl1,
//! )?;
//! let run = program.start(Options::new())?;
//! for event in run.events() {
//!     match event {
//!         Event::Waiting => run.offer("name", "world")?,
//!         Event::Output(channel, value) => assert_eq!(format!("{channel} {value}"), "greeting \"Hello, world\""),
//!         Event::Halted(outcome) => assert_eq!(outcome, Outcome::Completed),
//!         other => panic!("{other:?}: {}", run.report()),
//!     }
//! }
//! # Ok::<(), streamlog_host::Error>(())
//! ```
//!
//! | To | use |
//! | --- | --- |
//! | read and check a program | [`Program`] |
//! | run it, read what it sends, give it inputs | [`Program::start`], [`Options`], [`Run`], [`Event`] |
//! | ask it a query and take the answers | [`Program::ask`], [`Answers`] |
//! | make values and look into them | [`Value`], [`View`], [`Program::construct`] |
//! | let it use the clock, files, or the network | [`Services`] |
//!
//! # What is promised
//!
//! This is a beta: until `1.0.0` the interface may still change, and the CHANGELOG says so when it does. From
//! `1.0.0` on this crate follows [semantic versioning](https://semver.org): a host that compiles with one `1.x`
//! compiles with every later one, and means the same. The oldest Rust it needs, 1.85 today, may rise with a minor
//! version. Not promised are speed, memory, and the wording of messages and reports.
//!
//! What a program means is promised by the language itself (`docs/integrations/rust.md`, *What is promised*).
//!
//! The other crates of StreamLog are its inside. They may change with every version, and so may everything in this one
//! that these pages do not show.

#![deny(missing_docs)]

/// The example of the front page on crates.io, compiled and run with the tests.
#[cfg(doctest)]
#[doc = include_str!("../README.md")]
struct FrontPage;

mod answers;
mod error;
#[doc(hidden)]
pub mod inside;
mod options;
mod program;
mod run;
mod value;

pub use answers::{Answer, Answers, Found};
pub use error::{Error, Message};
pub use options::{Options, Services};
pub use program::{Program, Syntax};
pub use run::{Channel, Event, Events, Outcome, Run, Stop};
pub use value::{Integer, Items, Value, View};
