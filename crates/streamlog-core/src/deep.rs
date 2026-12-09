//! Running the passes over a program on a stack that its nesting cannot exhaust.
//!
//! Parsing, lowering, checking, compiling and printing a program recurse once per level of
//! its nesting. The parsers refuse a program that nests more than `MAX_NESTING` levels
//! (`streamlog_syntax`), and [`deep`] runs a pass on a thread whose stack holds that many
//! levels with room to spare, whatever the stack of the caller's thread. Terms built at run
//! time are not bounded by the nesting of the program; nothing that walks them recurses
//! (see [`crate::Term`]).

use std::cell::Cell;

/// The stack of the thread that [`deep`] starts: 256 MiB of address space, of which a pass
/// touches only what it uses. A level of nesting costs a pass a few kilobytes at most, so
/// the 10,000 levels a program may have fit several times over.
pub const DEEP_STACK: usize = 256 << 20;

thread_local! {
    static ON_DEEP_STACK: Cell<bool> = const { Cell::new(false) };
}

/// Runs `f` on a thread with a stack of [`DEEP_STACK`] bytes and returns its result. A
/// panic in `f` continues in the caller. On such a thread already, or if no thread can be
/// started, `f` runs on the current thread.
pub fn deep<R: Send, F: FnOnce() -> R + Send>(f: F) -> R {
    if ON_DEEP_STACK.with(Cell::get) {
        return f();
    }
    let mut job = Some(f);
    let outcome = std::thread::scope(|s| {
        let slot = &mut job;
        let started = std::thread::Builder::new()
            .name("streamlog-deep".into())
            .stack_size(DEEP_STACK)
            .spawn_scoped(s, move || {
                ON_DEEP_STACK.with(|on| on.set(true));
                slot.take().map(|f| f())
            });
        started.ok().map(|handle| handle.join())
    });
    match outcome {
        Some(Ok(Some(result))) => result,
        Some(Err(panic)) => std::panic::resume_unwind(panic),
        // The thread could not be started, so `f` has not run.
        Some(Ok(None)) | None => match job.take() {
            Some(f) => f(),
            None => unreachable!("a job that ran returned its result"),
        },
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn depth(n: u32) -> u32 {
        // A frame that the optimizer cannot fold away.
        let pad = std::hint::black_box([n; 64]);
        if n == 0 { pad[0] } else { 1 + depth(std::hint::black_box(n - 1)) }
    }

    #[test]
    fn a_deep_recursion_runs_on_the_deep_stack() {
        assert_eq!(deep(|| depth(200_000)), 200_000);
    }

    #[test]
    fn a_panic_continues_in_the_caller() {
        let caught = std::panic::catch_unwind(|| deep(|| panic!("inside")));
        assert!(caught.is_err());
    }

    #[test]
    fn nested_calls_stay_on_one_thread() {
        let outer = deep(|| (std::thread::current().id(), deep(|| std::thread::current().id())));
        assert_eq!(outer.0, outer.1);
    }
}
