//! The two things the command line asks of the system that the standard library has not: the
//! request to end a process from outside, and the end of a call that is blocked on a socket
//! ([`unblock`]).
//!
//! The request to end is SIGTERM and SIGINT (Ctrl-C) on Unix, Ctrl-C and Ctrl-Break in a
//! console of Windows.
//!
//! Without a handler the system ends the process at once. A process that wants to end by
//! itself, and to say what it did, calls [`listen`] once and looks at [`asked`] wherever it
//! may stop. The handler only notes the request, so nothing is interrupted.
//!
//! A second request of the same kind ends the process at once, as without a handler: a
//! process that does not come to an end can still be ended by the same key or command. A
//! signal that the process was started with ignoring (`nohup`, a job in the background of a
//! shell without job control) stays ignored.

use std::net::TcpStream;
use std::sync::atomic::{AtomicI32, Ordering};

/// The request noted last, by its number on the system; 0 if there was none.
static ASKED: AtomicI32 = AtomicI32::new(0);

/// From now on a request to end is noted instead of ending the process.
pub fn listen() {
    system::listen();
}

/// The request to end that came, by the name the system gives it, if one came.
pub fn asked() -> Option<&'static str> {
    match ASKED.load(Ordering::SeqCst) {
        0 => None,
        n => Some(system::name(n)),
    }
}

/// Ends the reads and writes that other threads are blocked in on this connection, after it was
/// shut down in both directions, so that they are not begun again. On Unix the shutdown does
/// that by itself. On Windows a call that was blocked before the shutdown goes on until the
/// other side does something, or for the two minutes that the system keeps a half-closed
/// connection. A thread may enter its call just now, so whoever waits for one repeats this.
pub fn unblock(connection: &TcpStream) {
    system::unblock(connection);
}

#[cfg(unix)]
mod system {
    use super::{ASKED, Ordering, TcpStream};
    use std::ffi::{c_int, c_void};

    // The numbers are the same on every Unix that Rust runs on.
    const SIGINT: c_int = 2;
    const SIGTERM: c_int = 15;
    /// The dispositions `SIG_DFL` and `SIG_IGN`: the addresses 0 and 1.
    const DEFAULT: *const c_void = std::ptr::null();
    const IGNORE: *const c_void = std::ptr::without_provenance(1);

    unsafe extern "C" {
        /// Sets what a signal does and returns what it did: a disposition above, or the
        /// address of a function that takes the signal's number.
        unsafe fn signal(number: c_int, action: *const c_void) -> *const c_void;
    }

    /// Notes the signal, and lets the next one of its kind act as the system does by itself.
    extern "C" fn note(number: c_int) {
        ASKED.store(number, Ordering::SeqCst);
        // SAFETY: `signal` may be called in a handler (POSIX lists it as safe there), and
        // the default disposition is valid for every signal that has a handler.
        unsafe { signal(number, DEFAULT) };
    }

    pub fn listen() {
        let note = note as extern "C" fn(c_int) as *const c_void;
        for number in [SIGINT, SIGTERM] {
            // SAFETY: `note` is a function that takes the signal's number, and it does only
            // what a handler may do: it writes an atomic number and calls `signal`.
            let before = unsafe { signal(number, note) };
            if before == IGNORE {
                // SAFETY: the disposition the signal had.
                unsafe { signal(number, IGNORE) };
            }
        }
    }

    pub fn name(number: i32) -> &'static str {
        if number == SIGINT { "SIGINT" } else { "SIGTERM" }
    }

    pub fn unblock(_: &TcpStream) {}
}

#[cfg(windows)]
mod system {
    use super::{ASKED, Ordering, TcpStream};
    use std::ffi::c_void;
    use std::os::windows::io::AsRawSocket;

    const CTRL_BREAK: u32 = 1;

    type Handler = unsafe extern "system" fn(u32) -> i32;

    #[link(name = "kernel32")]
    unsafe extern "system" {
        /// Adds a function that the system calls, on a thread of its own, for an event of
        /// the console; it returns whether it has dealt with the event.
        unsafe fn SetConsoleCtrlHandler(handler: Option<Handler>, add: i32) -> i32;

        /// Cancels what this process has asked of a file or a socket and is not done yet, on
        /// whatever thread: one operation, or with no operation named, all of them. It returns
        /// whether there was one.
        unsafe fn CancelIoEx(file: *mut c_void, operation: *mut c_void) -> i32;
    }

    /// Notes the first Ctrl-C or Ctrl-Break; leaves a second one, and every other event (the
    /// console closes, the user logs off), to the system, which ends the process.
    unsafe extern "system" fn note(event: u32) -> i32 {
        if event > CTRL_BREAK {
            return 0;
        }
        let first = ASKED.compare_exchange(0, event as i32 + 1, Ordering::SeqCst, Ordering::SeqCst);
        i32::from(first.is_ok())
    }

    pub fn listen() {
        // SAFETY: `note` has the type of a handler and only exchanges an atomic number. A
        // process without a console gets no events, and the call does no harm there.
        unsafe { SetConsoleCtrlHandler(Some(note), 1) };
    }

    pub fn name(number: i32) -> &'static str {
        if number == CTRL_BREAK as i32 + 1 { "Ctrl-Break" } else { "Ctrl-C" }
    }

    pub fn unblock(connection: &TcpStream) {
        let socket = std::ptr::without_provenance_mut(connection.as_raw_socket() as usize);
        // SAFETY: the socket is open as long as `connection` is borrowed, and a cancelled
        // operation returns an error to the thread that asked for it, which holds its buffer
        // until then.
        unsafe { CancelIoEx(socket, std::ptr::null_mut()) };
    }
}

/// On a system without either, a request ends the process as it always does.
#[cfg(not(any(unix, windows)))]
mod system {
    use super::TcpStream;

    pub fn listen() {}

    pub fn unblock(_: &TcpStream) {}

    pub fn name(_: i32) -> &'static str {
        "a request"
    }
}
