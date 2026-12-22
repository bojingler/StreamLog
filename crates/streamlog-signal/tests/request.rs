//! A request to end, delivered by the system to a process of its own: this test program,
//! started again as the child that listens. SIGTERM on Unix, Ctrl-Break on Windows (which
//! can be sent to one group of processes, unlike Ctrl-C).

use std::io::{BufRead, BufReader};
use std::process::{Child, Command, Stdio};
use std::time::{Duration, Instant};

const ROLE: &str = "STREAMLOG_SIGNAL_CHILD";

/// Not a test of its own: what the child does. `ends` when it is asked; `stays` does not.
#[test]
fn child() {
    let Ok(role) = std::env::var(ROLE) else { return };
    streamlog_signal::listen();
    assert_eq!(streamlog_signal::asked(), None);
    println!("\nlistening");
    let start = Instant::now();
    while start.elapsed() < Duration::from_secs(20) {
        if let Some(by) = streamlog_signal::asked().filter(|_| role == "ends") {
            println!("\nasked by {by}");
            std::process::exit(7);
        }
        std::thread::sleep(Duration::from_millis(5));
    }
}

fn start(role: &str) -> (Child, impl Iterator<Item = String>) {
    let mut command = Command::new(std::env::current_exe().unwrap());
    command.args(["child", "--exact", "--nocapture"]).env(ROLE, role).stdout(Stdio::piped());
    #[cfg(windows)]
    {
        use std::os::windows::process::CommandExt;
        const CREATE_NEW_PROCESS_GROUP: u32 = 0x200;
        command.creation_flags(CREATE_NEW_PROCESS_GROUP);
    }
    let mut child = command.spawn().unwrap();
    let mut lines = BufReader::new(child.stdout.take().unwrap()).lines().map_while(Result::ok);
    assert!(lines.any(|l| l == "listening"), "the child did not start");
    (child, lines)
}

#[cfg(unix)]
fn ask(child: &Child) {
    assert!(Command::new("kill").args(["-TERM", &child.id().to_string()]).status().unwrap().success());
}

#[cfg(windows)]
fn ask(child: &Child) {
    #[link(name = "kernel32")]
    unsafe extern "system" {
        unsafe fn GenerateConsoleCtrlEvent(event: u32, group: u32) -> i32;
    }
    const CTRL_BREAK_EVENT: u32 = 1;
    // SAFETY: the call takes two numbers; the child leads a group of its own.
    let sent = unsafe { GenerateConsoleCtrlEvent(CTRL_BREAK_EVENT, child.id()) };
    assert_ne!(sent, 0, "{}", std::io::Error::last_os_error());
}

#[test]
fn a_request_is_noted_and_the_process_ends_by_itself() {
    let (mut child, mut lines) = start("ends");
    ask(&child);
    let name = if cfg!(windows) { "Ctrl-Break" } else { "SIGTERM" };
    assert!(lines.any(|l| l == format!("asked by {name}")), "nothing was noted");
    assert_eq!(child.wait().unwrap().code(), Some(7));
}

#[test]
fn a_second_request_ends_a_process_that_stays() {
    let (mut child, _lines) = start("stays");
    ask(&child);
    std::thread::sleep(Duration::from_millis(300));
    assert!(child.try_wait().unwrap().is_none(), "the first request ended it");
    let asked = Instant::now();
    ask(&child);
    let status = child.wait().unwrap();
    assert!(asked.elapsed() < Duration::from_secs(10), "{:?}", asked.elapsed());
    assert!(!status.success(), "{status}");
    #[cfg(unix)]
    assert_eq!(std::os::unix::process::ExitStatusExt::signal(&status), Some(15));
}
