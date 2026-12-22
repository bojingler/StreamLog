//! What the tests with real sockets share: a program that listens, started as a process of its
//! own, and clients that talk to it in lines.

// Each test program that includes this uses a part of it.
#![allow(dead_code)]

use std::io::{BufRead, BufReader, Read, Write};
use std::net::TcpStream;
use std::path::PathBuf;
use std::process::{Child, Command, Stdio};
use std::time::Duration;

/// The ways to run a program: the runtime with either way of offering inputs, and the
/// reference machine.
pub const WAYS: [&[&str]; 3] = [&["run"], &["run", "--inputs", "eager"], &["ref", "run"]];

/// Writes a program to a file of its own and returns the path.
pub fn program(file: &str, src: &str) -> String {
    let path = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(file);
    std::fs::write(&path, src).unwrap();
    path.to_str().expect("a UTF-8 path").to_string()
}

pub fn command(way: &[&str], file: &str, options: &[&str]) -> Command {
    let commands = way.iter().take_while(|a| !a.starts_with("--")).count();
    let mut command = Command::new(env!("CARGO_BIN_EXE_streamlog"));
    command.args(&way[..commands]).arg(file).args(&way[commands..]).args(options);
    command.stdin(Stdio::null()).stdout(Stdio::piped()).stderr(Stdio::piped());
    command
}

/// A program that listens on a port the system chose and says so in its first line,
/// `at!"127.0.0.1:port"` or `log!listening("127.0.0.1:port")`.
pub struct Server {
    pub child: Child,
    pub out: Box<dyn BufRead + Send>,
    pub port: u16,
}

impl Server {
    pub fn start(way: &[&str], file: &str, options: &[&str]) -> Server {
        Server::start_with(way, file, options, Stdio::null())
    }

    /// The same, with a standard input.
    pub fn start_with(way: &[&str], file: &str, options: &[&str], input: Stdio) -> Server {
        let mut all = vec!["--allow-listen", "127.0.0.1:0"];
        all.extend_from_slice(options);
        let mut child = command(way, file, &all).stdin(input).spawn().unwrap();
        let mut out = Box::new(BufReader::new(child.stdout.take().unwrap()));
        let mut line = String::new();
        out.read_line(&mut line).unwrap();
        let port =
            line.trim_end().trim_end_matches(['"', ')']).rsplit(':').next().and_then(|p| p.parse().ok());
        let Some(port) = port else {
            let mut told = String::new();
            child.stderr.take().unwrap().read_to_string(&mut told).unwrap();
            panic!("{way:?}: no address in {line:?}\n{told}");
        };
        Server { child, out, port }
    }

    pub fn client(&self) -> Client {
        Client::of(self.port)
    }

    pub fn line(&mut self) -> String {
        let mut line = String::new();
        self.out.read_line(&mut line).unwrap();
        line.trim_end().to_string()
    }

    /// Its status, the lines it had still to say, and its diagnostics.
    pub fn end(mut self) -> (Option<i32>, String, String) {
        let (mut out, mut err) = (String::new(), String::new());
        self.out.read_to_string(&mut out).unwrap();
        self.child.stderr.take().unwrap().read_to_string(&mut err).unwrap();
        (self.child.wait().unwrap().code(), out, err)
    }
}

impl Drop for Server {
    fn drop(&mut self) {
        let _ = self.child.kill();
    }
}

pub struct Client(pub BufReader<TcpStream>);

impl Client {
    /// A connection to a server on this machine. An answer that takes 20 s fails the test.
    pub fn of(port: u16) -> Client {
        let stream = TcpStream::connect(("127.0.0.1", port)).unwrap();
        stream.set_read_timeout(Some(Duration::from_secs(20))).unwrap();
        Client(BufReader::new(stream))
    }

    pub fn say(&mut self, text: &str) {
        self.0.get_mut().write_all(text.as_bytes()).unwrap();
    }

    /// The next line; empty at the end.
    pub fn hear(&mut self) -> String {
        let mut line = String::new();
        self.0.read_line(&mut line).unwrap();
        line
    }

    pub fn ask(&mut self, line: &str) -> String {
        self.say(line);
        self.hear()
    }

    /// The answer to a line; `None` if the connection ends before it, also if the other side
    /// closed it with something still unread, which shows as an error.
    pub fn try_ask(&mut self, line: &str) -> Option<String> {
        self.0.get_mut().write_all(line.as_bytes()).ok()?;
        let mut answer = String::new();
        match self.0.read_line(&mut answer) {
            Ok(_) => answer.ends_with('\n').then_some(answer),
            Err(e) if e.kind() == std::io::ErrorKind::WouldBlock => panic!("no answer to {line:?}"),
            Err(e) if e.kind() == std::io::ErrorKind::TimedOut => panic!("no answer to {line:?}"),
            Err(_) => None,
        }
    }
}

/// Output with nothing in it, for a server whose own output is read elsewhere.
pub fn nothing() -> Box<dyn BufRead + Send> {
    Box::new(std::io::empty())
}
