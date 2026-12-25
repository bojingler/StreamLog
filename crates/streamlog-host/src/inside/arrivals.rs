//! Where a run waits for its environment: the lines of standard input and the news of the
//! network, each brought by threads of their own, in one place, so that a run that waits for
//! either wakes as soon as one of them comes.

use super::net::News;
use std::collections::VecDeque;
use std::io::{self, BufRead};
use std::sync::{Arc, Condvar, Mutex, MutexGuard, OnceLock, PoisonError};
use std::time::{Duration, Instant};

/// How many lines of standard input are read before the run has asked for them.
const AHEAD: usize = 1024;

#[derive(Default)]
struct State {
    lines: VecDeque<Line>,
    /// Standard input has ended: no further line comes.
    ended: bool,
    news: VecDeque<News>,
    /// Whoever waits for a line is to look at something else ([`Arrivals::poke`]).
    poked: bool,
    /// How many threads wait for something to arrive: they are woken, and nobody else is.
    awaited: usize,
}

/// What has arrived and was not yet taken.
#[derive(Default)]
pub struct Arrivals {
    /// Called when the network has news, for a run that does not wait here.
    pub on_news: OnceLock<Box<dyn Fn() + Send + Sync>>,
    state: Mutex<State>,
    /// Something arrived.
    came: Condvar,
    /// A line was taken: there is room for another.
    room: Condvar,
}

/// A line of input, or why it is none.
pub type Line = Result<String, String>;

/// The lines of an input, without their ends (LF or CR LF). A line that is not UTF-8 is an error
/// of its own, and the lines after it are read; a byte order mark at the start of the input is no
/// part of its first line.
pub fn lines_of(mut input: impl BufRead) -> impl Iterator<Item = Line> {
    let mut first = true;
    std::iter::from_fn(move || {
        let mut bytes = Vec::new();
        if input.read_until(b'\n', &mut bytes).ok()? == 0 {
            return None;
        }
        if bytes.last() == Some(&b'\n') {
            bytes.pop();
            if bytes.last() == Some(&b'\r') {
                bytes.pop();
            }
        }
        if std::mem::take(&mut first) && bytes.starts_with("\u{FEFF}".as_bytes()) {
            bytes.drain(..3);
        }
        Some(
            String::from_utf8(bytes)
                .map_err(|e| format!("`{}` is not UTF-8", String::from_utf8_lossy(e.as_bytes()).trim())),
        )
    })
}

/// The next line of input, if it came in time.
pub enum Next {
    Line(Line),
    /// None came in time, or the network brought something first.
    NotYet,
    End,
}

impl Arrivals {
    fn state(&self) -> MutexGuard<'_, State> {
        self.state.lock().unwrap_or_else(PoisonError::into_inner)
    }

    /// Standard input, read on a thread of its own, line by line, at most [`AHEAD`] lines
    /// before the run takes them.
    pub fn of_stdin() -> Arc<Arrivals> {
        let arrivals = Arc::new(Arrivals::default());
        let to = arrivals.clone();
        std::thread::spawn(move || {
            for line in lines_of(io::stdin().lock()) {
                let mut state = to.state();
                if state.lines.len() >= AHEAD {
                    while state.lines.len() > AHEAD / 2 {
                        state = to.room.wait(state).unwrap_or_else(PoisonError::into_inner);
                    }
                }
                state.lines.push_back(line);
                to.arrived(state);
            }
            let mut state = to.state();
            state.ended = true;
            to.arrived(state);
        });
        arrivals
    }

    /// News of the network, from one of its threads.
    pub fn tell(&self, news: News) {
        let mut state = self.state();
        state.news.push_back(news);
        self.arrived(state);
        if let Some(tell) = self.on_news.get() {
            tell();
        }
    }

    /// Ends the wait of [`Arrivals::next_line`], the one going on or the next.
    pub fn poke(&self) {
        let mut state = self.state();
        state.poked = true;
        self.arrived(state);
    }

    /// Something has arrived.
    fn arrived(&self, state: MutexGuard<'_, State>) {
        let wake = state.awaited > 0;
        drop(state);
        if wake {
            self.came.notify_all();
        }
    }

    /// Waits until something arrives, at most `limit`.
    fn wait<'a>(&self, mut state: MutexGuard<'a, State>, limit: Duration) -> MutexGuard<'a, State> {
        state.awaited += 1;
        let (mut state, _) = self.came.wait_timeout(state, limit).unwrap_or_else(PoisonError::into_inner);
        state.awaited -= 1;
        state
    }

    /// The news that came since the last call.
    pub fn news(&self) -> VecDeque<News> {
        std::mem::take(&mut self.state().news)
    }

    /// The next line, waiting for it at most `limit`, and not once the network has news or somebody
    /// pokes.
    pub fn next_line(&self, limit: Duration) -> Next {
        let until = Instant::now() + limit;
        let mut state = self.state();
        loop {
            if let Some(line) = state.lines.pop_front() {
                // The thread that reads waits once [`AHEAD`] lines are there, and goes on once half
                // of them are taken: it is not woken for every line.
                if state.lines.len() == AHEAD / 2 {
                    self.room.notify_one();
                }
                return Next::Line(line);
            }
            if state.ended {
                return Next::End;
            }
            let left = until.saturating_duration_since(Instant::now());
            if std::mem::take(&mut state.poked) || !state.news.is_empty() || left.is_zero() {
                return Next::NotYet;
            }
            state = self.wait(state, left);
        }
    }

    /// Waits for news of the network, at most `limit`.
    pub fn wait_for_news(&self, limit: Duration) {
        let until = Instant::now() + limit;
        let mut state = self.state();
        while state.news.is_empty() {
            let left = until.saturating_duration_since(Instant::now());
            if left.is_zero() {
                return;
            }
            state = self.wait(state, left);
        }
    }
}
