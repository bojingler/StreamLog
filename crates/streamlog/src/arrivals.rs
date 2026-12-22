//! Where a run waits for its environment: the lines of standard input and the news of the
//! network, each brought by threads of their own, in one place, so that a run that waits for
//! either wakes as soon as one of them comes.

use crate::net::News;
use std::collections::VecDeque;
use std::io::{self, BufRead};
use std::sync::{Arc, Condvar, Mutex, MutexGuard, PoisonError};
use std::time::{Duration, Instant};

/// How many lines of standard input are read before the run has asked for them.
const AHEAD: usize = 1024;

#[derive(Default)]
struct State {
    lines: VecDeque<String>,
    /// Standard input has ended: no further line comes.
    ended: bool,
    news: VecDeque<News>,
}

/// What has arrived and was not yet taken.
#[derive(Default)]
pub struct Arrivals {
    state: Mutex<State>,
    /// Something arrived.
    came: Condvar,
    /// A line was taken: there is room for another.
    room: Condvar,
}

/// The next line of input, if it came in time.
pub enum Next {
    Line(String),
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
            for line in io::stdin().lock().lines().map_while(Result::ok) {
                let mut state = to.state();
                while state.lines.len() >= AHEAD {
                    state = to.room.wait(state).unwrap_or_else(PoisonError::into_inner);
                }
                state.lines.push_back(line);
                to.came.notify_all();
            }
            to.state().ended = true;
            to.came.notify_all();
        });
        arrivals
    }

    /// News of the network, from one of its threads.
    pub fn tell(&self, news: News) {
        self.state().news.push_back(news);
        self.came.notify_all();
    }

    /// The news that came since the last call.
    pub fn news(&self) -> VecDeque<News> {
        std::mem::take(&mut self.state().news)
    }

    /// The next line, waiting for it at most `limit`, and not once the network has news.
    pub fn next_line(&self, limit: Duration) -> Next {
        let until = Instant::now() + limit;
        let mut state = self.state();
        loop {
            if let Some(line) = state.lines.pop_front() {
                self.room.notify_one();
                return Next::Line(line);
            }
            if state.ended {
                return Next::End;
            }
            let left = until.saturating_duration_since(Instant::now());
            if !state.news.is_empty() || left.is_zero() {
                return Next::NotYet;
            }
            state = self.came.wait_timeout(state, left).unwrap_or_else(PoisonError::into_inner).0;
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
            state = self.came.wait_timeout(state, left).unwrap_or_else(PoisonError::into_inner).0;
        }
    }
}
