use crate::{Error, Value};
use std::fmt;
use std::sync::Arc;
use streamlog_pim::code::Code;

/// The answers to a query ([`Program::ask`](crate::Program::ask)), one at a time.
///
/// It is an iterator that searches when it is asked, on the thread that asks. The answers come in the order of the
/// language, and one may come more than once. A search may go on for ever: [`Answers::search`] bounds it.
pub struct Answers {
    search: streamlog_pim::Answers,
    names: Arc<[String]>,
}

/// What [`Answers::search`] came to.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum Found {
    /// The next answer.
    Answer(Answer),
    /// There is no further answer.
    End,
    /// The steps ran out before the next answer was found. Another call goes on from there.
    Paused,
}

/// An answer: a value for each variable of the query.
///
/// It is shown as `streamlog query` shows it: `X = 1, Y = nil`, or `yes` for a query without variables.
#[derive(Clone, PartialEq, Eq)]
pub struct Answer {
    names: Arc<[String]>,
    values: Vec<Value>,
}

impl Answers {
    pub(crate) fn of(code: Arc<Code>, names: Vec<String>) -> Result<Answers, Error> {
        let search = streamlog_pim::Answers::new(code).map_err(Error::Unready)?;
        Ok(Answers { search, names: names.into() })
    }

    /// Looks for the next answer, for at most so many steps. What a step is may change with every version.
    pub fn search(&mut self, steps: u64) -> Found {
        let mut left = steps;
        loop {
            let slice = u32::try_from(left).unwrap_or(u32::MAX);
            match self.search.next(slice) {
                streamlog_pim::Next::Answer(values) => {
                    let values = values.into_iter().map(Value).collect();
                    return Found::Answer(Answer { names: self.names.clone(), values });
                }
                streamlog_pim::Next::Exhausted => return Found::End,
                streamlog_pim::Next::Paused => {}
            }
            left -= u64::from(slice);
            if left == 0 {
                return Found::Paused;
            }
        }
    }

    /// Whether there may be a further answer. `false`: the search is at its end. `true`: only looking tells.
    pub fn more(&self) -> bool {
        self.search.more()
    }

    /// The steps taken so far.
    pub fn steps(&self) -> u64 {
        self.search.steps()
    }
}

impl Iterator for Answers {
    type Item = Answer;

    fn next(&mut self) -> Option<Answer> {
        loop {
            match self.search(u64::MAX) {
                Found::Answer(answer) => return Some(answer),
                Found::End => return None,
                Found::Paused => {}
            }
        }
    }
}

impl fmt::Debug for Answers {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Answers").field("names", &self.names).field("steps", &self.steps()).finish()
    }
}

impl Answer {
    /// The value of a variable of the query; `None` if it has none of this name.
    pub fn get(&self, variable: &str) -> Option<&Value> {
        self.iter().find(|(name, _)| *name == variable).map(|(_, value)| value)
    }

    /// The variables with their values, in the order in which the query names them.
    pub fn iter(&self) -> impl ExactSizeIterator<Item = (&str, &Value)> {
        self.names.iter().map(String::as_str).zip(&self.values)
    }
}

impl fmt::Display for Answer {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        // A query without variables has a value nevertheless, which nobody asked for.
        if self.names.is_empty() {
            return f.write_str("yes");
        }
        for (i, (name, value)) in self.iter().enumerate() {
            write!(f, "{}{name} = {value}", if i > 0 { ", " } else { "" })?;
        }
        Ok(())
    }
}

impl fmt::Debug for Answer {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Answer({self})")
    }
}
