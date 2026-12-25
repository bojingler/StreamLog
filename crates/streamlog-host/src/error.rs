use std::fmt;

/// Why something was refused.
///
/// The text in an error is for people: its wording may change with every version.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum Error {
    /// The file of a program cannot be read.
    Unreadable(String),
    /// The text is no program, or no query of the program: what the parser or the checker says.
    Rejected(Vec<Message>),
    /// The program is well-typed and cannot be made ready to run: a relation is too large, for example.
    Unready(String),
    /// The device of [`Options::device`](crate::Options::device) is not there, or cannot be used.
    NoDevice(String),
    /// What [`Services`](crate::Services) grant is no path or no address, or a file is not there.
    NoGrant(String),
    /// The program has no environment channel of this name.
    NoChannel(String),
    /// No task is receiving on this channel now: the input was not taken.
    NotReceiving(String),
    /// Not a value of the type that is asked for.
    WrongValue(String),
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Error::Unreadable(why)
            | Error::Unready(why)
            | Error::NoDevice(why)
            | Error::NoGrant(why)
            | Error::WrongValue(why) => f.write_str(why),
            Error::Rejected(messages) => {
                for (i, message) in messages.iter().enumerate() {
                    write!(f, "{}{message}", if i > 0 { "\n" } else { "" })?;
                }
                Ok(())
            }
            Error::NoChannel(name) => write!(f, "`{name}` is not an environment channel of the program"),
            Error::NotReceiving(name) => write!(f, "no task is receiving on `{name}`"),
        }
    }
}

impl std::error::Error for Error {}

/// So that `Vec<Value>` can be asked for like `Vec<i64>`: a value is always a value.
impl From<std::convert::Infallible> for Error {
    fn from(never: std::convert::Infallible) -> Error {
        match never {}
    }
}

/// A message of the parser or the checker about a program.
///
/// It is shown as `streamlog check` prints it: `file:line:column: text`, and below it the line of the
/// source with a mark.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct Message {
    /// The file: the path of the program or of a file it includes, a module of the library
    /// (`<listkit>`), the query (`<query>`), or `<program>` for a program given as text.
    pub file: String,
    /// The line, counted from 1.
    pub line: Option<u32>,
    /// The column, counted from 1 in characters.
    pub column: Option<u32>,
    /// What is wrong.
    pub text: String,
    /// The line of the source, and a mark under the column.
    pub excerpt: Option<String>,
}

impl fmt::Display for Message {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.file)?;
        if let (Some(line), Some(column)) = (self.line, self.column) {
            write!(f, ":{line}:{column}")?;
        }
        write!(f, ": {}", self.text)?;
        self.excerpt.iter().try_for_each(|lines| write!(f, "\n{lines}"))
    }
}

impl Message {
    /// No `From`, which would be public.
    pub(crate) fn of(m: crate::inside::loading::Message) -> Message {
        Message { file: m.file, line: m.line, column: m.col, text: m.text, excerpt: m.source }
    }
}
