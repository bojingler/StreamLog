//! The rules, run by StreamLog: for each session of an assistant a run of its own of `gate.kl1`, which remembers what the agents of the session have done.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
use std::time::{Duration, Instant};
use streamlog_host::{Event, Options, Program, Run, Value, View};

/// The fields of a tool's input, as texts.
pub type Fields = BTreeSet<(String, String)>;

/// The rules and what they say about the tools.
pub struct Policy {
    program: Program,
    /// For each tool that the tables name what it does with which fields of its input.
    fields: BTreeMap<String, Vec<(String, String)>>,
}

/// The field that holds the working directory, which no tool has.
pub const DIRECTORY: &str = ":cwd";
/// A text among the fields that the person has written themselves. No tool has this field either.
pub const NAMED: &str = ":named";
/// A call names no more places than this.
const MAX_FIELDS: usize = 1000;

/// What speaks against a call.
#[derive(Clone, Debug, PartialEq)]
pub struct Objection {
    /// The call is refused; else a person is asked.
    pub refuse: bool,
    /// For the person, or for the assistant.
    pub why: String,
}

/// A decision takes some milliseconds. After this time something is wrong, and the call is refused.
const PATIENCE: Duration = Duration::from_secs(5);

impl Policy {
    /// The rules and tables in this directory.
    pub fn load(directory: &Path) -> Result<Policy, String> {
        let program = Program::from_file(directory.join("gate.kl1")).map_err(|e| e.to_string())?;
        program.prepare(&options()).map_err(|e| e.to_string())?;
        let mut fields: BTreeMap<String, Vec<(String, String)>> = BTreeMap::new();
        for answer in program.ask("tool(T, A, F)").map_err(|e| e.to_string())? {
            let value = |name| answer.get(name).ok_or("the table `tool` has other columns than expected");
            let text = |name| value(name).map(|value| text_of(value).unwrap_or_else(|| value.to_string()));
            fields.entry(text("T")?).or_default().push((text("A")?, text("F")?));
        }
        Ok(Policy { program, fields })
    }

    /// The fields of a call that the rules need to see: of a tool that the tables name those that they name, and if it sends something the names of the others; of one that they don't
    /// know all that may be places.
    pub fn needed(&self, tool: &str, mut fields: Fields) -> Result<Fields, String> {
        if let Some(named) = self.fields.get(tool) {
            let does = |act: &str| named.iter().any(|(a, _)| a == act);
            let (sends, searches) = (does("sends") || does("may_send"), does("searches"));
            let is_named = |name: &str| named.iter().any(|(act, n)| n == name && act != "nothing");
            let known = |name: &str| named.iter().any(|(_, n)| n == name);
            let others: Vec<String> = fields.iter().map(|(name, _)| name.clone()).collect();
            fields.retain(|(name, _)| is_named(name) || (searches && name == DIRECTORY));
            if sends {
                let others = others.into_iter().filter(|name| !known(name) && name != DIRECTORY);
                fields.extend(others.map(|name| (name, String::new())));
            }
        } else {
            fields.retain(|(name, text)| name != DIRECTORY && is_place(name, text));
        }
        if fields.len() > MAX_FIELDS {
            return Err(format!("it names more than {MAX_FIELDS} places"));
        }
        Ok(fields)
    }

    /// What the call does as far as rights are concerned, and with what: `("reads", "/work/note.md")`. There are four such things: `reads`, `writes`, `sends` and `runs`.
    pub fn does(&self, tool: &str, fields: &Fields) -> Result<Vec<(String, String)>, String> {
        let query = format!("does({}, {}, Act, Place)", Value::from(tool), Value::from(fields.clone()));
        let mut all = BTreeSet::new();
        for answer in self.program.ask(&query).map_err(|e| e.to_string())? {
            let act = answer.get("Act").map(Value::to_string).ok_or("no act")?;
            let mut place = answer.get("Place").and_then(text_of).ok_or("no place")?;
            let right = match &act[..] {
                "reads" => "reads",
                "searches" => {
                    // A directory, and the table may name it with the stroke at its end.
                    if !place.ends_with(['/', '\\']) {
                        place.push(if place.contains('\\') { '\\' } else { '/' });
                    }
                    "reads"
                }
                "writes" => "writes",
                "sends" | "may_send" | "visits" => "sends",
                "runs" => "runs",
                // What agents say to each other.
                "tells" | "hears" | "nothing" => continue,
                other => return Err(format!("an unknown act, {other}")),
            };
            all.insert((right.to_string(), place));
        }
        Ok(all.into_iter().collect())
    }

    /// A session in which nothing has happened.
    pub fn session(&self) -> Result<Session, String> {
        let run = self.program.start(options()).map_err(|e| e.to_string())?;
        let mut session = Session { program: self.program.clone(), run, calls: 0 };
        session.answers()?;
        Ok(session)
    }
}

/// Small relations, a decision at a time: one thread is enough, and there may be many sessions.
fn options() -> Options {
    Options::new().workers(1)
}

fn text_of(value: &Value) -> Option<String> {
    match value.view() {
        View::Text(s) => Some(s.to_string()),
        _ => None,
    }
}

/// What the rules know of one session.
pub struct Session {
    program: Program,
    run: Run,
    calls: i64,
}

impl Session {
    /// Whether anything has happened in it.
    pub fn has_begun(&self) -> bool {
        self.calls > 0
    }

    fn tell(&mut self, kind: &str, rest: Vec<Value>) -> Result<Vec<Value>, String> {
        self.calls += 1;
        let question = self.program.construct(kind, std::iter::once(Value::from(self.calls)).chain(rest));
        self.run.offer("ask", question.map_err(|e| e.to_string())?).map_err(|e| e.to_string())?;
        self.answers()
    }

    /// What comes until the rules wait for the next question.
    fn answers(&mut self) -> Result<Vec<Value>, String> {
        let (until, mut answers) = (Instant::now() + PATIENCE, Vec::new());
        loop {
            match self.run.next(until.saturating_duration_since(Instant::now())) {
                Some(Event::Output(_, value)) => answers.push(value),
                Some(Event::Waiting) => return Ok(answers),
                Some(Event::Note(_)) => {}
                None => return Err("the rules take too long".into()),
                Some(other) => return Err(format!("the rules came to an end: {other:?}")),
            }
        }
    }

    /// The objections to this call. Without a refusal the rules take it that the call is made.
    pub fn call(&mut self, agent: &str, tool: &str, fields: &Fields) -> Result<Vec<Objection>, String> {
        let answers = self.tell("call", vec![agent.into(), tool.into(), fields.clone().into()])?;
        let [answer] = &answers[..] else { return Err(format!("{} answers to one question", answers.len())) };
        let wrong = || format!("an answer that the gate does not know: {answer}");
        let View::Constructor("verdict", mut parts) = answer.view() else { return Err(wrong()) };
        if parts.next() != Some(Value::from(self.calls)) {
            return Err(wrong());
        }
        let objections = parts.next().ok_or_else(wrong)?;
        let View::Set(objections) = objections.view() else { return Err(wrong()) };
        objections.map(|objection| read(&objection).ok_or_else(wrong)).collect()
    }

    /// A call that was made before this run began, or that the person has made.
    pub fn made(&mut self, agent: &str, tool: &str, fields: &Fields) -> Result<(), String> {
        self.tell("made", vec![agent.into(), tool.into(), fields.clone().into()]).map(drop)
    }

    pub fn heard(&mut self, news: &News) -> Result<(), String> {
        match news {
            News::Begins(agent) => self.tell("heard", vec![agent.as_str().into()]),
            News::Reports(agent) => self.tell("said", vec![agent.as_str().into()]),
            News::Past => self.tell("past", Vec::new()),
        }
        .map(drop)
    }
}

/// What happens between agents without a call of a tool.
#[derive(Clone, Debug, PartialEq)]
pub enum News {
    /// The agent begins, or goes on: it has been told what to do by somebody who knows what is known by then.
    Begins(String),
    /// The agent has told others what it has found. Whom, the events do not say.
    Reports(String),
    /// The session goes on from one that is not known.
    Past,
}

/// Whether a field of this name holds the name of a file or of a directory.
pub fn names_a_file(name: &str) -> bool {
    let name = name.to_ascii_lowercase();
    let ends = ["path", "file", "filename", "directory", "dir", "folder"];
    let single = name.strip_suffix('s').unwrap_or(&name);
    name.ends_with("directories") || ends.iter().any(|end| single.ends_with(end))
}

/// Whether a text may be the name of a place: of a file or of an address.
fn is_place(name: &str, text: &str) -> bool {
    let last = name.to_ascii_lowercase();
    names_a_file(name)
        || ["uri", "url"].iter().any(|end| last.strip_suffix('s').unwrap_or(&last).ends_with(end))
        || text.starts_with(['/', '~', '.'])
        || text.contains(":/")
        || text.contains(":\\")
}

/// A text from outside in a sentence of the gate: short, on one line, and in marks that show where it ends.
pub fn shown(text: &str) -> String {
    // Signs that are not seen or that turn the direction of writing, and the marks themselves.
    let unseen = |c: char| matches!(c, '“' | '”' | '\u{ad}' | '\u{61c}' | '\u{180e}' | '\u{200b}'..='\u{200f}' | '\u{2028}'..='\u{202e}' | '\u{2060}'..='\u{206f}' | '\u{feff}' | '\u{fff9}'..='\u{fffb}' | '\u{e0000}'..='\u{e007f}');
    let mut out: String =
        text.chars().take(100).map(|c| if c.is_control() || unseen(c) { '·' } else { c }).collect();
    if text.chars().nth(100).is_some() {
        out.push('…');
    }
    format!("“{out}”")
}

fn read(objection: &Value) -> Option<Objection> {
    let View::Constructor(weight, mut parts) = objection.view() else { return None };
    let refuse = match weight {
        "refuse" => true,
        "confirm" => false,
        _ => return None,
    };
    let (reason, pairs) = (parts.next()?.to_string(), parts.next()?);
    let View::Set(pairs) = pairs.view() else { return None };
    let pair = |pair: Value| match pair.view() {
        View::Constructor("pair", mut two) => Some((text_of(&two.next()?)?, text_of(&two.next()?)?)),
        _ => None,
    };
    let pairs: Vec<(String, String)> = pairs.map(pair).collect::<Option<_>>()?;
    let of = |kind: &str| {
        let places: Vec<String> =
            pairs.iter().filter(|(k, _)| k == kind).map(|(_, place)| shown(place)).collect();
        let more = places.len().saturating_sub(3);
        places[..places.len() - more].join(", ")
            + &if more > 0 { format!(" and {more} more") } else { String::new() }
    };
    let why = match &reason[..] {
        "leak" => {
            let may = if refuse { "sends something out" } else { "may send something out" };
            let kinds = [
                ("private", "private content"),
                ("foreign", "content that others can write"),
                ("unknown", "what a tool has brought that the tables do not name"),
            ];
            let there = kinds.iter().filter(|(kind, _)| pairs.iter().any(|(k, _)| k == kind));
            let seen: Vec<String> = there.map(|(kind, what)| format!("{what} ({})", of(kind))).collect();
            format!("This call {may}, and the agent has seen {}.", seen.join(" and "))
        }
        "freeze" => {
            let one = |(system, frozen): &(String, String)| {
                if system == frozen {
                    format!("{system} is frozen")
                } else {
                    format!("{frozen} needs {system}, and is frozen")
                }
            };
            format!(
                "This call changes what nobody may change now: {}.",
                pairs.iter().map(one).collect::<Vec<_>>().join("; ")
            )
        }
        other => format!(
            "{other}: {}",
            pairs.iter().map(|(a, b)| format!("{a} {b}")).collect::<Vec<_>>().join(", ")
        ),
    };
    Some(Objection { refuse, why })
}
