//! The sessions and their logs, and how a decision comes about: first the plug-in for authorization, then the rules. What fails is refused.

use crate::policy::{Fields, News, Policy, Session, shown};
use crate::rights::{Rights, Who};
use std::collections::HashMap;
use std::fs::{File, OpenOptions};
use std::io::{ErrorKind, Write};
use std::path::PathBuf;
use std::sync::{Arc, Mutex, MutexGuard, PoisonError};
use streamlog_apps_common::json::Json;

#[derive(Clone, Debug, PartialEq)]
pub enum Decision {
    /// Nothing speaks against the call. That is no permission.
    Silent,
    /// A person is to be asked.
    Confirm(String),
    Refuse(String),
}

pub struct Gate {
    policy: Policy,
    pub rights: Rights,
    logs: Option<PathBuf>,
    sessions: Mutex<HashMap<String, Arc<Mutex<Known>>>>,
}

/// What is known of a session in memory.
#[derive(Default)]
enum Known {
    /// Nothing: it is new, or to be read from its log.
    #[default]
    Nothing,
    Open(Box<Open>),
    /// The rules have failed, and there is no log that knows what was before.
    Lost,
}

/// A session with the file in which it is written down.
struct Open {
    session: Session,
    log: Option<File>,
}

/// More would be a fault, or somebody who wants to fill the memory. None is dropped for a new one: what it has seen would be forgotten.
const MAX_SESSIONS: usize = 10_000;

fn locked<T>(mutex: &Mutex<T>) -> MutexGuard<'_, T> {
    mutex.lock().unwrap_or_else(PoisonError::into_inner)
}

impl Gate {
    pub fn new(policy: Policy, rights: Rights, logs: Option<PathBuf>) -> Gate {
        Gate { policy, rights, logs, sessions: Mutex::default() }
    }

    /// Does something with the session. If that fails, what the rules know of it may be wrong: then it is read from its log next time, or is lost if it has none.
    fn with<T>(&self, id: &str, act: impl FnOnce(&mut Open) -> Result<T, String>) -> Result<T, String> {
        let proper = |b: u8| b.is_ascii_alphanumeric() || b == b'-' || b == b'_';
        if id.is_empty() || id.len() > 128 || !id.bytes().all(proper) {
            return Err("the session has no proper name".into());
        }
        let place = {
            let mut sessions = locked(&self.sessions);
            if sessions.len() >= MAX_SESSIONS && !sessions.contains_key(id) {
                return Err(format!("more than {MAX_SESSIONS} sessions"));
            }
            sessions.entry(id.to_string()).or_default().clone()
        };
        let mut place = locked(&place);
        let mut open = match std::mem::take(&mut *place) {
            Known::Open(open) => open,
            Known::Nothing => Box::new(self.open(id)?),
            Known::Lost => {
                *place = Known::Lost;
                return Err("it has lost what this session has seen; please begin a new one".into());
            }
        };
        let result = act(&mut open);
        *place = match (&result, &self.logs) {
            (Ok(_), _) => Known::Open(open),
            (Err(_), Some(_)) => Known::Nothing,
            (Err(_), None) => Known::Lost,
        };
        result
    }

    /// A session that is new, or as its log tells it.
    fn open(&self, id: &str) -> Result<Open, String> {
        let mut session = self.policy.session()?;
        let Some(logs) = &self.logs else { return Ok(Open { session, log: None }) };
        let path = logs.join(format!("{id}.jsonl"));
        let wrong = |e: &dyn std::fmt::Display| format!("the log of the session: {e}");
        let text = match std::fs::read_to_string(&path) {
            Ok(text) => text,
            Err(e) if e.kind() == ErrorKind::NotFound => String::new(),
            Err(e) => return Err(wrong(&e)),
        };
        // A line is written before the answer is given. So one without its end was never answered, and that call was not made.
        let whole = text.rfind('\n').map_or("", |end| &text[..=end]);
        for line in whole.lines() {
            replay(&mut session, line).map_err(|e| wrong(&e))?;
        }
        let mut options = OpenOptions::new();
        options.create(true).append(true);
        #[cfg(unix)]
        std::os::unix::fs::OpenOptionsExt::mode(&mut options, 0o600);
        let log = options.open(&path).map_err(|e| wrong(&e))?;
        if whole.len() < text.len() {
            log.set_len(whole.len() as u64).map_err(|e| wrong(&e))?;
        }
        Ok(Open { session, log: Some(log) })
    }

    /// The decision on a call.
    pub fn decide(&self, who: &Who, tool: &str, fields: Fields) -> Decision {
        let decided = self.policy.needed(tool, fields).and_then(|fields| {
            // The plug-in may take its time, so it is asked before the session is taken.
            let forbidden = self.forbidden(who, tool, &fields);
            self.with(&who.session, |open| {
                let decision = match forbidden {
                    Some(why) => Decision::Refuse(why),
                    None => {
                        let objections = open.session.call(&who.agent, tool, &fields)?;
                        let why: Vec<&str> = objections.iter().map(|o| &o.why[..]).collect();
                        match objections.iter().any(|o| o.refuse) {
                            true => Decision::Refuse(why.join(" ")),
                            false if why.is_empty() => Decision::Silent,
                            false => Decision::Confirm(why.join(" ")),
                        }
                    }
                };
                let (word, why) = match &decision {
                    Decision::Silent => ("silent", ""),
                    Decision::Confirm(why) => ("confirm", &why[..]),
                    Decision::Refuse(why) => ("refuse", &why[..]),
                };
                open.write(line(who, tool, &fields, word, why))?;
                Ok(decision)
            })
        });
        decided.unwrap_or_else(|why| Decision::Refuse(format!("The gate could not decide: {why}.")))
    }

    /// Why the plug-in does not permit the call, if so.
    fn forbidden(&self, who: &Who, tool: &str, fields: &Fields) -> Option<String> {
        if matches!(self.rights, Rights::Any) {
            return None;
        }
        let does = match self.policy.does(tool, fields) {
            Ok(does) => does,
            Err(why) => return Some(format!("The gate could not tell what this call does: {why}.")),
        };
        match self.rights.missing(who, &does) {
            Ok(None) => None,
            Ok(Some((act, place))) => {
                Some(format!("The agent {} has no right to this: {act} {}.", shown(&who.kind), shown(&place)))
            }
            Err(why) => Some(format!("The service for authorization did not answer as it should: {why}.")),
        }
    }

    /// A call that is not to be decided: the person has made it.
    pub fn made(&self, session: &str, agent: &str, tool: &str, fields: Fields) -> Result<(), String> {
        let fields = self.policy.needed(tool, fields)?;
        self.with(session, |open| {
            let who = Who { kind: agent.into(), agent: agent.into(), session: session.into() };
            open.write(line(&who, tool, &fields, "made", ""))?;
            open.session.made(agent, tool, &fields)
        })
    }

    /// Something happens between agents.
    pub fn heard(&self, session: &str, news: &News) -> Result<(), String> {
        self.with(session, |open| open.heard(news))
    }

    /// The session goes on from another one, or from an earlier time. If nothing is known of that, anything may have been seen.
    pub fn goes_on(&self, session: &str) -> Result<(), String> {
        self.with(session, |open| if open.session.has_begun() { Ok(()) } else { open.heard(&News::Past) })
    }

    /// The session is over. Its log stays; without one it stays in memory, since it may be taken up again.
    pub fn end(&self, session: &str) {
        if self.logs.is_none() {
            return;
        }
        // Agents may still be at work in it. Whoever has the place already goes on with it, so it is emptied and not exchanged for another one.
        let mut sessions = locked(&self.sessions);
        let Some(place) = sessions.get(session).cloned() else { return };
        *locked(&place) = Known::Nothing;
        // The map has it, and we do.
        if Arc::strong_count(&place) == 2 {
            sessions.remove(session);
        }
    }
}

impl Open {
    fn write(&mut self, line: Json) -> Result<(), String> {
        let Some(log) = &mut self.log else { return Ok(()) };
        log.write_all(format!("{line}\n").as_bytes()).map_err(|e| format!("the log cannot be written: {e}"))
    }

    fn heard(&mut self, news: &News) -> Result<(), String> {
        let (what, agent) = match news {
            News::Begins(agent) => ("begins", &agent[..]),
            News::Reports(agent) => ("reports", &agent[..]),
            News::Past => ("past", ""),
        };
        self.write(Json::object([("news", Json::text(what)), ("agent", Json::text(agent))]))?;
        self.session.heard(news)
    }
}

/// The line of the log for a call.
fn line(who: &Who, tool: &str, fields: &Fields, decision: &str, why: &str) -> Json {
    let input = fields.iter().map(|(name, text)| Json::List(vec![Json::text(name), Json::text(text)]));
    Json::object([
        ("call", Json::text(tool)),
        ("agent", Json::text(&who.agent)),
        ("kind", Json::text(&who.kind)),
        ("input", Json::List(input.collect())),
        ("decision", Json::text(decision)),
        ("why", Json::text(why)),
    ])
}

/// What a line of the log tells. A call that was refused was not made.
fn replay(session: &mut Session, line: &str) -> Result<(), String> {
    let line = Json::parse(line)?;
    let text = |name: &str| line.text_at(name).ok_or_else(|| format!("a line without `{name}`"));
    if let Some(news) = line.text_at("news") {
        let agent = text("agent")?.to_string();
        return session.heard(&match news {
            "begins" => News::Begins(agent),
            "reports" => News::Reports(agent),
            "past" => News::Past,
            _ => return Err("news of an unknown kind".into()),
        });
    }
    if text("decision")? == "refuse" {
        return Ok(());
    }
    let Some(Json::List(input)) = line.get("input") else { return Err("a line without `input`".into()) };
    let field = |pair: &Json| match pair {
        Json::List(pair) => match &pair[..] {
            [Json::Text(name), Json::Text(text)] => Some((name.clone(), text.clone())),
            _ => None,
        },
        _ => None,
    };
    let fields: Fields = input.iter().map(field).collect::<Option<_>>().ok_or("a field that is no pair")?;
    session.made(text("agent")?, text("call")?, &fields)
}
