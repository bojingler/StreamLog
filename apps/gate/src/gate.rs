//! The sessions and their logs, and how a decision comes about: first the plug-in for authorization, then the rules. What fails is refused.

use crate::policy::{Fields, NAMED, News, Policy, Session, shown};
use crate::rights::{Rights, Who};
use std::collections::HashMap;
use std::fs::{File, OpenOptions};
use std::io::{ErrorKind, Write};
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Mutex, MutexGuard, PoisonError, TryLockError};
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
    sessions: Mutex<HashMap<String, Arc<Place>>>,
    /// Counts the uses of sessions, so that the one that has not been used for the longest time can be told.
    uses: AtomicU64,
}

/// A session and when it was last used.
#[derive(Default)]
struct Place {
    known: Mutex<Known>,
    used: AtomicU64,
}

/// What a session has done is written down, in its log or here. The rules at work on it are made from that, and can be put away and made again: also after a failure.
#[derive(Default)]
struct Known {
    /// The lines of a session, if there is no directory for logs.
    lines: Vec<String>,
    session: Option<Session>,
    log: Option<File>,
    /// What the person has asked for, in lower case. It is in no log: a gate that starts again does not know it, and objects more often then.
    requests: Vec<String>,
}

/// So much of the person's requests is kept, the last ones.
const MAX_REQUESTS: usize = 100;
const MAX_REQUEST: usize = 100_000;

/// More would be a fault, or somebody who wants to fill the memory. None is dropped for a new one: what it has seen would be forgotten.
const MAX_SESSIONS: usize = 10_000;
/// The rules of each session run on threads of their own. So only as many are at work, and the one that has not been used for the longest time is put away.
const MAX_AWAKE: usize = 200;

fn locked<T>(mutex: &Mutex<T>) -> MutexGuard<'_, T> {
    mutex.lock().unwrap_or_else(PoisonError::into_inner)
}

/// The same, if nobody is at work there.
fn free<T>(mutex: &Mutex<T>) -> Option<MutexGuard<'_, T>> {
    match mutex.try_lock() {
        Ok(known) => Some(known),
        Err(TryLockError::Poisoned(known)) => Some(known.into_inner()),
        Err(TryLockError::WouldBlock) => None,
    }
}

impl Gate {
    pub fn new(policy: Policy, rights: Rights, logs: Option<PathBuf>) -> Gate {
        Gate { policy, rights, logs, sessions: Mutex::default(), uses: AtomicU64::new(0) }
    }

    /// Does something with the session. If that fails, what the rules know of it may be wrong: then they begin anew next time, with what is written down.
    fn with<T>(&self, id: &str, act: impl FnOnce(&mut Open) -> Result<T, String>) -> Result<T, String> {
        let place = self.place(id)?;
        let mut known = locked(&place.known);
        let known = &mut *known;
        // While something is done with it the place holds no rules: also if that ends in a panic.
        let (session, log) = match known.session.take() {
            Some(session) => (session, known.log.take()),
            None => self.open(id, &known.lines)?,
        };
        let mut open = Open { session, log, lines: &mut known.lines, requests: &known.requests };
        let result = act(&mut open);
        let Open { session, log, .. } = open;
        if result.is_ok() {
            (known.session, known.log) = (Some(session), log);
        }
        result
    }

    /// What the person has asked for. Recipients that stand in it are theirs.
    pub fn asked(&self, session: &str, request: &str) -> Result<(), String> {
        let place = self.place(session)?;
        let mut known = locked(&place.known);
        if known.requests.len() >= MAX_REQUESTS {
            known.requests.remove(0);
        }
        known.requests.push(request.chars().take(MAX_REQUEST).collect::<String>().to_lowercase());
        Ok(())
    }

    /// Where the session of this name is kept, with room for its rules.
    fn place(&self, id: &str) -> Result<Arc<Place>, String> {
        let proper = |b: u8| b.is_ascii_alphanumeric() || b == b'-' || b == b'_';
        if id.is_empty() || id.len() > 128 || !id.bytes().all(proper) {
            return Err("the session has no proper name".into());
        }
        let mut sessions = locked(&self.sessions);
        if sessions.len() >= MAX_SESSIONS && !sessions.contains_key(id) && self.logs.is_some() {
            // What is in a log need not be here as well.
            sessions.retain(|_, place| Arc::strong_count(place) > 1 || awake(place));
        }
        if sessions.len() >= MAX_SESSIONS && !sessions.contains_key(id) {
            return Err(format!(
                "more than {MAX_SESSIONS} sessions; with a directory for logs there is no such limit"
            ));
        }
        let place = sessions.entry(id.to_string()).or_default().clone();
        place.used.store(self.uses.fetch_add(1, Ordering::Relaxed), Ordering::Relaxed);
        put_away(&sessions, &place);
        Ok(place)
    }

    /// A session that is new, or as its log or these lines tell it.
    fn open(&self, id: &str, lines: &[String]) -> Result<(Session, Option<File>), String> {
        let mut session = self.policy.session()?;
        let wrong = |e: &dyn std::fmt::Display| format!("the log of the session: {e}");
        let Some(logs) = &self.logs else {
            lines.iter().try_for_each(|line| replay(&mut session, line)).map_err(|e| wrong(&e))?;
            return Ok((session, None));
        };
        let path = logs.join(format!("{id}.jsonl"));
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
        Ok((session, Some(log)))
    }

    /// How many sessions have their rules at work.
    pub fn awake(&self) -> usize {
        locked(&self.sessions).values().filter(|place| awake(place)).count()
    }

    /// The decision on a call.
    pub fn decide(&self, who: &Who, tool: &str, fields: Fields) -> Decision {
        let decided = self.policy.needed(tool, fields).and_then(|mut fields| {
            // The plug-in may take its time, so it is asked before the session is taken.
            let forbidden = self.forbidden(who, tool, &fields);
            self.with(&who.session, |open| {
                let decision = match forbidden {
                    Some(why) => Decision::Refuse(why),
                    None => {
                        mark(&mut fields, open.requests);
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

    /// The session is over. What is written down of it stays, since it may be taken up again.
    pub fn end(&self, session: &str) {
        let mut sessions = locked(&self.sessions);
        let Some(place) = sessions.get(session).cloned() else { return };
        // Agents may still be at work in it: whoever has the place already goes on with it.
        let Some(mut known) = free(&place.known) else { return };
        known.session = None;
        known.log = None;
        // The map has it, and we do.
        if self.logs.is_some() && Arc::strong_count(&place) == 2 {
            sessions.remove(session);
        }
    }
}

/// Whether the rules of a session are at work; they are while somebody does something with it.
fn awake(place: &Place) -> bool {
    free(&place.known).is_none_or(|known| known.session.is_some())
}

/// Puts sessions away, the longest unused ones first, until there is room for the rules of this one.
fn put_away(sessions: &HashMap<String, Arc<Place>>, this: &Arc<Place>) {
    if awake(this) {
        return;
    }
    let mut others: Vec<&Arc<Place>> = sessions.values().filter(|place| awake(place)).collect();
    if others.len() < MAX_AWAKE {
        return;
    }
    others.sort_by_key(|place| place.used.load(Ordering::Relaxed));
    for place in &others[..=others.len() - MAX_AWAKE] {
        if let Some(mut known) = free(&place.known) {
            (known.session, known.log) = (None, None);
        }
    }
}

/// A session at work, with the place where it is written down.
struct Open<'a> {
    session: Session,
    log: Option<File>,
    lines: &'a mut Vec<String>,
    requests: &'a [String],
}

impl Open<'_> {
    fn write(&mut self, line: Json) -> Result<(), String> {
        let Some(log) = &mut self.log else {
            self.lines.push(line.to_string());
            return Ok(());
        };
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

/// Marks the texts that the person has written themselves.
fn mark(fields: &mut Fields, requests: &[String]) {
    let named = |text: &String| requests.iter().any(|request| stands_in(&text.to_lowercase(), request));
    let marks: Vec<String> =
        fields.iter().map(|(_, text)| text).filter(|text| named(text)).cloned().collect();
    fields.extend(marks.into_iter().map(|text| (NAMED.to_string(), text)));
}

/// Whether the text stands in the request as a word of its own: `bob` does not stand in `bob@example.org`, nor `www.example.org` in `www.example.org/list`. Very short ones don't count.
fn stands_in(text: &str, request: &str) -> bool {
    const WITHIN: [char; 6] = ['@', '_', '-', '/', '\\', '%'];
    let goes_on = |c: char| c.is_alphanumeric() || WITHIN.contains(&c);
    text.chars().count() >= 3
        && request.match_indices(text).any(|(at, _)| {
            let (before, mut after) = (request[..at].chars().next_back(), request[at + text.len()..].chars());
            let ends = match after.next() {
                // The end of a sentence, or of a part of the name.
                Some('.' | ':') => !after.next().is_some_and(goes_on),
                Some(c) => !goes_on(c),
                None => true,
            };
            ends && !before.is_some_and(|c| goes_on(c) || c == '.')
        })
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
