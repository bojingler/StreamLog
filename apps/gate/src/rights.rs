//! Who may do what: the exchangeable part of the gate. It is asked before the rules, for each thing that a call does, and a call that it does not permit is refused. It can
//! be a table of our own, or any service that speaks the [Authorization API 1.0](https://openid.net/specs/authorization-api-1_0.html) of the OpenID Foundation (AuthZEN).

use std::collections::BTreeSet;
use std::path::Path;
use std::time::{Duration, Instant};
use streamlog_apps_common::http::Address;
use streamlog_apps_common::json::Json;
use streamlog_host::{Found, Program, Value, View};

/// Who asks.
#[derive(Clone, Debug, PartialEq)]
pub struct Who {
    /// The kind of agent: `main`, or what the assistant calls it, `Explore`.
    pub kind: String,
    /// The agent itself.
    pub agent: String,
    pub session: String,
}

pub enum Rights {
    /// Everything is permitted here; only the rules object.
    Any,
    /// `rights.kl1` with its table.
    Table(Program),
    Service {
        address: Address,
        token: Option<String>,
    },
}

/// The answers of a service on a call take some milliseconds. If they take longer than this in all, the call is refused.
const PATIENCE: Duration = Duration::from_secs(3);

impl Rights {
    /// From the option `--authorize`: `table`, `any`, or the address of a service.
    pub fn of(option: &str, policy: &Path, token: Option<String>) -> Result<Rights, String> {
        match option {
            "any" => Ok(Rights::Any),
            "table" => {
                Program::from_file(policy.join("rights.kl1")).map(Rights::Table).map_err(|e| e.to_string())
            }
            url => Ok(Rights::Service { address: Address::parse(url)?, token }),
        }
    }

    /// The first of these things, each an act and a place, that is not permitted. An error is no permission.
    pub fn missing(&self, who: &Who, does: &[(String, String)]) -> Result<Option<(String, String)>, String> {
        match self {
            Rights::Any => Ok(None),
            Rights::Table(program) => {
                let all: BTreeSet<(String, String)> = does.iter().cloned().collect();
                let query =
                    format!("may_not({}, {}, Act, Place)", Value::from(&who.kind[..]), Value::from(all));
                match program.ask(&query).map_err(|e| e.to_string())?.search(STEPS) {
                    Found::End => Ok(None),
                    Found::Answer(answer) => {
                        let text = |name| match answer.get(name).map(Value::view) {
                            Some(View::Text(text)) => Ok(text.to_string()),
                            _ => Err("an answer without a text"),
                        };
                        Ok(Some((text("Act")?, text("Place")?)))
                    }
                    _ => Err("the table takes too long".into()),
                }
            }
            Rights::Service { address, token } => {
                let until = Instant::now() + PATIENCE;
                for (act, place) in does {
                    let left = until.saturating_duration_since(Instant::now());
                    if left.is_zero() {
                        return Err("it takes too long".into());
                    }
                    if !ask(address, token.as_deref(), who, (act, place), left)? {
                        return Ok(Some((act.clone(), place.clone())));
                    }
                }
                Ok(None)
            }
        }
    }

    /// The table, as a service for others: the answer to a question of the standard, or what is wrong with it.
    pub fn evaluate(&self, question: &Json) -> Option<Result<bool, String>> {
        let Rights::Table(program) = self else { return None };
        let part = |object: &str, member: &str| {
            let text = question.get(object).and_then(|object| object.text_at(member));
            text.ok_or_else(|| format!("`{object}` without a text `{member}`"))
        };
        let answer = || {
            part("subject", "type")?;
            part("resource", "type")?;
            look_up(program, part("subject", "id")?, part("action", "name")?, part("resource", "id")?)
        };
        Some(answer())
    }
}

/// One question by the standard.
fn ask(
    address: &Address,
    token: Option<&str>,
    who: &Who,
    (act, place): (&str, &str),
    time: Duration,
) -> Result<bool, String> {
    let object =
        |kind: &str, id: &str| vec![("type".into(), Json::text(kind)), ("id".into(), Json::text(id))];
    let mut subject = object("agent", &who.kind);
    let properties = [("agent", Json::text(&who.agent)), ("session", Json::text(&who.session))];
    subject.push(("properties".into(), Json::object(properties)));
    let question = Json::object([
        ("subject", Json::Object(subject)),
        ("action", Json::object([("name", Json::text(act))])),
        ("resource", Json::Object(object("place", place))),
    ]);
    let (status, answer) = address.post("/access/v1/evaluation", token, &question, time)?;
    if status != 200 {
        return Err(format!("status {status}"));
    }
    // By the standard a decision is `true` or `false`, and nothing else is one.
    match Json::parse(&answer)?.get("decision") {
        Some(Json::Bool(decision)) => Ok(*decision),
        _ => Err("an answer without a decision".into()),
    }
}

/// The search in the table ends after so many steps.
const STEPS: u64 = 50_000_000;

fn look_up(program: &Program, kind: &str, act: &str, place: &str) -> Result<bool, String> {
    let query = format!("may({}, {}, {})", Value::from(kind), Value::from(act), Value::from(place));
    match program.ask(&query).map_err(|e| e.to_string())?.search(STEPS) {
        Found::Answer(_) => Ok(true),
        Found::End => Ok(false),
        _ => Err("the table takes too long".into()),
    }
}
