//! What [Claude Code](https://code.claude.com/docs/en/hooks) sends before it calls a tool, and how it wants to be answered.
//!
//! The gate never answers `allow`: that would spare the person the question that the assistant's own rules ask. It objects, or it says nothing.

use crate::gate::{Decision, Gate};
use crate::policy::{DIRECTORY, Fields, NAMED, News, names_a_file};
use crate::rights::Who;
use streamlog_apps_common::json::Json;

/// The agent that the person talks to has no name of its own.
const MAIN: &str = "main";

/// The answer to an event. An error is for an event that the gate does not understand.
pub fn answer(gate: &Gate, event: &Json) -> Result<Json, String> {
    let text = |name: &str| event.text_at(name).ok_or_else(|| format!("an event without `{name}`"));
    let (name, session) = (text("hook_event_name")?, text("session_id")?);
    let nothing = Json::object([]);
    // Without a name of its own it is the main agent; one that is no text must not pass for it.
    let agent = match event.get("agent_id") {
        None | Some(Json::Null) => MAIN.to_string(),
        // Somebody may call an agent of theirs `main`.
        Some(Json::Text(id)) if id == MAIN => format!("{MAIN} (subagent)"),
        Some(Json::Text(id)) if !id.is_empty() => id.clone(),
        Some(_) => return Err("an agent without a proper name".into()),
    };
    let main = agent == MAIN;
    let place = Place { directory: event.text_at("cwd").unwrap_or("/"), home: home(event) };
    match name {
        // Claude Code runs the commands in a skill without the first of these.
        "PreToolUse" | "PreSkillShellCommand" => {
            let input = event.get("tool_input").ok_or("a call without `tool_input`")?;
            let kind = match event.text_at("agent_type").unwrap_or("") {
                _ if main => MAIN.to_string(),
                kind if kind == MAIN => format!("{MAIN} (subagent)"),
                kind => kind.to_string(),
            };
            let who = Who { kind, agent, session: session.into() };
            let (word, why) = match gate.decide(&who, text("tool_name")?, fields(input, &place)) {
                Decision::Silent => return Ok(nothing),
                Decision::Confirm(why) => ("ask", why),
                Decision::Refuse(why) => ("deny", why),
            };
            Ok(Json::object([(
                "hookSpecificOutput",
                Json::object([
                    ("hookEventName", Json::text(name)),
                    ("permissionDecision", Json::text(word)),
                    ("permissionDecisionReason", Json::text(format!("streamlog-gate: {why}"))),
                ]),
            )]))
        }
        // The events do not say who has started the agent, nor who hears what it reports.
        "SubagentStart" if !main => gate.heard(session, &News::Begins(agent)).map(|()| nothing),
        "SubagentStop" if !main => gate.heard(session, &News::Reports(agent)).map(|()| nothing),
        // A fork has another name than the session that it goes on from.
        "SessionStart" if matches!(event.text_at("source"), Some("fork" | "resume")) => {
            gate.goes_on(session).map(|()| nothing)
        }
        // The files that the person names with `@` are there without a call of a tool.
        "UserPromptSubmit" => {
            gate.asked(session, event.text_at("prompt").unwrap_or(""))?;
            for file in mentioned(event.text_at("prompt").unwrap_or("")) {
                let read = Json::object([("file_path", Json::text(file))]);
                gate.made(session, MAIN, "Read", fields(&read, &place))?;
            }
            Ok(nothing)
        }
        "SessionEnd" => {
            gate.end(session);
            Ok(nothing)
        }
        _ => Ok(nothing),
    }
}

/// The home directory: where Claude Code keeps the record of the session, `/home/me/.claude/…`.
fn home(event: &Json) -> Option<&str> {
    let (home, _) = event.text_at("transcript_path")?.split_once("/.claude/")?;
    (home.starts_with('/') || home.as_bytes().get(1) == Some(&b':')).then_some(home)
}

/// `@file` and `@"a file"`, at the beginning of a word.
fn mentioned(prompt: &str) -> Vec<String> {
    let mut files = Vec::new();
    for (at, _) in prompt.match_indices('@') {
        if prompt[..at].chars().next_back().is_some_and(|c| c.is_alphanumeric()) {
            continue;
        }
        let rest = &prompt[at + 1..];
        let file = match rest.strip_prefix('"') {
            Some(quoted) => quoted.split('"').next(),
            None => rest.split(char::is_whitespace).next(),
        };
        // A range of lines, and a sign at the end of the sentence.
        let file = file
            .unwrap_or("")
            .split('#')
            .next()
            .unwrap_or("")
            .trim_end_matches(['.', ',', ';', ':', '!', '?', ')']);
        if !file.is_empty() {
            files.push(file.to_string());
        }
    }
    files
}

/// Where the names of files begin.
pub struct Place<'a> {
    pub directory: &'a str,
    pub home: Option<&'a str>,
}

/// The fields of the input as texts. What lies deeper has the names on the way to it, `to.address`, and the elements of a list that of the list. And the working directory.
pub fn fields(input: &Json, place: &Place<'_>) -> Fields {
    fn all(value: &Json, name: &str, place: &Place<'_>, into: &mut Fields) {
        let below =
            |member: &str| if name.is_empty() { member.to_string() } else { format!("{name}.{member}") };
        match value {
            Json::Object(members) => members.iter().for_each(|(n, value)| all(value, &below(n), place, into)),
            Json::List(items) => items.iter().for_each(|value| all(value, name, place, into)),
            Json::Text(text) => {
                into.insert((name.to_string(), plain(name, text, place)));
            }
            other => {
                into.insert((name.to_string(), other.to_string()));
            }
        }
    }
    let mut fields = Fields::new();
    all(input, "", place, &mut fields);
    // A tool's input cannot name these fields: for another directory, or for a recipient that the person is said to have named.
    fields.retain(|(name, _)| name != DIRECTORY && name != NAMED);
    fields.insert((DIRECTORY.to_string(), path(place.directory, place)));
    fields
}

/// One name for one place, so that `/work/../data/customers.csv` is no other than `/data/customers.csv`.
fn plain(name: &str, text: &str, place: &Place<'_>) -> String {
    let begins = |with: &str| text.starts_with(with);
    match address(text) {
        Some(Address::File(file)) => path(&file, place),
        // In a field for a file it is one, also if it begins like an address.
        _ if names_a_file(name) => path(text, place),
        Some(Address::Web(address)) => address,
        None if begins("/")
            || begins("~")
            || begins("./")
            || begins("../")
            || drive(text, place).is_some() =>
        {
            path(text, place)
        }
        None => text.to_string(),
    }
}

enum Address {
    Web(String),
    File(String),
}

/// An address as browsers read it (<https://url.spec.whatwg.org>): without blanks around it, without tabs and line breaks in it, the scheme and the host in lower case, and with
/// any number of strokes, of either kind, before the host.
fn address(text: &str) -> Option<Address> {
    let text: String =
        text.trim_matches(|c: char| c <= ' ').chars().filter(|c| !matches!(c, '\t' | '\n' | '\r')).collect();
    let (scheme, rest) = text.split_once(':')?;
    let scheme = scheme.to_ascii_lowercase();
    match &scheme[..] {
        "file" => {
            let rest = rest.replace('\\', "/");
            let file = match rest.strip_prefix("//") {
                // A host may stand there, mostly none or `localhost`.
                Some(rest) => &rest[rest.find('/').unwrap_or(rest.len())..],
                None => &rest,
            };
            Some(Address::File(decoded(file)))
        }
        "http" | "https" | "ws" | "wss" | "ftp" => {
            let rest = rest.trim_start_matches(['/', '\\']);
            let (host, path) = rest.split_at(rest.find(['/', '\\', '?', '#']).unwrap_or(rest.len()));
            let path = path.strip_prefix('\\').map_or(path.to_string(), |path| format!("/{path}"));
            // Whoever reads `https://intranet.example/` means the host, also with a name before it or a port behind it.
            Some(Address::Web(format!("{scheme}://{}{path}", host.to_ascii_lowercase())))
        }
        _ => None,
    }
}

/// With the signs that are written as `%2F`.
fn decoded(text: &str) -> String {
    let bytes = text.as_bytes();
    let (mut out, mut at) = (Vec::with_capacity(bytes.len()), 0);
    while at < bytes.len() {
        let code = text
            .get(at + 1..at + 3)
            .filter(|_| bytes[at] == b'%')
            .and_then(|hex| u8::from_str_radix(hex, 16).ok());
        out.push(code.unwrap_or(bytes[at]));
        at += if code.is_some() { 3 } else { 1 };
    }
    String::from_utf8_lossy(&out).into_owned()
}

/// The letter of a drive, if the computer has such and this is a path from the root on: `C:\data`. Elsewhere `c:` is a name as others are.
fn drive(path: &str, place: &Place<'_>) -> Option<char> {
    match path.as_bytes() {
        [letter, b':', b'/' | b'\\', ..]
            if letter.is_ascii_alphabetic() && !place.directory.starts_with('/') =>
        {
            Some(letter.to_ascii_uppercase() as char)
        }
        _ => None,
    }
}

/// A path from the root on, without `.` and `..`. Links in the file system are not followed. What begins with `~` keeps that if the home directory is not known.
fn path(text: &str, place: &Place<'_>) -> String {
    let text = match (text.strip_prefix('~'), place.home) {
        (Some(rest), Some(home)) if rest.is_empty() || rest.starts_with(['/', '\\']) => {
            format!("{home}{rest}")
        }
        _ => text.to_string(),
    };
    let from_root = text.starts_with(['/', '~']) || drive(&text, place).is_some();
    let whole = if from_root { text } else { format!("{}/{text}", place.directory) };
    let (root, stroke, rest) = match drive(&whole, place) {
        Some(letter) => (format!("{letter}:\\"), "\\", &whole[3..]),
        None if whole.starts_with('~') => (String::new(), "/", &whole[..]),
        None => ("/".to_string(), "/", &whole[..]),
    };
    let windows = stroke == "\\";
    let mut parts: Vec<&str> = Vec::new();
    for part in rest.split(|c| c == '/' || (windows && c == '\\')) {
        match part {
            "" | "." => {}
            ".." => {
                parts.pop();
            }
            part => parts.push(part),
        }
    }
    // A directory keeps the stroke at its end, which the tables may name.
    let end = if !parts.is_empty() && rest.ends_with(['/', '\\']) { stroke } else { "" };
    format!("{root}{}{end}", parts.join(stroke))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn one_name_for_one_place() {
        let place = Place { directory: "/work/web", home: Some("/home/me") };
        for (name, text, expected) in [
            ("file_path", "/work/../data/customers.csv", "/data/customers.csv"),
            ("file_path", "//data/./customers.csv", "/data/customers.csv"),
            ("file_path", "../../data/customers.csv", "/data/customers.csv"),
            ("notebook_path", "a.ipynb", "/work/web/a.ipynb"),
            ("path", "/work/", "/work/"),
            ("path", "~/x/../.ssh/id", "/home/me/.ssh/id"),
            ("path", "~you/x", "~you/x"),
            ("path", "/..", "/"),
            ("path", "x://../../../data/a", "/data/a"),
            ("paths", "./a", "/work/web/a"),
            ("uri", "file:///data/customers%2Ecsv", "/data/customers.csv"),
            ("uri", "FILE://localhost/data/x/../a", "/data/a"),
            ("uri", "file:/data/a", "/data/a"),
            ("url", "HTTPS://Example.NET/A?b=C", "https://example.net/A?b=C"),
            ("url", " \thtTps:/example.net/a\n", "https://example.net/a"),
            ("url", "ht\ntps://example.net", "https://example.net"),
            ("url", "https:\\\\example.net\\a", "https://example.net/a"),
            ("url", "https://intranet.example@evil.example/", "https://intranet.example@evil.example/"),
            ("file_path", "c:/data/a", "/work/web/c:/data/a"),
            ("command", "cat ../x", "cat ../x"),
            ("to", "me@example.org", "me@example.org"),
        ] {
            assert_eq!(plain(name, text, &place), expected, "{name} {text}");
        }
        let windows = Place { directory: r"C:\project", home: None };
        assert_eq!(plain("file_path", r"..\data\a", &windows), r"C:\data\a");
        assert_eq!(plain("file_path", r"c:/data/x/..\a.csv", &windows), r"C:\data\a.csv");
        assert_eq!(plain("file_path", "~/a", &windows), "~/a");
    }

    #[test]
    fn what_lies_deeper_has_a_name_too() {
        let input =
            Json::parse(r#"{"to":["a@x","b@x"],"mail":{"subject":"hi","urgent":true},"n":3,":cwd":"/"}"#)
                .unwrap();
        let expected = [
            (":cwd", "/work"),
            ("mail.subject", "hi"),
            ("mail.urgent", "true"),
            ("n", "3"),
            ("to", "a@x"),
            ("to", "b@x"),
        ];
        let place = Place { directory: "/work", home: None };
        assert!(fields(&input, &place).iter().map(|(n, t)| (&n[..], &t[..])).eq(expected));
    }

    #[test]
    fn files_in_a_prompt() {
        let prompt = "Sum up @/data/customers.csv, and @\"a b.txt\" (@src/x.rs#L1-20), not me@example.org; @ is no file";
        assert_eq!(mentioned(prompt), ["/data/customers.csv", "a b.txt", "src/x.rs"]);
    }
}
