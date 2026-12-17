//! Scripts of the uncontrolled harness (specification §5.2) and required traces (§5.3).
//!
//! A script is written as in the specification's tables, for example
//! `quiescent inspect(φ) = None in(go, 7) out!7 ✓ inspect(φ) = Some(7)`.

use streamlog_core::{ErrorValue, FutState, Label, Outcome, Program, Symbol, Term};
use streamlog_syntax::parse_value;

/// One point of a script.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Item {
    /// A visible event `c!v`, `err(e)`, or the outcome `✓` / `δ`.
    Event(Label),
    /// The notification that the state is quiescent (§4.4).
    Quiescent,
    /// The harness supplies the input `c?v`.
    In(Symbol, Term),
    /// `inspect(φ) = …` for a future bound by the `ν` prefix of the initial process.
    Inspect(Symbol, FutState),
    /// The harness stops the run here (S6a, S6b).
    Stop,
}

impl std::fmt::Display for Item {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Item::Event(l) => write!(f, "{l}"),
            Item::Quiescent => f.write_str("quiescent"),
            Item::In(c, v) => write!(f, "in({c}, {v})"),
            Item::Inspect(phi, FutState::None) => write!(f, "inspect({phi}) = None"),
            Item::Inspect(phi, FutState::Some(v)) => write!(f, "inspect({phi}) = Some({v})"),
            Item::Inspect(phi, FutState::Err(e)) => write!(f, "inspect({phi}) = Err({e})"),
            Item::Stop => f.write_str("stop"),
        }
    }
}

/// The text up to the parenthesis that closes the one at `open`, and the rest after it.
pub(crate) fn balanced(s: &str, open: usize) -> Result<(&str, &str), String> {
    let mut depth = 0usize;
    for (i, ch) in s.char_indices().skip_while(|(i, _)| *i < open) {
        match ch {
            '(' | '{' => depth += 1,
            ')' | '}' => {
                depth = depth.checked_sub(1).ok_or_else(|| format!("unbalanced `{ch}` in `{s}`"))?;
                if depth == 0 {
                    return Ok((&s[open + 1..i], &s[i + ch.len_utf8()..]));
                }
            }
            _ => {}
        }
    }
    Err(format!("unclosed parenthesis in `{s}`"))
}

/// The first whitespace-delimited word at nesting depth zero, and the rest.
fn word(s: &str) -> (&str, &str) {
    let mut depth = 0usize;
    for (i, ch) in s.char_indices() {
        match ch {
            '(' | '{' => depth += 1,
            ')' | '}' => depth = depth.saturating_sub(1),
            c if c.is_whitespace() && depth == 0 => return (&s[..i], &s[i..]),
            _ => {}
        }
    }
    (s, "")
}

fn error_value(s: &str) -> Result<ErrorValue, String> {
    let s = s.trim();
    if s == "fail" {
        Ok(ErrorValue::Fail)
    } else if s == "closed" {
        Ok(ErrorValue::Closed)
    } else if s == "dropped" {
        Ok(ErrorValue::Dropped)
    } else if s == "aborted" {
        Ok(ErrorValue::Aborted)
    } else if let Some(rest) = s.strip_prefix("poisoned(") {
        let inner = rest.strip_suffix(')').ok_or_else(|| format!("malformed error value `{s}`"))?;
        Ok(ErrorValue::Poisoned(Box::new(error_value(inner)?)))
    } else {
        Err(format!("`{s}` is not an error value"))
    }
}

fn value(prog: &Program, s: &str) -> Result<Term, String> {
    parse_value(prog, s.trim()).map_err(|d| format!("`{}`: {d}", s.trim()))
}

/// Parses one visible event: `c!v`, `err(e)`, `caught(e)` (v0.13), `✓` or `δ`.
pub fn parse_event(prog: &Program, s: &str) -> Result<Label, String> {
    let s = s.trim();
    match s {
        "✓" | "done" => return Ok(Label::Halt(Outcome::Completed)),
        "δ" | "deadlock" => return Ok(Label::Halt(Outcome::Deadlocked)),
        _ => {}
    }
    if let Some(rest) = s.strip_prefix("err(") {
        let inner = rest.strip_suffix(')').ok_or_else(|| format!("malformed event `{s}`"))?;
        return Ok(Label::Err(error_value(inner)?));
    }
    if let Some(rest) = s.strip_prefix("caught(") {
        let inner = rest.strip_suffix(')').ok_or_else(|| format!("malformed event `{s}`"))?;
        return Ok(Label::Caught(error_value(inner)?));
    }
    if let Some((c, v)) = s.split_once('!') {
        return Ok(Label::Out(Symbol::from(c.trim()), value(prog, v)?));
    }
    if let Some((c, v)) = s.split_once('?') {
        return Ok(Label::In(Symbol::from(c.trim()), value(prog, v)?));
    }
    Err(format!("`{s}` is not an event"))
}

/// Parses `inspect(φ) = None | Some(v) | Err(e)` at the start of `rest`; returns the
/// future, the expected store entry and the text after the assertion.
pub(crate) fn inspection<'a>(prog: &Program, rest: &'a str) -> Result<(Symbol, FutState, &'a str), String> {
    let (phi, after) = balanced(rest, "inspect".len())?;
    let after = after.trim_start().strip_prefix('=').ok_or("expected `=` after `inspect(…)`")?.trim_start();
    let (state, after) = if let Some(after) = after.strip_prefix("None") {
        (FutState::None, after)
    } else if after.starts_with("Some(") {
        let (v, after) = balanced(after, "Some".len())?;
        (FutState::Some(value(prog, v)?), after)
    } else if after.starts_with("Err(") {
        let (e, after) = balanced(after, "Err".len())?;
        (FutState::Err(error_value(e)?), after)
    } else {
        return Err(format!("expected None, Some(v) or Err(e) at `{after}`"));
    };
    Ok((Symbol::from(phi.trim()), state, after))
}

/// Parses a script. Values are read against the declarations of `prog`.
pub fn parse_script(prog: &Program, src: &str) -> Result<Vec<Item>, String> {
    let mut items = Vec::new();
    let mut rest = src.trim_start();
    while !rest.is_empty() {
        if let Some(after) = rest.strip_prefix("quiescent") {
            items.push(Item::Quiescent);
            rest = after;
        } else if let Some(after) = rest.strip_prefix("stop") {
            items.push(Item::Stop);
            rest = after;
        } else if rest.starts_with("inspect(") {
            let (phi, state, after) = inspection(prog, rest)?;
            items.push(Item::Inspect(phi, state));
            rest = after;
        } else if rest.starts_with("in(") {
            let (args, after) = balanced(rest, "in".len())?;
            let (c, v) = args.split_once(',').ok_or("expected `in(c, v)`")?;
            items.push(Item::In(Symbol::from(c.trim()), value(prog, v)?));
            rest = after;
        } else {
            let (w, after) = word(rest);
            items.push(Item::Event(parse_event(prog, w)?));
            rest = after;
        }
        rest = rest.trim_start();
    }
    Ok(items)
}
