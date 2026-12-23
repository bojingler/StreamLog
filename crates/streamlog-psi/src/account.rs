//! A schedule told for a reader: of its moves, those by which tasks start, reach one another
//! and end, each with the message or the value it is about.

use crate::explore::Move;
use crate::machine::{Machine, Rule, State};
use crate::report::{deadlock_report, shortened};
use std::collections::BTreeMap;
use streamlog_core::{Action, Cap, Label, Name, Outcome, Proc, TaskId, Term};

/// The most lines of an account that are shown; of a longer one, the last.
const SHOWN: usize = 60;

/// The names of the tasks: the procedure that each was started with, `main` for the first.
struct Cast(BTreeMap<TaskId, String>);

impl Cast {
    fn of(&self, id: &TaskId) -> String {
        match self.0.get(id) {
            Some(role) => format!("{role} (task {id})"),
            None => format!("task {id}"),
        }
    }
}

/// The message that a task sends or receives, as the program writes it.
fn message(value: &Term, caps: &[Name]) -> String {
    let mut parts = vec![value.to_string()];
    parts.extend(caps.iter().map(|f| format!("{f}!")));
    shortened(if caps.is_empty() { parts.remove(0) } else { format!("({})", parts.join(", ")) })
}

/// The channel of a send or a receive at the head of `proc`.
fn channel(proc: &Proc) -> Option<&Name> {
    match proc {
        Proc::Act(Action::Send(k, ..) | Action::Recv(k, ..), _) | Proc::On(k, ..) => match k {
            Term::Name(c) | Term::End(c, _) => Some(c),
            _ => None,
        },
        _ => None,
    }
}

/// The first message in the mailbox of the channel that `proc` is at.
fn waiting(s: &State, proc: &Proc) -> Option<String> {
    let m = s.mailboxes.get(channel(proc)?)?.queue.front()?;
    Some(message(&m.value, &m.caps))
}

/// Takes the moves of `moves` from `s`, and tells those that matter. `None` if they are not the
/// moves of an execution from there: the schedules of an exploration up to renaming may name a
/// task as it is in another state of the same class.
fn tell(machine: &Machine<'_>, s: &mut State, cast: &mut Cast, moves: &[Move]) -> Option<Vec<String>> {
    let mut out = Vec::new();
    for step in moves {
        let Move::Step { actor, rule, label } = step else {
            out.push(step.to_string());
            continue;
        };
        let proc = s.tasks.get(actor)?.proc.clone();
        let first = if matches!(rule, Rule::Recv | Rule::OnRecv) { waiting(s, &proc) } else { None };
        let before: Vec<TaskId> = s.tasks.keys().cloned().collect();
        let fired = match label {
            Label::In(_, v) => machine.step(s, actor, Some(v)),
            _ => machine.step_with(s, actor, *rule),
        }
        .ok()?;
        if fired.rule != *rule || fired.label != *label {
            return None;
        }
        let who = cast.of(actor);
        for id in s.tasks.keys().filter(|id| !before.contains(id)).cloned().collect::<Vec<_>>() {
            let role = match (&s.tasks[&id].proc, rule) {
                (Proc::Act(Action::Call(p, ..), _), Rule::Spawn | Rule::Group) => p.to_string(),
                _ => match cast.0.get(actor) {
                    Some(role) => role.clone(),
                    None => continue,
                },
            };
            cast.0.insert(id.clone(), role);
            let how = if *rule == Rule::Group { " as a group" } else { "" };
            out.push(format!("{who} starts {}{how}", cast.of(&id)));
        }
        match (rule, &proc) {
            _ if matches!(label, Label::In(..)) => out.push(format!("{who} takes the input {label}")),
            _ if label.is_visible() => out.push(format!("{who} shows {label}")),
            (Rule::Send, Proc::Act(Action::Send(_, value, caps), _)) => {
                let caps: Vec<Name> = caps
                    .iter()
                    .filter_map(|w| if let Cap::Fut(f) = w { Some(f.clone()) } else { None })
                    .collect();
                out.push(format!("{who} sends {} on {}", message(value, &caps), channel(&proc)?));
            }
            (Rule::Recv | Rule::OnRecv, _) => {
                out.push(format!("{who} receives {} from {}", first?, channel(&proc)?));
            }
            (Rule::Bind, Proc::Act(Action::Bind(Cap::Fut(f), t), _)) => {
                out.push(format!("{who} keeps the promise {}", shortened(format!("{f}! := {t}"))));
            }
            (Rule::OnEnd, _) => {
                out.push(format!("{who} finds {} closed", channel(&proc)?));
            }
            (Rule::End, _) => out.push(format!("{who} ends")),
            (Rule::Kill, _) => out.push(format!("{who} is ended with its group")),
            _ => {}
        }
    }
    Some(out)
}

/// The lines that show a schedule from the initial state of the program: an account of it, and
/// where the tasks stand at its end if that is a deadlock. Every move, numbered, if `every_move`
/// says so or if the moves cannot be told.
pub fn schedule_lines(machine: &Machine<'_>, moves: &[Move], every_move: bool) -> Vec<String> {
    let mut state = machine.initial();
    let mut cast = Cast(state.tasks.keys().map(|id| (id.clone(), "main".to_string())).collect());
    let told = if every_move { None } else { tell(machine, &mut state, &mut cast, moves) };
    let Some(told) = told else { return numbered(moves) };
    let left_out = told.len().saturating_sub(SHOWN);
    let mut out = Vec::new();
    if left_out > 0 {
        out.push(format!("… {left_out} earlier events are left out"));
    }
    out.extend(told.into_iter().skip(left_out));
    if machine.halt(&state) == Some(Outcome::Deadlocked) {
        out.extend(deadlock_report(&state).lines().map(str::to_string));
    }
    out
}

/// The moves of a schedule, numbered; a long one is cut.
pub fn numbered(moves: &[Move]) -> Vec<String> {
    const MOVES: usize = 200;
    let mut out: Vec<String> =
        moves.iter().take(MOVES).enumerate().map(|(i, step)| format!("{:>4}. {step}", i + 1)).collect();
    if moves.len() > MOVES {
        out.push(format!("      … and {} more", moves.len() - MOVES));
    }
    out
}
