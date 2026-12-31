//! The reference machine one transition at a time: `ref_start`, `ref_step`, `ref_state`
//! (docs/integrations/workspace-server.md, *The workspace server*).
//!
//! A stepper keeps a state of the reference machine (§3.1) and takes the transitions it is
//! told to: those of a task, those of a rule, an environment input (R-IN, which needs the
//! value), or the next ready task in turn. After every transition the state is validated
//! (§4.1: configuration typing, ownership, status coherence, and the search invariant
//! checked against the traversal witness each searching task carries, never by searching
//! for a prefix, which can hang: R19).

use crate::json::Json;
use crate::runs::input_line;
use std::sync::Arc;
use std::time::Instant;
use streamlog_core::{FutState, Label, Outcome, Printer, Program, Style, TaskId};
use streamlog_psi::{Enabled, Machine, State, Status, validate};

/// The longest process shown of a task.
const SHOWN: usize = 400;

/// The most tasks, mailboxes and futures a state lists.
const LISTED: usize = 50;

/// A state of the reference machine that a handle keeps.
pub struct Stepper {
    pub program: String,
    prog: Arc<Program>,
    state: State,
    /// The order in which ready tasks take their turn when no task is named.
    round: Vec<TaskId>,
    pub steps: u64,
    halted: Option<Outcome>,
}

/// A transition taken, as `ref_step` reports it.
pub struct Taken {
    pub actor: String,
    pub rule: String,
    /// The visible label, if the transition has one: `c!v`, `c?v`, `err(e)`, `✓`, `δ`.
    pub label: Option<String>,
}

impl Taken {
    pub fn shown(&self) -> String {
        if self.rule == "R-HALT" {
            return format!("R-HALT {}", self.label.as_deref().unwrap_or(""));
        }
        match &self.label {
            Some(l) => format!("task {} {} {l}", self.actor, self.rule),
            None => format!("task {} {}", self.actor, self.rule),
        }
    }
}

/// Why a series of steps ended before its count.
pub enum Ended {
    /// It took all the steps asked for.
    Count,
    /// R-HALT: no transition is left.
    Halted(Outcome),
    /// Only environment inputs are enabled: give one with `input`.
    Waiting(Vec<String>),
    /// The task or rule asked for has no transition enabled any more.
    NotEnabled(String),
    /// The backstop of time, or a cancellation.
    Interrupted,
}

fn shorten(text: String) -> String {
    if text.chars().count() <= SHOWN {
        text
    } else {
        format!("{} …", text.chars().take(SHOWN).collect::<String>())
    }
}

impl Stepper {
    pub fn start(program: String, prog: Program) -> Result<Stepper, String> {
        let prog = Arc::new(prog);
        let state = Machine::new(&prog)?.initial();
        Ok(Stepper { program, prog, state, round: Vec::new(), steps: 0, halted: None })
    }

    /// Takes up to `count` transitions. `task` names a task (`0.L`, `0.s1`), `rule` a rule
    /// (`R-SEND`, or `SEND`); with neither, the ready tasks take turns. `input` (`c?v` or
    /// `c v`) takes R-IN on a task receiving on `c`, once.
    pub fn step(
        &mut self,
        task: Option<&str>,
        rule: Option<&str>,
        input: Option<&str>,
        count: u64,
        deadline: Instant,
        cancelled: &mut dyn FnMut() -> bool,
    ) -> Result<(Vec<Taken>, Ended), String> {
        let prog = self.prog.clone();
        let machine = Machine::new(&prog)?;
        let rule = rule.map(|r| {
            let r = r.trim().to_ascii_uppercase();
            if r.starts_with("R-") { r } else { format!("R-{r}") }
        });
        let input = match input {
            None => None,
            Some(line) => match input_line(&prog, line)? {
                Some(i) => Some(i),
                None => return Err(format!("`{line}` is no input: write `c?v` or `c v`")),
            },
        };
        let mut taken = Vec::new();
        let count = if input.is_some() { 1 } else { count.max(1) };
        while (taken.len() as u64) < count {
            if let Some(outcome) = self.halted {
                return Ok((taken, Ended::Halted(outcome)));
            }
            if taken.len() % 64 == 63 && (Instant::now() >= deadline || cancelled()) {
                return Ok((taken, Ended::Interrupted));
            }
            let all = machine.enabled_all(&self.state);
            if let Some((id, Enabled::Stuck(why))) = all.iter().find(|(_, e)| matches!(e, Enabled::Stuck(_)))
            {
                return Err(format!(
                    "task {id} is stuck (progress fails, an error of the implementation): {why}"
                ));
            }
            let ready: Vec<&TaskId> =
                all.iter().filter(|(_, e)| matches!(e, Enabled::Step(_))).map(|(id, _)| id).collect();
            let receiving: Vec<(&TaskId, String)> = all
                .iter()
                .filter_map(|(id, e)| match e {
                    Enabled::Input(c) => Some((id, c.to_string())),
                    _ => None,
                })
                .collect();
            if ready.is_empty() && receiving.is_empty() && input.is_none() {
                // Terminal: exactly R-HALT applies.
                let outcome =
                    machine.halt(&self.state).ok_or("a state without transitions is not terminal")?;
                self.halted = Some(outcome);
                self.steps += 1;
                taken.push(Taken {
                    actor: "-".into(),
                    rule: "R-HALT".into(),
                    label: Some(Label::Halt(outcome).to_string()),
                });
                return Ok((taken, Ended::Halted(outcome)));
            }
            let (actor, value) = if let Some((c, v)) = &input {
                // R-IN: a task receiving on `c`, the one named if one is.
                let candidates: Vec<&TaskId> =
                    receiving.iter().filter(|(_, rc)| *rc == c.to_string()).map(|(id, _)| *id).collect();
                let chosen = match task {
                    Some(t) => candidates.iter().find(|id| id.to_string() == t).copied(),
                    None => candidates.first().copied(),
                };
                match chosen {
                    Some(id) => (id.clone(), Some(v.clone())),
                    None => {
                        let at: Vec<String> =
                            receiving.iter().map(|(id, c)| format!("task {id} on {c}")).collect();
                        return Err(format!(
                            "no task{} receives on `{c}`; receiving: {}",
                            task.map_or(String::new(), |t| format!(" {t}")),
                            if at.is_empty() { "none".into() } else { at.join(", ") }
                        ));
                    }
                }
            } else {
                let fits = |id: &TaskId| {
                    task.is_none_or(|t| id.to_string() == t)
                        && rule.as_ref().is_none_or(|r| {
                            // Every rule the task may take: two at a send on a channel abandoned
                            // but not plainly so (v0.13.2).
                            matches!(all.iter().find(|(i, _)| i == id), Some((_, Enabled::Step(_))))
                                && machine.alternatives(&self.state, id).iter().any(|rr| rr.to_string() == *r)
                        })
                };
                let ready: Vec<&TaskId> = ready.into_iter().filter(|id| fits(id)).collect();
                if ready.is_empty() {
                    if task.is_none() && rule.is_none() {
                        return Ok((
                            taken,
                            Ended::Waiting(receiving.iter().map(|(_, c)| c.clone()).collect()),
                        ));
                    }
                    let what = match (task, &rule) {
                        (Some(t), Some(r)) => format!("task {t} has no {r} enabled"),
                        (Some(t), None) => match all.iter().find(|(id, _)| id.to_string() == t) {
                            None => format!("there is no task {t}"),
                            Some((_, Enabled::Input(c))) => {
                                format!("task {t} receives on `{c}`: give an input")
                            }
                            Some(_) => format!("task {t} is suspended"),
                        },
                        (None, Some(r)) => format!("no task has {r} enabled"),
                        (None, None) => unreachable!(),
                    };
                    return Ok((taken, Ended::NotEnabled(what)));
                }
                // The ready tasks in turn, as the round-robin schedule of `ref run` takes them.
                self.round.retain(|id| ready.contains(&id));
                if self.round.is_empty() {
                    self.round = ready.iter().rev().map(|id| (*id).clone()).collect();
                }
                (self.round.pop().expect("a ready task"), None)
            };
            // The rule asked for, where the task has a choice (R-SEND beside R-SEND-GONE).
            let named = match (&rule, &value) {
                (Some(r), None) => {
                    machine.alternatives(&self.state, &actor).into_iter().find(|rr| rr.to_string() == *r)
                }
                _ => None,
            };
            let fired = match named {
                Some(chosen) => machine.step_with(&mut self.state, &actor, chosen)?,
                None => machine.step(&mut self.state, &actor, value.as_ref())?,
            };
            self.steps += 1;
            validate(&machine, &self.state).map_err(|why| {
                format!(
                    "the state after {} of task {} is not well-typed (an error of the implementation): {why}",
                    fired.rule, fired.actor
                )
            })?;
            taken.push(Taken {
                actor: fired.actor.to_string(),
                rule: fired.rule.to_string(),
                label: fired.label.is_visible().then(|| fired.label.to_string()),
            });
        }
        Ok((taken, Ended::Count))
    }

    /// The state, as text and as data: every task with its status, its process and the
    /// transition it has enabled; the mailboxes and the futures; and whether the state is
    /// well-typed.
    pub fn describe(&self) -> (String, Json) {
        let mut p = Printer::new(Style::Unicode);
        let machine = Machine::new(&self.prog);
        let mut lines = Vec::new();
        let mut tasks = Vec::new();
        for (id, task) in self.state.tasks.iter().take(LISTED) {
            let status = match &task.status {
                Status::Run => "run".to_string(),
                Status::Srch(stack, answers) => {
                    format!("srch ({} branches, {} answers)", stack.len(), answers.len())
                }
                Status::WaitF(n) => format!("waitf({})", p.name(n)),
                Status::WaitC(n) => format!("waitc({})", p.name(n)),
                Status::Blk(n) => format!("blk({})", p.name(n)),
            };
            let enabled = match machine.as_ref().map(|m| m.enabled(&self.state, id)) {
                Ok(Enabled::Step(_)) => machine
                    .as_ref()
                    .map(|m| {
                        m.alternatives(&self.state, id)
                            .iter()
                            .map(|r| r.to_string())
                            .collect::<Vec<_>>()
                            .join(" or ")
                    })
                    .unwrap_or_default(),
                Ok(Enabled::Input(c)) => format!("R-IN on {c}: needs an input"),
                Ok(Enabled::Suspended) => "none (suspended)".into(),
                Ok(Enabled::Stuck(why)) => format!("none: stuck, {why}"),
                Err(why) => why.clone(),
            };
            let process = shorten(p.proc(&task.proc));
            lines.push(format!("task {id}  {status}  next: {enabled}\n    {process}"));
            tasks.push(Json::obj([
                ("id", Json::str(id.to_string())),
                ("status", Json::str(status)),
                ("enabled", Json::str(enabled)),
                ("process", Json::str(process)),
            ]));
        }
        if self.state.tasks.len() > LISTED {
            lines.push(format!("… and {} more tasks", self.state.tasks.len() - LISTED));
        }
        let mut mailboxes = Vec::new();
        for (n, mb) in self.state.mailboxes.iter().take(LISTED) {
            // A message with capabilities shows them after `;` (v0.13).
            let messages: Vec<String> = mb
                .queue
                .iter()
                .map(|m| {
                    let v = p.term(&m.value);
                    if m.caps.is_empty() {
                        v
                    } else {
                        let caps: Vec<String> = m.caps.iter().map(|f| format!("{}!", p.name(f))).collect();
                        format!("{v} ; {}", caps.join(", "))
                    }
                })
                .collect();
            lines.push(format!(
                "mailbox {}  {}/{}  [{}]",
                p.name(n),
                messages.len(),
                mb.capacity,
                messages.join(", ")
            ));
            mailboxes.push(Json::obj([
                ("name", Json::str(p.name(n))),
                ("capacity", Json::int(mb.capacity)),
                ("messages", Json::Arr(messages.into_iter().map(Json::Str).collect())),
            ]));
        }
        let mut futures = Vec::new();
        for (n, f) in self.state.futures.iter().take(LISTED) {
            let shown = match f {
                FutState::None => "none".to_string(),
                FutState::Some(t) => p.term(t),
                FutState::Err(e) => format!("err({e})"),
            };
            lines.push(format!("future {} = {shown}", p.name(n)));
            futures.push(Json::obj([("name", Json::str(p.name(n))), ("state", Json::str(shown))]));
        }
        let verdict = match &machine {
            Ok(m) => validate(m, &self.state),
            Err(why) => Err(why.clone()),
        };
        match &verdict {
            Ok(()) => lines.push(
                "well-typed (configuration typing, ownership, status coherence, search invariant by witness)"
                    .into(),
            ),
            Err(why) => lines.push(format!("NOT well-typed: {why}")),
        }
        if let Some(outcome) = self.halted {
            lines.insert(0, format!("halted: {}", Label::Halt(outcome)));
        }
        lines.insert(0, format!("{} after {} transitions", self.program, self.steps));
        let data = Json::obj([
            ("steps", Json::int(self.steps as i64)),
            ("halted", self.halted.map_or(Json::Null, |o| Json::str(Label::Halt(o).to_string()))),
            ("tasks", Json::Arr(tasks)),
            ("mailboxes", Json::Arr(mailboxes)),
            ("futures", Json::Arr(futures)),
            ("well_typed", Json::Bool(verdict.is_ok())),
            ("why_not", verdict.err().map_or(Json::Null, Json::Str)),
        ]);
        (lines.join("\n"), data)
    }
}
