//! The reference machine under the controlled harness of specification §5.1.
//!
//! The reference machine has no batches and stages nothing: a `tabled all` or `@gpu all`
//! query is the single transition taken under its `commit`.

use crate::explore::inspect;
use crate::machine::{Enabled, Machine, Rule, State, Status};
use crate::validate::validate;
use std::collections::BTreeMap;
use streamlog_core::{Action, Cap, FutState, Label, Name, Outcome, Proc, Symbol, TaskId, Term};
use streamlog_harness::{Controlled, Notification, Position};

/// A component of a test program: a sequential process built from `∃`, the collection
/// forms, unification, output on `Ext`, and `wait` / bind on futures (§5.1).
fn component_in_fragment(p: &Proc) -> Result<(), String> {
    match p {
        Proc::Nil => Ok(()),
        Proc::Exists(_, _, rest) => component_in_fragment(rest),
        Proc::Act(action, rest) => {
            match action {
                Action::All(..) | Action::Unify(..) => {}
                Action::Send(Term::Name(Name::Ext(_)), _, _) => {}
                Action::Wait(Term::Name(_), _) | Action::Bind(Cap::Fut(_), _) => {}
                other => {
                    return Err(format!(
                        "`{}` is outside the fragment of the controlled harness",
                        Proc::act(other.clone(), Proc::Nil)
                    ));
                }
            }
            component_in_fragment(rest)
        }
        Proc::If(..) => Err("`if` is outside the fragment of the controlled harness".into()),
        Proc::On(..) => Err("`on` is outside the fragment of the controlled harness".into()),
        Proc::Par(..) => {
            Err("`|` inside a component is outside the fragment of the controlled harness".into())
        }
        Proc::NewChan(..) | Proc::NewFut(..) => {
            Err("a `ν` binder inside a component is outside the fragment of the controlled harness".into())
        }
    }
}

fn at_query(state: &State, id: &TaskId) -> bool {
    state
        .tasks
        .get(id)
        .is_some_and(|t| t.status == Status::Run && matches!(t.proc, Proc::Act(Action::All(..), _)))
}

/// A run of a test program on the reference machine, driven by harness commands.
pub struct ControlledRun<'m, 'p> {
    machine: &'m Machine<'p>,
    pub state: State,
    labels: Vec<(String, TaskId)>,
    /// How many queries each task has committed.
    committed: BTreeMap<String, usize>,
    events: Vec<Label>,
    /// Steps a single command may take before it is reported as "no outcome within budget".
    pub budget: usize,
    /// Whether configuration typing (§4.1) is checked after every transition.
    pub validating: bool,
}

impl<'m, 'p> ControlledRun<'m, 'p> {
    /// Initialization (§5.1): R-NEWF for the prefix binders in textual order, then the
    /// R-PAR steps that split the composition, until every component is a task. `labels`
    /// names the components in textual order; a program with one component may pass none
    /// and gets the label `T`.
    pub fn new(machine: &'m Machine<'p>, labels: &[&str]) -> Result<ControlledRun<'m, 'p>, String> {
        let mut state = machine.initial();
        let root = TaskId::root();
        while machine.enabled(&state, &root) == Enabled::Step(Rule::NewF) {
            machine.step(&mut state, &root, None)?;
        }
        let mut components = Vec::new();
        let mut todo = vec![root];
        // Depth-first, left before right: the components in textual order.
        while let Some(id) = todo.pop() {
            if matches!(state.tasks[&id].proc, Proc::Par(..)) {
                machine.step(&mut state, &id, None)?;
                todo.push(id.right());
                todo.push(id.left());
            } else {
                components.push(id);
            }
        }
        for id in &components {
            component_in_fragment(&state.tasks[id].proc)?;
        }
        let labels: Vec<String> = match (labels, components.len()) {
            ([], 1) => vec!["T".to_string()],
            (given, n) if given.len() == n => given.iter().map(|l| l.to_string()).collect(),
            (given, n) => {
                return Err(format!(
                    "the program has {n} component(s), but {} label(s) were given",
                    given.len()
                ));
            }
        };
        validate(machine, &state).map_err(|why| format!("after initialization: {why}"))?;
        Ok(ControlledRun {
            machine,
            state,
            committed: labels.iter().map(|l| (l.clone(), 0)).collect(),
            labels: labels.into_iter().zip(components).collect(),
            events: Vec::new(),
            budget: 1_000_000,
            validating: true,
        })
    }

    fn id(&self, label: &str) -> Result<TaskId, String> {
        self.labels
            .iter()
            .find(|(l, _)| l == label)
            .map(|(_, id)| id.clone())
            .ok_or_else(|| format!("there is no task labelled `{label}`"))
    }

    /// One transition of `id`, recorded and validated.
    fn step(&mut self, id: &TaskId) -> Result<(Rule, Label), String> {
        let fired = self.machine.step(&mut self.state, id, None)?;
        if fired.label.is_visible() {
            self.events.push(fired.label.clone());
        }
        if self.validating {
            validate(self.machine, &self.state)
                .map_err(|why| format!("after {:?} of task {id}: {why}", fired.rule))?;
        }
        Ok((fired.rule, fired.label))
    }

    /// *Wakes*: the R-WAKE step of every task suspended on a future that the command has
    /// resolved. These are the only steps a command performs for a task it does not name.
    fn wakes(&mut self, notes: &mut Vec<Notification>) -> Result<(), String> {
        for (label, id) in self.labels.clone() {
            let suspended = self.state.tasks.get(&id).is_some_and(|t| matches!(t.status, Status::WaitF(_)));
            if suspended && self.machine.enabled(&self.state, &id) == Enabled::Step(Rule::Wake) {
                self.step(&id)?;
                notes.push(Notification::Woken(label));
            }
        }
        Ok(())
    }
}

impl Controlled for ControlledRun<'_, '_> {
    fn labels(&self) -> Vec<String> {
        self.labels.iter().map(|(l, _)| l.clone()).collect()
    }

    fn position(&self, label: &str) -> Result<Position, String> {
        let id = self.id(label)?;
        Ok(match self.state.tasks.get(&id) {
            None => Position::Gone,
            Some(task) if matches!(task.status, Status::WaitF(_)) => Position::Suspended,
            Some(_) if at_query(&self.state, &id) => Position::AtQuery(self.committed[label] + 1),
            Some(_) => Position::Run,
        })
    }

    fn release(&mut self, label: &str) -> Result<Vec<Notification>, String> {
        let id = self.id(label)?;
        match self.position(label)? {
            Position::Run => {}
            Position::Gone => return Err(format!("`{label}` has ended or failed")),
            Position::Suspended => {
                return Err(format!("`{label}` is suspended; the command that resolves its future wakes it"));
            }
            Position::AtQuery(n) => {
                return Err(format!(
                    "`{label}` stands at its query {n}; the next command for it must be commit({label},{n})"
                ));
            }
        }
        let mut notes = Vec::new();
        let mut steps = 0usize;
        loop {
            if at_query(&self.state, &id) {
                notes.push(Notification::Reach(label.to_string(), self.committed[label] + 1));
                break;
            }
            let (rule, event) = self.step(&id)?;
            if rule == Rule::End {
                notes.push(Notification::Ended(label.to_string()));
                break;
            }
            if matches!(event, Label::Err(_)) {
                notes.push(Notification::Failed(label.to_string()));
                break;
            }
            if rule == Rule::WaitSusp {
                notes.push(Notification::Suspended(label.to_string()));
                break;
            }
            steps += 1;
            if steps > self.budget {
                return Err(format!(
                    "release({label}): no stop point within the budget of {} steps",
                    self.budget
                ));
            }
        }
        self.wakes(&mut notes)?;
        Ok(notes)
    }

    fn commit(&mut self, label: &str, n: usize) -> Result<Vec<Notification>, String> {
        let id = self.id(label)?;
        match self.position(label)? {
            Position::AtQuery(m) if m == n => {}
            Position::AtQuery(m) => return Err(format!("`{label}` stands at its query {m}, not {n}")),
            Position::Run => {
                return Err(format!(
                    "`{label}` is between queries; the next command for it must be release({label})"
                ));
            }
            Position::Suspended => return Err(format!("`{label}` is suspended")),
            Position::Gone => return Err(format!("`{label}` has ended or failed")),
        }
        let mut notes = Vec::new();
        let mut steps = 0usize;
        loop {
            let (rule, _) = self.step(&id)?;
            match rule {
                Rule::AllDone | Rule::TabAll | Rule::GpuAll => {
                    *self.committed.get_mut(label).expect("a labelled task") += 1;
                    notes.push(Notification::Committed(label.to_string(), n));
                    if at_query(&self.state, &id) {
                        notes.push(Notification::Reach(label.to_string(), n + 1));
                    }
                    break;
                }
                Rule::AllFail | Rule::TabFail | Rule::GpuFail => {
                    notes.push(Notification::Failed(label.to_string()));
                    break;
                }
                Rule::Query | Rule::Search | Rule::AllAns => {}
                other => {
                    return Err(format!("commit({label},{n}): unexpected rule {other:?} inside a query"));
                }
            }
            steps += 1;
            if steps > self.budget {
                return Err(format!(
                    "commit({label},{n}): no outcome within the budget of {} steps",
                    self.budget
                ));
            }
        }
        self.wakes(&mut notes)?;
        Ok(notes)
    }

    fn inspect(&self, future: &Symbol) -> Option<FutState> {
        inspect(&self.state, future)
    }

    fn events(&self) -> Vec<Label> {
        self.events.clone()
    }

    fn outcome(&mut self) -> Result<Outcome, String> {
        self.machine.halt(&self.state).ok_or_else(|| {
            let movable: Vec<String> = self
                .labels
                .iter()
                .filter(|(_, id)| matches!(self.machine.enabled(&self.state, id), Enabled::Step(_) | Enabled::Input(_)))
                .map(|(l, _)| l.clone())
                .collect();
            format!("the script is exhausted, but the state is not terminal (still able to move: {}): the script does not fit the program", movable.join(", "))
        })
    }
}
