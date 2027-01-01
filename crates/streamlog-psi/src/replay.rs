//! Record and replay (W4; `docs/reference/cli.md`, *Record and replay*): `streamlog run --record
//! <file>` writes what the parallel runtime did, and `streamlog replay <program> <file>`
//! runs the reference machine along it and checks that the run is one of its executions.
//!
//! The record names tasks by their paths (`Task::path`, the reference machine's `TaskId`)
//! and holds, for each channel, the order of its sends (R-SEND) and receives (R-RECV and
//! R-ON-RECV); the visible labels in their order, each with its task; how many of its steps
//! that a failure cuts off each member of a group took; and the channels each task allocated,
//! in order, by which the replay pairs the runtime's numbers with the reference machine's
//! names. Every other step of a task is its own and commutes with every other task's, so the replay
//! takes those freely, in turn. Futures need no entry: one binder, and every reader after it.

use crate::collect::{collect, store_size};
use crate::machine::{Enabled, Machine, Occurrence, Rule, State, doomed, held_names};
use crate::validate;
use std::collections::{BTreeMap, BTreeSet, HashMap, VecDeque};
use std::hash::BuildHasher;
use streamlog_core::{Action, Label, Name, Outcome, Proc, Program, TaskId, Term};

/// The first line of a record.
pub const HEADER: &str = "% streamlog record 2";

/// The first line of the records of `0.3.19` to `0.3.41`, which left out the receives of `on`:
/// where two tasks read one channel so, such a record does not say which of them got a message.
const HEADER_1: &str = "% streamlog record 1";

/// A record, read.
#[derive(Default, Debug)]
struct Record {
    /// Per task, the runtime's numbers of the channels it allocated, in order.
    allocs: BTreeMap<String, VecDeque<u32>>,
    /// Per channel (the runtime's number), its steps: the task, and whether a send.
    chans: BTreeMap<u32, VecDeque<(String, bool)>>,
    /// Per member of a group, how many of its steps ([`cut_by_a_failure`]) the run took.
    members: BTreeMap<String, usize>,
    /// The visible labels, each with its task.
    events: VecDeque<(String, String)>,
    /// The tasks of the `drop` entries of the books log, in order (programs that keep books,
    /// C39): a hint for the order in which the replay tries dropping steps.
    drops: Vec<String>,
    /// The exit status of the run.
    status: u8,
    /// The run was ended while its tasks could move (`cut`): the record is all there was.
    cut: bool,
}

/// What the replay of a cut run says when it has followed the record to its end.
const AS_FAR: &str = "as far as the run went before it was ended";

/// In a run that was cut off, and before a step that sets a mark, how many steps in turn may
/// bring the record no further before the replay also tries the steps it defers ([`Search`]).
const PATIENCE: usize = 256;

/// How much the search holds ([`Search`]). The verdict and its text do not depend on it, which
/// the tests show with other values than the default.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Memory {
    /// The states of this many visits used last are held in full, and of as many for each
    /// doubling of the length of the path; at least two.
    pub window: usize,
    /// The bits of the hash by which a state is looked up, at most 64.
    pub hash_bits: u32,
}

impl Default for Memory {
    fn default() -> Memory {
        Memory { window: 16, hash_bits: 64 }
    }
}

fn read(text: &str) -> Result<Record, String> {
    let mut r = Record::default();
    let mut lines = text.lines();
    match lines.next() {
        Some(HEADER) => {}
        Some(HEADER_1) => {
            return Err(
                "a record of format 1, written by 0.3.19 to 0.3.41, which left out the receives of `on`: \
                        record the run again"
                    .to_string(),
            );
        }
        _ => return Err(format!("not a record: the first line is not `{HEADER}`")),
    }
    let mut status = None;
    for (n, line) in lines.enumerate() {
        let bad = || format!("line {}: `{line}` is no entry of a record", n + 2);
        let mut words = line.splitn(3, ' ');
        match (words.next(), words.next(), words.next()) {
            // A future a task allocated (records of programs that keep books): not needed here.
            (Some("alloc"), Some(_), Some(id)) if id.starts_with('f') => {
                id[1..].parse::<u32>().map_err(|_| bad())?;
            }
            (Some("drop"), Some(who), Some(_)) => r.drops.push(who.to_string()),
            (Some("held" | "gone" | "end"), Some(_), Some(c)) => {
                c.parse::<u32>().map_err(|_| bad())?;
            }
            (Some("alloc"), Some(who), Some(id)) => {
                r.allocs.entry(who.to_string()).or_default().push_back(id.parse().map_err(|_| bad())?)
            }
            (Some("chan"), Some(id), Some(rest)) => {
                let (op, who) = rest.split_once(' ').ok_or_else(bad)?;
                let send = match op {
                    "send" => true,
                    "recv" => false,
                    _ => return Err(bad()),
                };
                r.chans.entry(id.parse().map_err(|_| bad())?).or_default().push_back((who.to_string(), send));
            }
            (Some("member"), Some(who), Some(steps)) => {
                r.members.insert(who.to_string(), steps.parse().map_err(|_| bad())?);
            }
            (Some("event"), Some(who), Some(label)) => {
                r.events.push_back((who.to_string(), label.to_string()))
            }
            (Some("cut"), None, None) => r.cut = true,
            (Some("status"), Some(s), None) => status = Some(s.parse().map_err(|_| bad())?),
            (Some(w), ..) if w.starts_with('%') => {}
            (None, ..) => {}
            _ => return Err(bad()),
        }
    }
    r.status = status.ok_or("the record has no `status` line: the run did not end")?;
    Ok(r)
}

/// The channel a task's R-SEND, R-RECV or R-ON-RECV is about to use.
fn channel_of(s: &State, id: &streamlog_core::TaskId) -> Option<Name> {
    let task = s.tasks.get(id)?;
    let (Proc::Act(Action::Send(k, ..) | Action::Recv(k, ..), _) | Proc::On(k, ..)) = &task.proc else {
        return None;
    };
    match k {
        Term::Name(n) | Term::End(n, _) => Some(n.clone()),
        _ => None,
    }
}

/// Rules whose step shows a label, as far as the replay needs to know before it takes one;
/// after every step the label itself is compared with the record.
fn visible(rule: Rule) -> bool {
    matches!(
        rule,
        Rule::Out
            | Rule::UnifyFail
            | Rule::OnceNo
            | Rule::AllFail
            | Rule::GpuFail
            | Rule::TabFail
            | Rule::WaitErr
            | Rule::SendGone
            | Rule::RecvEnd
    )
}

/// Replays the record on the reference machine. `Ok` with a summary if the run of the
/// parallel runtime is an execution of the reference machine; `Err` with the first step
/// at which it is not.
///
/// `input` reads the value of a recorded input `c?v` (the text `v`) at the program's types;
/// the command line passes the reader of `streamlog_syntax`.
pub fn replay(
    prog: &Program,
    text: &str,
    max_steps: usize,
    validating: bool,
    input: &dyn Fn(&str) -> Result<Term, String>,
) -> Result<String, String> {
    let mut r = read(text)?;
    if prog.v013_feature().is_some() {
        return search(prog, r, max_steps, validating, input, Memory::default()).0;
    }
    let machine = Machine::new(prog)?;
    let mut s = machine.initial();
    // The reference machine's names of the channels, paired with the runtime's numbers.
    let mut numbers: BTreeMap<Name, u32> = BTreeMap::new();
    let mut known: BTreeSet<Name> = s.mailboxes.keys().cloned().collect();
    let (mut steps, mut turn) = (0usize, 0usize);
    // The size of the store at which it is collected next ([`crate::collect`]): whenever it has
    // doubled, so that a step costs what the live state costs and not what the run ever made.
    let mut room = 0usize;
    let expected = |r: &Record| -> String {
        let mut parts = Vec::new();
        if let Some((who, label)) = r.events.front() {
            parts.push(format!("the event {label} of task {who}"));
        }
        for (id, q) in &r.chans {
            if let Some((who, send)) = q.front() {
                parts.push(format!(
                    "a {} on channel {id} by task {who}",
                    if *send { "send" } else { "receive" }
                ));
            }
        }
        if parts.is_empty() { "nothing more".to_string() } else { parts.join("; ") }
    };
    loop {
        // A run that was cut off has no end to compare: its record, followed to the end, is
        // the beginning of an execution. The tasks could go on, for ever perhaps.
        if r.cut
            && r.events.is_empty()
            && r.chans.values().all(VecDeque::is_empty)
            && r.allocs.values().all(VecDeque::is_empty)
        {
            return Ok(format!("the run is an execution of the reference machine: {steps} steps, {AS_FAR}"));
        }
        if let Some(outcome) = machine.halt(&s) {
            let shown = Label::Halt(outcome).to_string();
            let ok = match outcome {
                streamlog_core::Outcome::Completed => r.status <= 1,
                streamlog_core::Outcome::Deadlocked => r.status == 2 || r.status == 3,
            };
            if !ok || !r.events.is_empty() || r.chans.values().any(|q| !q.is_empty()) {
                return Err(format!(
                    "the reference machine halted with {shown} after {steps} steps; the record expects {} and status {}",
                    expected(&r),
                    r.status
                ));
            }
            return Ok(format!(
                "the run is an execution of the reference machine: {steps} steps, outcome {shown}"
            ));
        }
        let all = machine.enabled_all(&s);
        let n = all.len();
        let mut chosen: Option<(streamlog_core::TaskId, Rule, Option<Term>)> = None;
        // Local steps first, each task in turn, so that no task is left behind.
        for pass in 0..2 {
            for k in 0..n {
                let (id, e) = &all[(turn + k) % n];
                let who = id.to_string();
                let pick = match e {
                    Enabled::Step(rule @ (Rule::Send | Rule::Recv)) if pass == 1 => {
                        let c = channel_of(&s, id);
                        match c.as_ref().and_then(|c| numbers.get(c)) {
                            Some(number) => r
                                .chans
                                .get(number)
                                .and_then(|q| q.front())
                                .is_some_and(|(w, send)| *w == who && *send == (*rule == Rule::Send))
                                .then_some((*rule, None)),
                            None => None,
                        }
                    }
                    Enabled::Step(rule) if visible(*rule) => (pass == 1
                        && r.events.front().is_some_and(|(w, _)| *w == who))
                    .then_some((*rule, None)),
                    Enabled::Step(Rule::Send | Rule::Recv) => None,
                    // The run was cut off before the task came to this allocation.
                    Enabled::Step(Rule::NewC)
                        if r.cut && r.allocs.get(&who).is_none_or(VecDeque::is_empty) =>
                    {
                        None
                    }
                    Enabled::Step(rule) if pass == 0 => Some((*rule, None)),
                    Enabled::Input(c) if pass == 1 => match r.events.front() {
                        Some((w, label)) if *w == who => match label.strip_prefix(&format!("{c}?")) {
                            Some(v) => {
                                let v = input(v)
                                    .map_err(|d| format!("the input `{label}` of the record: {d}"))?;
                                Some((Rule::In, Some(v)))
                            }
                            None => None,
                        },
                        _ => None,
                    },
                    _ => None,
                };
                if let Some((rule, input)) = pick {
                    chosen = Some((id.clone(), rule, input));
                    turn = (turn + k + 1) % n.max(1);
                    break;
                }
            }
            if chosen.is_some() {
                break;
            }
        }
        let Some((id, rule, input)) = chosen else {
            // Waiting: the run ended at the end of its input (status 4) with nothing left.
            if r.status == 4 && r.events.is_empty() && r.chans.values().all(VecDeque::is_empty) {
                return Ok(format!(
                    "the run is an execution of the reference machine: {steps} steps, then waiting for input"
                ));
            }
            return Err(format!(
                "after {steps} steps the reference machine can take no step that the record allows; it expects {}",
                expected(&r)
            ));
        };
        let who = id.to_string();
        let channel = matches!(rule, Rule::Send | Rule::Recv).then(|| channel_of(&s, &id)).flatten();
        let fired = machine.step(&mut s, &id, input.as_ref())?;
        steps += 1;
        if steps > max_steps {
            return Err(format!("the replay took more than {max_steps} steps"));
        }
        match fired.rule {
            Rule::NewC => {
                let fresh: Vec<Name> = s.mailboxes.keys().filter(|c| !known.contains(*c)).cloned().collect();
                for c in fresh {
                    let number =
                        r.allocs.get_mut(&who).and_then(VecDeque::pop_front).ok_or_else(|| {
                            format!("task {who} allocates a channel the record does not have")
                        })?;
                    known.insert(c.clone());
                    numbers.insert(c, number);
                }
            }
            Rule::Send | Rule::Recv => {
                if let Some(number) = channel.and_then(|c| numbers.get(&c).copied()) {
                    r.chans.get_mut(&number).and_then(VecDeque::pop_front);
                }
            }
            _ => {}
        }
        if !matches!(fired.label, Label::Tau) {
            let label = fired.label.to_string();
            match r.events.pop_front() {
                Some((w, l)) if w == who && l == label => {}
                other => {
                    return Err(format!(
                        "step {steps}: task {who} shows {label} by {}, and the record has {}",
                        fired.rule,
                        other.map_or("no more events".to_string(), |(w, l)| format!("{l} of task {w}"))
                    ));
                }
            }
        }
        if store_size(&s) >= room {
            // What the record still has under the number of a channel that goes stays there, and
            // the run is refused for it at the end, as if the channel were still here.
            for c in collect(&mut s) {
                known.remove(&c);
                numbers.remove(&c);
            }
            room = 2 * store_size(&s) + 64;
        }
        if validating {
            validate(&machine, &s)
                .map_err(|why| format!("configuration typing fails after step {steps}: {why}"))?;
        }
    }
}

/// The logs of a record, by position, with its tasks numbered.
struct Logs {
    /// The number of each task that the record names.
    numbers: HashMap<String, u32>,
    tasks: Vec<TaskLog>,
    /// Per channel (the runtime's number), its steps: the task, and whether a send.
    chans: BTreeMap<u32, Vec<(u32, bool)>>,
    /// The visible labels, each with its task.
    events: Vec<(u32, String)>,
    /// How many `drop` entries of the books log there are.
    drops: usize,
    /// How many entries a run must follow: the labels, the steps on channels, and the steps
    /// that a failure cuts off.
    entries: usize,
    /// How many channels the tasks allocated.
    allocs: usize,
    /// The numbers that the record gives to more than one channel. No run does, for a recorded
    /// one reclaims nothing; the steps under such a number are followed as those of one channel.
    shared: BTreeSet<u32>,
    status: u8,
    cut: bool,
}

/// What the record says of one task.
#[derive(Default)]
struct TaskLog {
    name: String,
    /// The runtime's numbers of the channels it allocated, in order.
    allocs: Vec<u32>,
    /// How many of its steps a failure could have cut off ([`cut_by_a_failure`]).
    members: usize,
    /// How many entries it has to follow, `members` included, the allocations left out.
    entries: usize,
    /// The positions of its `drop` entries in the books log.
    drops: Vec<usize>,
}

impl Logs {
    fn new(r: Record) -> Logs {
        let mut logs = Logs {
            numbers: HashMap::new(),
            tasks: Vec::new(),
            chans: BTreeMap::new(),
            events: Vec::with_capacity(r.events.len()),
            drops: r.drops.len(),
            entries: 0,
            allocs: 0,
            shared: BTreeSet::new(),
            status: r.status,
            cut: r.cut,
        };
        let mut given = BTreeSet::new();
        for (who, allocs) in r.allocs {
            logs.allocs += allocs.len();
            logs.shared.extend(allocs.iter().filter(|c| !given.insert(**c)));
            logs.task_mut(&who).1.allocs = allocs.into();
        }
        for (who, k) in r.members {
            let task = logs.task_mut(&who).1;
            (task.members, task.entries) = (k, k);
            logs.entries += k;
        }
        for (c, steps) in r.chans {
            logs.entries += steps.len();
            let steps = steps.into_iter().map(|(who, send)| (logs.entry_of(&who), send)).collect();
            logs.chans.insert(c, steps);
        }
        for (who, label) in r.events {
            logs.entries += 1;
            let who = logs.entry_of(&who);
            logs.events.push((who, label));
        }
        for (k, who) in r.drops.iter().enumerate() {
            logs.task_mut(who).1.drops.push(k);
        }
        logs
    }

    fn task_mut(&mut self, who: &str) -> (u32, &mut TaskLog) {
        let k = match self.numbers.get(who) {
            Some(k) => *k,
            None => {
                let k = self.tasks.len() as u32;
                self.numbers.insert(who.to_string(), k);
                self.tasks.push(TaskLog { name: who.to_string(), ..TaskLog::default() });
                k
            }
        };
        (k, &mut self.tasks[k as usize])
    }

    /// The number of the task, with one more entry to follow.
    fn entry_of(&mut self, who: &str) -> u32 {
        let (k, task) = self.task_mut(who);
        task.entries += 1;
        k
    }

    fn task(&self, id: &TaskId) -> Option<(u32, &TaskLog)> {
        self.numbers.get(&id.to_string()).map(|k| (*k, &self.tasks[*k as usize]))
    }

    /// Whether the task has nothing left to do that the record shows: no step on a channel, no
    /// visible label, no channel to allocate, and no step that a failure in its group cuts off.
    fn done(&self, id: &TaskId, cur: &Cursor) -> bool {
        let at = cur.tasks.get(id).copied().unwrap_or_default();
        self.task(id).is_none_or(|(_, t)| at.entries == t.entries && at.allocs == t.allocs.len())
    }

    /// How many `drop` entries after the first `passed` the task's next one comes.
    fn hint(&self, id: &TaskId, passed: usize) -> Option<usize> {
        let drops = &self.task(id)?.1.drops;
        drops.get(drops.partition_point(|k| *k < passed.min(self.drops))).map(|k| k - passed)
    }

    /// What the record goes on with after what `trail` followed.
    fn expected(&self, trail: &Trail) -> String {
        let name = |who: u32| &self.tasks[who as usize].name;
        let mut parts = Vec::new();
        if let Some((who, label)) = self.events.get(trail.events) {
            parts.push(format!("the event {label} of task {}", name(*who)));
        }
        for (id, q) in &self.chans {
            if let Some((who, send)) = q.get(trail.chans.get(id).copied().unwrap_or(0)) {
                parts.push(format!(
                    "a {} on channel {id} by task {}",
                    if *send { "send" } else { "receive" },
                    name(*who)
                ));
            }
        }
        if parts.is_empty() {
            let mut members: Vec<&String> = self
                .tasks
                .iter()
                .filter(|t| trail.members.get(&t.name).copied().unwrap_or(0) < t.members)
                .map(|t| &t.name)
                .collect();
            members.sort();
            parts.extend(
                members.iter().map(|who| format!("a bind, a new task or group, or the end of task {who}")),
            );
        }
        if parts.is_empty() { "nothing more".to_string() } else { parts.join("; ") }
    }
}

/// How far the record is followed: of what is still there. A channel that nobody can reach any
/// more and a task that has gone follow no further entry, so their positions go with them, and
/// `behind` says whether one of them had entries left. So a cursor grows with the state of the
/// program and not with the record, and with the state it says all that decides which entries
/// can still be followed, and whether the record can be followed to its end.
#[derive(Clone, PartialEq, Eq, Hash, Default, Debug)]
struct Cursor {
    chans: BTreeMap<u32, usize>,
    tasks: BTreeMap<TaskId, At>,
    events: usize,
    /// How many entries of the record are not followed yet, and how many allocations.
    left: usize,
    allocs_left: usize,
    /// Something is left that nobody can follow any more: no path from here follows the record.
    behind: bool,
}

/// How far one task has followed the record.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Default, Debug)]
struct At {
    allocs: usize,
    members: usize,
    entries: usize,
}

/// What a step followed of the record.
#[derive(Clone, Copy, Default)]
struct Took {
    /// The rule of the step.
    rule: Option<Rule>,
    chan: Option<u32>,
    member: bool,
    event: bool,
    alloc: bool,
}

impl Took {
    fn any(self) -> bool {
        self.chan.is_some() || self.member || self.event || self.alloc
    }
}

/// All that a path has followed, gathered once more for the message of a refusal.
#[derive(Default)]
struct Trail {
    chans: HashMap<u32, usize>,
    members: HashMap<String, usize>,
    events: usize,
}

impl Trail {
    fn add(&mut self, id: &TaskId, took: Took) {
        if let Some(c) = took.chan {
            *self.chans.entry(c).or_default() += 1;
        }
        if took.member {
            *self.members.entry(id.to_string()).or_default() += 1;
        }
        self.events += usize::from(took.event);
    }
}

/// A state of the search, with what it has followed of the record.
#[derive(Clone)]
struct Node {
    s: State,
    cur: Cursor,
    /// The reference machine's names of the channels, paired with the runtime's numbers.
    numbers: BTreeMap<Name, u32>,
    /// How many `drop` entries of the books log the path has passed (a hint only).
    hints: usize,
    /// The task after which the next free step is looked for, so that every task gets its turn.
    turn: usize,
    /// How many steps the path has taken since it last followed an entry of the record.
    idle: usize,
    /// The size of the store at which it is collected again ([`crate::collect`]).
    room: usize,
}

/// Steps of a member of a group that have an effect outside the task, or end it, and that no
/// other entry of the record shows. After a failure in the group its members take none, so the
/// record counts them (`member <task> <k>`).
fn cut_by_a_failure(rule: Rule) -> bool {
    matches!(rule, Rule::Bind | Rule::Spawn | Rule::Group | Rule::Par | Rule::End)
}

/// A step the record allows from a node: the node it leads to, and whether it drops a name
/// for good (`held_names` shrinks) or marks a group, after which its members can do no more, or
/// a channel, whose mark is that of the first holder to fail or to be removed.
struct Move {
    next: Node,
    took: Took,
    /// `held_names` of the next state.
    held: BTreeSet<Occurrence>,
    drops: bool,
    marks: bool,
}

/// One way on from the end of a stretch.
enum Choice {
    /// The `nth` step the record allows the task there, after which the path has passed `hints`
    /// entries of the books log.
    Step { id: TaskId, nth: usize, hints: usize },
    /// None of the dropping steps yet.
    GoOn,
}

/// How a stretch ends: the steps that leave no choice, from one choice to the next.
enum End {
    /// The record of a run that was cut off is followed to its end.
    Cut,
    Halt(Outcome),
    /// No step that the record allows, and not every task is suspended.
    Stuck,
    Branch(Vec<Choice>),
}

/// The reference machine held to a record.
struct Rules<'a> {
    machine: Machine<'a>,
    logs: Logs,
    input: &'a dyn Fn(&str) -> Result<Term, String>,
}

/// What is told of every step of a stretch: the node it led to, its task, what it followed.
type OnStep<'f> = dyn FnMut(&Node, &TaskId, Took) -> Result<(), String> + 'f;

impl Rules<'_> {
    fn start(&self) -> Node {
        let cur = Cursor { left: self.logs.entries, allocs_left: self.logs.allocs, ..Cursor::default() };
        let s = self.machine.initial();
        Node { s, cur, numbers: BTreeMap::new(), hints: 0, turn: 0, idle: 0, room: 0 }
    }

    /// Collects the state ([`crate::collect`]), and with its channels what the node knows of
    /// them. The next time is when the store has doubled, so the work is in proportion to the
    /// steps. A node depends on nothing but the path to it, this included: that is what lets
    /// a path be walked again.
    fn collect(&self, n: &mut Node) {
        for c in collect(&mut n.s) {
            let Some(number) = n.numbers.remove(&c) else { continue };
            if self.logs.shared.contains(&number) {
                continue;
            }
            let followed = n.cur.chans.remove(&number).unwrap_or(0);
            n.cur.behind |= followed < self.logs.chans.get(&number).map_or(0, Vec::len);
        }
        n.room = 2 * store_size(&n.s) + 64;
    }

    /// The steps the record allows the task `id`, which can do `e`: every program transition
    /// (both of a send that may go through or fail, v0.13.2) whose channel operation is the next
    /// on its channel, whose visible label is the next event, and whose allocation of a channel
    /// is the task's next one. A member of a group takes no more of the steps that a failure
    /// cuts off than it took in the run, and a member fails only when those its failure dooms
    /// have done all that the record shows of them. The other steps of a task are its own.
    /// `before` is `held_names` of the node's state.
    fn moves(
        &self,
        n: &Node,
        id: &TaskId,
        e: &Enabled,
        before: &BTreeSet<Occurrence>,
    ) -> Result<Vec<Move>, String> {
        let task = self.logs.task(id);
        let is_next =
            |event: Option<&(u32, String)>| event.is_some_and(|(w, _)| task.is_some_and(|(k, _)| k == *w));
        let options: Vec<(Option<Rule>, Option<Term>)> = match e {
            Enabled::Step(_) => {
                self.machine.alternatives(&n.s, id).into_iter().map(|r| (Some(r), None)).collect()
            }
            Enabled::Input(c) => match self.logs.events.get(n.cur.events) {
                next @ Some((_, label)) if is_next(next) => match label.strip_prefix(&format!("{c}?")) {
                    Some(v) => {
                        let v =
                            (self.input)(v).map_err(|d| format!("the input `{label}` of the record: {d}"))?;
                        vec![(None, Some(v))]
                    }
                    None => vec![],
                },
                _ => vec![],
            },
            _ => vec![],
        };
        let mut out = Vec::with_capacity(options.len());
        for (rule, value) in options {
            let mut at = n.cur.tasks.get(id).copied().unwrap_or_default();
            let mut took = Took::default();
            if let Some(r @ (Rule::Send | Rule::Recv | Rule::OnRecv)) = rule {
                let Some(number) = channel_of(&n.s, id).and_then(|c| n.numbers.get(&c).copied()) else {
                    continue;
                };
                let k = n.cur.chans.get(&number).copied().unwrap_or(0);
                match self.logs.chans.get(&number).and_then(|q| q.get(k)) {
                    Some((w, send)) if task.is_some_and(|(k, _)| k == *w) && *send == (r == Rule::Send) => {
                        took.chan = Some(number);
                    }
                    _ => continue,
                }
            }
            if rule.is_some_and(cut_by_a_failure) && n.s.tasks[id].group.is_some() {
                if at.members >= task.map_or(0, |(_, t)| t.members) {
                    continue;
                }
                took.member = true;
            }
            let mut s = n.s.clone();
            let fired = match (rule, value.as_ref()) {
                (Some(r), None) => self.machine.step_with(&mut s, id, r)?,
                (None, Some(v)) => self.machine.step(&mut s, id, Some(v))?,
                _ => continue,
            };
            if fired.label.is_visible() {
                match self.logs.events.get(n.cur.events) {
                    next @ Some((_, l)) if is_next(next) && *l == fired.label.to_string() => {
                        took.event = true
                    }
                    _ => continue,
                }
            }
            took.rule = Some(fired.rule);
            let mut numbers = n.numbers.clone();
            if fired.rule == Rule::NewC {
                let Some(number) = task.and_then(|(_, t)| t.allocs.get(at.allocs)) else { continue };
                took.alloc = true;
                numbers.extend(
                    s.mailboxes
                        .keys()
                        .filter(|c| !n.s.mailboxes.contains_key(*c))
                        .cloned()
                        .map(|c| (c, *number)),
                );
            }
            let mut cur = n.cur.clone();
            if took.any() {
                if let Some(c) = took.chan {
                    *cur.chans.entry(c).or_default() += 1;
                }
                let entries =
                    usize::from(took.chan.is_some()) + usize::from(took.member) + usize::from(took.event);
                cur.events += usize::from(took.event);
                cur.left -= entries;
                cur.allocs_left -= usize::from(took.alloc);
                at.members += usize::from(took.member);
                at.allocs += usize::from(took.alloc);
                at.entries += entries;
                cur.tasks.insert(id.clone(), at);
            }
            if !s.tasks.contains_key(id) {
                cur.tasks.remove(id);
                cur.behind |= task.is_some_and(|(_, t)| at.entries < t.entries);
            }
            let caught = matches!(fired.label, Label::Caught(_));
            if caught && s.tasks.iter().any(|(t, task)| doomed(&s, task) && !self.logs.done(t, &cur)) {
                continue;
            }
            let marks = caught
                || s.mailboxes.iter().any(|(c, m)| {
                    m.mark.is_some() && n.s.mailboxes.get(c).is_some_and(|was| was.mark.is_none())
                });
            let held = held_names(&s);
            let drops = marks || !before.is_subset(&held);
            let next = Node { s, cur, numbers, idle: 0, ..*n };
            out.push(Move { next, took, held, drops, marks });
        }
        Ok(out)
    }

    /// Walks from `n` to the next choice: as long as some step drops no name and gives no mark,
    /// the first such step is taken, the task after the last one's first. `n` becomes the node
    /// where the stretch ends, and `on_step` is told of every step.
    fn stretch(&self, n: &mut Node, on_step: &mut OnStep) -> Result<End, String> {
        let mut held = held_names(&n.s);
        loop {
            if self.logs.cut && n.cur.left == 0 && n.cur.allocs_left == 0 {
                return Ok(End::Cut);
            }
            let ids: Vec<TaskId> = n.s.tasks.keys().cloned().collect();
            let patient = n.idle < PATIENCE;
            let (mut suspended, mut free, mut all) = (true, None, Vec::new());
            'tasks: for k in 0..ids.len() {
                let i = (n.turn.min(ids.len()) + k) % ids.len();
                let e = self.machine.enabled(&n.s, &ids[i]);
                suspended &= matches!(e, Enabled::Suspended);
                for (nth, m) in self.moves(n, &ids[i], &e, &held)?.into_iter().enumerate() {
                    if patient && !m.drops {
                        free = Some((i, m));
                        break 'tasks;
                    }
                    all.push((i, nth, m));
                }
            }
            if free.is_none() {
                if suspended {
                    let completed = ids.is_empty();
                    return Ok(End::Halt(if completed { Outcome::Completed } else { Outcome::Deadlocked }));
                }
                if all.is_empty() {
                    return Ok(End::Stuck);
                }
                let impatient = !patient && all.iter().any(|(.., m)| m.drops && (self.logs.cut || m.marks));
                if let Some(k) = all.iter().position(|(.., m)| !m.drops).filter(|_| !impatient) {
                    let (i, _, m) = all.swap_remove(k);
                    free = Some((i, m));
                }
            }
            let Some((i, m)) = free else {
                // Only dropping steps, or no patience left for the others: each is a way on, those
                // of the books log's next `drop` first, and going on without one last.
                let go_on = all.iter().any(|(.., m)| !m.drops);
                all.retain(|(.., m)| m.drops);
                all.sort_by_key(|(i, nth, _)| {
                    (self.logs.hint(&ids[*i], n.hints).unwrap_or(usize::MAX), *i, *nth)
                });
                let step = |(i, nth, _): (usize, usize, Move)| {
                    let id = ids[i].clone();
                    let hints = self.logs.hint(&id, n.hints).map_or(n.hints, |k| n.hints + k + 1);
                    Choice::Step { id, nth, hints }
                };
                let ways = all.into_iter().map(step).chain(go_on.then_some(Choice::GoOn)).collect();
                return Ok(End::Branch(ways));
            };
            let idle = if m.took.any() { 0 } else { n.idle + 1 };
            *n = Node { turn: i + 1, idle, ..m.next };
            held = m.held;
            if store_size(&n.s) >= n.room {
                self.collect(n);
                held = held_names(&n.s);
            }
            on_step(n, &ids[i], m.took)?;
        }
    }

    /// The node to which a choice leads from `n`, where a stretch ended, collected.
    fn take(&self, n: &Node, choice: &Choice, on_step: &mut OnStep) -> Result<Node, String> {
        let Choice::Step { id, nth, hints } = choice else { return Ok(Node { idle: 0, ..n.clone() }) };
        let e = self.machine.enabled(&n.s, id);
        let m = self.moves(n, id, &e, &held_names(&n.s))?.swap_remove(*nth);
        let mut next = Node { hints: *hints, ..m.next };
        self.collect(&mut next);
        on_step(&next, id, m.took)?;
        Ok(next)
    }
}

/// No visit: the parent of the first one, and the end of a list of visits.
const NONE: u32 = u32::MAX;

/// A state the search has come to by a choice, remembered by the way to it: the choice
/// `choice` where the stretch after the visit `parent` ended.
struct Visit {
    parent: u32,
    choice: u32,
    /// How many choices lead to it.
    depth: u32,
    /// An earlier visit whose state has the same hash.
    same: u32,
}

/// A visit whose states are held in full.
struct Kept {
    start: Node,
    /// Where its stretch ended, with the ways on from there, once a visit after it was wanted.
    end: Option<(Node, Vec<Choice>)>,
    /// When it was last used, on the clock of the search.
    used: u64,
}

/// What a replay by search did and held, for its tests: they count states and measure no time.
#[derive(Clone, Copy, PartialEq, Eq, Default, Debug)]
pub struct Effort {
    /// The steps of the search, those of the paths that led nowhere included.
    pub steps: usize,
    /// How often only dropping steps were left, or the patience had ended.
    pub choices: usize,
    /// The states the search came to by a choice, each remembered in a few words.
    pub visits: usize,
    /// The largest number of visits whose states were held in full at one time.
    pub kept: usize,
    /// The largest store of a state ([`store_size`]).
    pub store: usize,
    /// The steps walked again to have a state back.
    pub again: usize,
}

/// The replay of a program with v0.13 features (C39, `plans/0.4-w4-tools.md`): whether a
/// channel is closed or abandoned depends on when tasks drop names, which the runtime's
/// order of operations does not fix. So the replay searches: a step that drops no name is
/// taken at once, as in the replay of other programs; a step that drops one is deferred
/// until nothing else can move, so that every decision sees the names held as long as
/// possible (the runtime's books are never early); then each such step is tried in turn,
/// the books log's order first, depth first, no state twice. The run is an execution of the
/// reference machine if some path follows the whole record.
///
/// A step that marks a group is deferred in the same way: it dooms the other members, so they
/// must first have done what they did in the run. So is one that gives a channel its mark: of a
/// member removed and a task that fails, the record does not say which came first, and the
/// reader at the end of the stream sees the first. A task that computes for ever would keep
/// such a step waiting, so there too the patience of the next paragraph ends.
///
/// In a run that was cut off, a task may go on for ever without a step of the record, so
/// that the moment when nothing else can move never comes. There, after [`PATIENCE`] steps
/// that brought the record no further, the dropping steps are tried as well, and going on
/// without one stays open.
///
/// **What is held** (C46). A long record has many choices, nearly all of them right at the first
/// try, and every one leaves other ways open and a state to be known again. Neither is held as
/// a state. A [`Visit`] is the way to a state: between two choices the walk is determined
/// ([`Rules::stretch`]), so the numbers of the choices from the start lead to it again. A state
/// is held in full for the visits used last and, of those on the path the search is on, for ever
/// fewer the further back they lie ([`Search::forget`]): at most [`Memory::window`] for each
/// doubling of its length. The first is always among them. Another is walked again from the nearest one
/// kept before it, so going back costs in proportion to how far the search goes back.
///
/// **No state is taken for another.** A state is looked up by its hash, and a state found so is
/// compared in full, walked again if it is not kept. So a collision costs time and prunes
/// nothing, and the search goes the same way as one that holds every state would.
struct Search<'a> {
    rules: Rules<'a>,
    visits: Vec<Visit>,
    /// The last visit with a hash; [`Visit::same`] leads to the others.
    index: HashMap<u64, u32>,
    kept: BTreeMap<u32, Kept>,
    /// The visits on the path the search is on, by depth.
    path: Vec<u32>,
    clock: u64,
    memory: Memory,
    /// How many visits may be kept before [`Search::forget`] looks through them again.
    room: usize,
    effort: Effort,
    /// The visit from which the record was followed to its end.
    found: u32,
}

impl Search<'_> {
    /// Holds the states of a visit, and lets go of others when they have become many.
    fn keep(&mut self, v: u32, start: Node) {
        self.clock += 1;
        self.kept.insert(v, Kept { start, end: None, used: self.clock });
        self.effort.kept = self.effort.kept.max(self.kept.len());
        if self.kept.len() >= self.room {
            self.forget();
        }
    }

    /// Lets go of states: those used last stay, and of the visits on the path `a` choices back
    /// one in `a / window` (in the next power of two, so that what stays now has stayed before).
    fn forget(&mut self) {
        let (visits, path, clock, window) = (&self.visits, &self.path, self.clock, self.memory.window.max(2));
        self.kept.retain(|v, k| {
            let depth = visits[*v as usize].depth as usize;
            let spacing = (path.len().saturating_sub(depth) / window).next_power_of_two();
            clock - k.used < window as u64 || (path.get(depth) == Some(v) && depth % spacing == 0)
        });
        self.room = self.kept.len() + window;
    }

    /// Has the states of a visit in full, its end too if `with_end`: walks from the nearest
    /// visit kept on the path to it.
    fn restore(&mut self, v: u32, with_end: bool) -> Result<(), String> {
        let mut path = Vec::new();
        let mut at = v;
        while !self.kept.contains_key(&at) {
            path.push(at);
            at = self.visits[at as usize].parent;
        }
        let mut again = 0;
        let mut count = |_: &Node, _: &TaskId, _: Took| -> Result<(), String> {
            again += 1;
            Ok(())
        };
        loop {
            self.clock += 1;
            let kept = self.kept.get_mut(&at).expect("a visit that is kept");
            kept.used = self.clock;
            let next = path.pop();
            if kept.end.is_none() && (next.is_some() || with_end) {
                let mut n = kept.start.clone();
                let End::Branch(ways) = self.rules.stretch(&mut n, &mut count)? else {
                    return Err("the replay went another way when it walked a path again".to_string());
                };
                kept.end = Some((n, ways));
            }
            let Some(next) = next else { break };
            let (n, ways) = kept.end.as_ref().expect("walked above");
            let start = self.rules.take(n, &ways[self.visits[next as usize].choice as usize], &mut count)?;
            self.keep(next, start);
            at = next;
        }
        self.effort.again += again;
        Ok(())
    }

    /// Whether the search has been in the state of `n`, with as much of the record followed.
    fn known(&mut self, n: &Node, hash: u64) -> Result<bool, String> {
        let mut at = self.index.get(&hash).copied().unwrap_or(NONE);
        while at != NONE {
            self.restore(at, false)?;
            let was = &self.kept[&at].start;
            if was.cur == n.cur && was.s == n.s {
                return Ok(true);
            }
            at = self.visits[at as usize].same;
        }
        Ok(false)
    }

    fn run(&mut self, max_steps: usize, validating: bool) -> Result<String, String> {
        // The ways not tried yet, the next one last: a visit, and the choice after it.
        let mut open = vec![(NONE, 0)];
        // The visit after whose stretch the most of the record was followed.
        let mut best = (0, NONE);
        while let Some((parent, choice)) = open.pop() {
            let mut n = match parent {
                NONE => self.rules.start(),
                _ => {
                    self.path.truncate(self.visits[parent as usize].depth as usize + 1);
                    self.restore(parent, true)?;
                    let (end, ways) = self.kept[&parent].end.as_ref().expect("asked for");
                    self.rules.take(end, &ways[choice as usize], &mut |_, _, _| Ok(()))?
                }
            };
            let hash =
                self.index.hasher().hash_one((&n.s, &n.cur)) >> (64 - self.memory.hash_bits.clamp(1, 64));
            if self.known(&n, hash)? {
                continue;
            }
            let v = u32::try_from(self.visits.len()).ok().filter(|v| *v != NONE);
            let v = v.ok_or("the replay has tried more states than it can number")?;
            let same = self.index.insert(hash, v).unwrap_or(NONE);
            self.visits.push(Visit { parent, choice, depth: self.path.len() as u32, same });
            self.path.push(v);
            self.effort.visits += 1;
            self.keep(v, n.clone());
            let machine = &self.rules.machine;
            if validating {
                validate(machine, &n.s)
                    .map_err(|why| format!("configuration typing fails after a dropping step: {why}"))?;
            }
            let effort = &mut self.effort;
            effort.store = effort.store.max(store_size(&n.s));
            let count = |effort: &mut Effort| {
                effort.steps += 1;
                if effort.steps > max_steps {
                    return Err(format!("the replay took more than {max_steps} steps"));
                }
                Ok(())
            };
            let end = self.rules.stretch(&mut n, &mut |n, _, _| {
                count(effort)?;
                effort.store = effort.store.max(store_size(&n.s));
                if validating {
                    validate(machine, &n.s).map_err(|why| {
                        format!("configuration typing fails after step {}: {why}", effort.steps)
                    })?;
                }
                Ok(())
            })?;
            let logs = &self.rules.logs;
            let found = match end {
                End::Cut => Some(AS_FAR.to_string()),
                End::Halt(outcome) => {
                    let ok = match outcome {
                        Outcome::Completed => logs.status <= 1,
                        Outcome::Deadlocked => logs.status == 2 || logs.status == 3,
                    };
                    (ok && n.cur.left == 0).then(|| format!("outcome {}", Label::Halt(outcome)))
                }
                End::Stuck => {
                    (logs.status == 4 && n.cur.left == 0).then(|| "then waiting for input".to_string())
                }
                End::Branch(ways) => {
                    count(effort)?;
                    effort.choices += 1;
                    open.extend((0..ways.len() as u32).rev().map(|k| (v, k)));
                    let kept = self.kept.get_mut(&v).expect("kept above");
                    kept.end = Some((n, ways));
                    continue;
                }
            };
            if let Some(how) = found {
                self.found = v;
                let Effort { steps, choices, .. } = self.effort;
                return Ok(format!(
                    "the run is an execution of the reference machine: {steps} steps, {how} ({choices} choices of a dropping step)"
                ));
            }
            let followed = logs.entries - n.cur.left;
            if best.1 == NONE || followed >= best.0 {
                best = (followed, v);
            }
        }
        let why = match best {
            (_, NONE) => "no execution fits the record".to_string(),
            (_, v) => self.refusal(v)?,
        };
        Err(format!("no execution of the reference machine follows the record: {why}"))
    }

    /// Walks the path to the visit `v` and on from there, and tells `on_step` of every step: how
    /// it ends.
    fn walk(&self, v: u32, on_step: &mut OnStep) -> Result<End, String> {
        let mut path = Vec::new();
        let mut at = v;
        while self.visits[at as usize].parent != NONE {
            path.push(self.visits[at as usize].choice);
            at = self.visits[at as usize].parent;
        }
        let mut n = self.rules.start();
        loop {
            match (self.rules.stretch(&mut n, on_step)?, path.pop()) {
                (End::Branch(ways), Some(k)) => n = self.rules.take(&n, &ways[k as usize], on_step)?,
                (end, _) => return Ok(end),
            }
        }
    }

    /// Why the path to the visit `v` and on from there ends without having followed the
    /// record. What it has followed is gathered by walking it from the start.
    fn refusal(&self, v: u32) -> Result<String, String> {
        let mut trail = Trail::default();
        let end = self.walk(v, &mut |_, id, took| {
            trail.add(id, took);
            Ok(())
        })?;
        let logs = &self.rules.logs;
        let expected = logs.expected(&trail);
        Ok(match end {
            End::Halt(outcome) => format!(
                "the reference machine halts with {}; the record expects {expected} and status {}",
                Label::Halt(outcome),
                logs.status
            ),
            _ => format!(
                "the reference machine can take no step that the record allows; it expects {expected}"
            ),
        })
    }
}

/// A search that has not begun.
fn begin<'a>(
    prog: &'a Program,
    r: Record,
    input: &'a dyn Fn(&str) -> Result<Term, String>,
    memory: Memory,
) -> Result<Search<'a>, String> {
    Ok(Search {
        rules: Rules { machine: Machine::new(prog)?, logs: Logs::new(r), input },
        visits: Vec::new(),
        index: HashMap::new(),
        kept: BTreeMap::new(),
        path: Vec::new(),
        clock: 0,
        memory,
        room: 0,
        effort: Effort::default(),
        found: NONE,
    })
}

/// The replay by [`Search`], with what it took.
fn search(
    prog: &Program,
    r: Record,
    max_steps: usize,
    validating: bool,
    input: &dyn Fn(&str) -> Result<Term, String>,
    memory: Memory,
) -> (Result<String, String>, Effort) {
    match begin(prog, r, input, memory) {
        Ok(mut search) => (search.run(max_steps, validating), search.effort),
        Err(why) => (Err(why), Effort::default()),
    }
}

/// A step of an execution: its task, its rule, and the value of an input.
pub type Step = (TaskId, Rule, Option<Term>);

/// The steps of the reference machine that follow the record of a run to its end, from the
/// initial state; or why there are none, as [`replay`] says it. Whoever doubts them can take
/// them one after the other ([`Machine::step_with`], [`Machine::step`]), or compute them anew:
/// `proofs/Run/Traces.lean` does so with functions that are proven.
pub fn steps(
    prog: &Program,
    text: &str,
    max_steps: usize,
    input: &dyn Fn(&str) -> Result<Term, String>,
) -> Result<Vec<Step>, String> {
    let mut search = begin(prog, read(text)?, input, Memory::default())?;
    search.run(max_steps, false)?;
    let mut steps = Vec::new();
    search.walk(search.found, &mut |n, id, took| {
        let rule = took.rule.expect("every step has a rule");
        let value = match rule {
            Rule::In | Rule::OnIn => {
                let (_, label) = &search.rules.logs.events[n.cur.events - 1];
                Some(input(label.split_once('?').map_or("", |(_, v)| v))?)
            }
            _ => None,
        };
        steps.push((id.clone(), rule, value));
        Ok(())
    })?;
    Ok(steps)
}

/// As [`replay`], for a program with v0.13 features, holding as much as `memory` says, with
/// what the search did and held. For tests.
pub fn replay_counted(
    prog: &Program,
    text: &str,
    max_steps: usize,
    validating: bool,
    input: &dyn Fn(&str) -> Result<Term, String>,
    memory: Memory,
) -> (Result<String, String>, Effort) {
    match read(text) {
        Ok(r) => search(prog, r, max_steps, validating, input, memory),
        Err(why) => (Err(why), Effort::default()),
    }
}
