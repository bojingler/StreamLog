//! Record and replay (W4; `docs/syntax.md`, *Record and replay*): `streamlog run --record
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

use crate::machine::{Enabled, Machine, Rule, State, doomed, held_names};
use crate::validate;
use std::collections::{BTreeMap, BTreeSet, HashSet, VecDeque};
use streamlog_core::{Action, Label, Name, Proc, Program, TaskId, Term};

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
/// bring the record no further before the replay also tries the steps it defers ([`search`]).
const PATIENCE: usize = 256;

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
        return search(prog, r, max_steps, validating, input);
    }
    let machine = Machine::new(prog)?;
    let mut s = machine.initial();
    // The reference machine's names of the channels, paired with the runtime's numbers.
    let mut numbers: BTreeMap<Name, u32> = BTreeMap::new();
    let mut known: BTreeSet<Name> = s.mailboxes.keys().cloned().collect();
    let (mut steps, mut turn) = (0usize, 0usize);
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
        if validating {
            validate(&machine, &s)
                .map_err(|why| format!("configuration typing fails after step {steps}: {why}"))?;
        }
    }
}

/// How far the replay of a program with v0.13 features has followed each log of the record.
#[derive(Clone, PartialEq, Eq, Hash, Default, Debug)]
struct Cursor {
    allocs: BTreeMap<String, usize>,
    chans: BTreeMap<u32, usize>,
    members: BTreeMap<String, usize>,
    events: usize,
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
}

/// The logs of a record, by position.
struct Logs {
    allocs: BTreeMap<String, Vec<u32>>,
    chans: BTreeMap<u32, Vec<(String, bool)>>,
    members: BTreeMap<String, usize>,
    events: Vec<(String, String)>,
    drops: Vec<String>,
    status: u8,
    cut: bool,
}

impl Logs {
    fn followed(&self, cur: &Cursor) -> bool {
        cur.events == self.events.len()
            && self.members.iter().all(|(t, k)| cur.members.get(t).copied().unwrap_or(0) == *k)
            && self.chans.iter().all(|(c, q)| cur.chans.get(c).copied().unwrap_or(0) == q.len())
    }

    /// Whether the record of a run that was cut off is followed to its end, the allocations
    /// of its tasks included.
    fn cut_off(&self, cur: &Cursor) -> bool {
        self.cut
            && self.followed(cur)
            && self.allocs.iter().all(|(t, q)| cur.allocs.get(t).copied().unwrap_or(0) == q.len())
    }

    fn progress(&self, cur: &Cursor) -> usize {
        cur.events + cur.chans.values().sum::<usize>() + cur.members.values().sum::<usize>()
    }

    /// Whether the task has nothing left to do that the record shows: no step on a channel, no
    /// visible label, no channel to allocate, and no step that a failure in its group cuts off.
    fn done(&self, who: &str, cur: &Cursor) -> bool {
        cur.members.get(who).copied().unwrap_or(0) == self.members.get(who).copied().unwrap_or(0)
            && cur.allocs.get(who).copied().unwrap_or(0) == self.allocs.get(who).map_or(0, Vec::len)
            && self.events[cur.events..].iter().all(|(w, _)| w != who)
            && self
                .chans
                .iter()
                .all(|(c, q)| q[cur.chans.get(c).copied().unwrap_or(0)..].iter().all(|(w, _)| w != who))
    }

    fn expected(&self, cur: &Cursor) -> String {
        let mut parts = Vec::new();
        if let Some((who, label)) = self.events.get(cur.events) {
            parts.push(format!("the event {label} of task {who}"));
        }
        for (id, q) in &self.chans {
            if let Some((who, send)) = q.get(cur.chans.get(id).copied().unwrap_or(0)) {
                parts.push(format!(
                    "a {} on channel {id} by task {who}",
                    if *send { "send" } else { "receive" }
                ));
            }
        }
        if parts.is_empty() {
            for (who, k) in &self.members {
                if cur.members.get(who).copied().unwrap_or(0) < *k {
                    parts.push(format!("a bind, a new task or group, or the end of task {who}"));
                }
            }
        }
        if parts.is_empty() { "nothing more".to_string() } else { parts.join("; ") }
    }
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
    who: String,
    next: Node,
    drops: bool,
    marks: bool,
}

/// The steps the record allows from `n`: every program transition of every task (both of a
/// send that may go through or fail, v0.13.2) whose channel operation is the next on its
/// channel, whose visible label is the next event, and whose allocation of a channel is the
/// task's next one. A member of a group takes no more of the steps that a failure cuts off
/// than it took in the run, and a member fails only when those its failure dooms have done
/// all that the record shows of them. The other steps of a task are its own.
fn moves(
    machine: &Machine<'_>,
    logs: &Logs,
    n: &Node,
    input: &dyn Fn(&str) -> Result<Term, String>,
) -> Result<Vec<Move>, String> {
    let before = held_names(&n.s);
    let mut out = Vec::new();
    for (id, e) in machine.enabled_all(&n.s) {
        let who = id.to_string();
        let options: Vec<(Option<Rule>, Option<Term>)> = match &e {
            Enabled::Step(_) => {
                machine.alternatives(&n.s, &id).into_iter().map(|r| (Some(r), None)).collect()
            }
            Enabled::Input(c) => match logs.events.get(n.cur.events) {
                Some((w, label)) if *w == who => match label.strip_prefix(&format!("{c}?")) {
                    Some(v) => vec![(
                        None,
                        Some(input(v).map_err(|d| format!("the input `{label}` of the record: {d}"))?),
                    )],
                    None => vec![],
                },
                _ => vec![],
            },
            _ => vec![],
        };
        for (rule, value) in options {
            let mut cur = n.cur.clone();
            if let Some(r @ (Rule::Send | Rule::Recv | Rule::OnRecv)) = rule {
                let Some(number) = channel_of(&n.s, &id).and_then(|c| n.numbers.get(&c).copied()) else {
                    continue;
                };
                let k = cur.chans.get(&number).copied().unwrap_or(0);
                match logs.chans.get(&number).and_then(|q| q.get(k)) {
                    Some((w, send)) if *w == who && *send == (r == Rule::Send) => {
                        cur.chans.insert(number, k + 1);
                    }
                    _ => continue,
                }
            }
            if rule.is_some_and(cut_by_a_failure) && n.s.tasks[&id].group.is_some() {
                let k = cur.members.entry(who.clone()).or_default();
                *k += 1;
                if *k > logs.members.get(&who).copied().unwrap_or(0) {
                    continue;
                }
            }
            let mut s = n.s.clone();
            let fired = match (rule, value.as_ref()) {
                (Some(r), None) => machine.step_with(&mut s, &id, r)?,
                (None, Some(v)) => machine.step(&mut s, &id, Some(v))?,
                _ => continue,
            };
            if fired.label.is_visible() {
                match logs.events.get(cur.events) {
                    Some((w, l)) if *w == who && *l == fired.label.to_string() => cur.events += 1,
                    _ => continue,
                }
            }
            let caught = matches!(fired.label, Label::Caught(_));
            if caught && s.tasks.iter().any(|(t, task)| doomed(&s, task) && !logs.done(&t.to_string(), &cur))
            {
                continue;
            }
            let mut numbers = n.numbers.clone();
            if fired.rule == Rule::NewC {
                let fresh: Vec<Name> =
                    s.mailboxes.keys().filter(|c| !n.s.mailboxes.contains_key(*c)).cloned().collect();
                let mut allowed = true;
                for c in fresh {
                    let k = cur.allocs.get(&who).copied().unwrap_or(0);
                    match logs.allocs.get(&who).and_then(|q| q.get(k)) {
                        Some(number) => {
                            cur.allocs.insert(who.clone(), k + 1);
                            numbers.insert(c, *number);
                        }
                        None => allowed = false,
                    }
                }
                if !allowed {
                    continue;
                }
            }
            let marks = caught
                || s.mailboxes.iter().any(|(c, m)| {
                    m.mark.is_some() && n.s.mailboxes.get(c).is_some_and(|was| was.mark.is_none())
                });
            let drops = !before.is_subset(&held_names(&s));
            out.push(Move {
                who: who.clone(),
                next: Node { s, cur, numbers, hints: n.hints, turn: n.turn, idle: 0 },
                drops: drops || marks,
                marks,
            });
        }
    }
    Ok(out)
}

/// The replay of a program with v0.13 features (C39, `plans/0.4-w4-tools.md`): whether a
/// channel is closed or abandoned depends on when tasks drop names, which the runtime's
/// order of operations does not fix. So the replay searches: a step that drops no name is
/// taken at once, as in the replay of other programs; a step that drops one is deferred
/// until nothing else can move, so that every decision sees the names held as long as
/// possible (the runtime's books are never early); then each such step is tried in turn,
/// the books log's order first, depth first, every visited state remembered. The run is an
/// execution of the reference machine if some path follows the whole record.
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
fn search(
    prog: &Program,
    r: Record,
    max_steps: usize,
    validating: bool,
    input: &dyn Fn(&str) -> Result<Term, String>,
) -> Result<String, String> {
    let logs = Logs {
        allocs: r.allocs.into_iter().map(|(k, v)| (k, v.into_iter().collect())).collect(),
        chans: r.chans.into_iter().map(|(k, v)| (k, v.into_iter().collect())).collect(),
        members: r.members,
        events: r.events.into_iter().collect(),
        drops: r.drops,
        status: r.status,
        cut: r.cut,
    };
    let machine = Machine::new(prog)?;
    let start = Node {
        s: machine.initial(),
        cur: Cursor::default(),
        numbers: BTreeMap::new(),
        hints: 0,
        turn: 0,
        idle: 0,
    };
    let mut stack = vec![start];
    let mut seen: HashSet<(State, Cursor)> = HashSet::new();
    let (mut steps, mut branchings) = (0usize, 0usize);
    let mut best: Option<(usize, String)> = None;
    let mut fail = |n: &Node, why: String| {
        let p = logs.progress(&n.cur);
        if best.as_ref().is_none_or(|(q, _)| p >= *q) {
            best = Some((p, why));
        }
    };
    while let Some(mut n) = stack.pop() {
        if !seen.insert((n.s.clone(), n.cur.clone())) {
            continue;
        }
        if validating {
            validate(&machine, &n.s)
                .map_err(|why| format!("configuration typing fails after a dropping step: {why}"))?;
        }
        loop {
            if logs.cut_off(&n.cur) {
                return Ok(format!(
                    "the run is an execution of the reference machine: {steps} steps, {AS_FAR} ({branchings} choices of a dropping step)"
                ));
            }
            if let Some(outcome) = machine.halt(&n.s) {
                let shown = Label::Halt(outcome).to_string();
                let ok = match outcome {
                    streamlog_core::Outcome::Completed => logs.status <= 1,
                    streamlog_core::Outcome::Deadlocked => logs.status == 2 || logs.status == 3,
                };
                if ok && logs.followed(&n.cur) {
                    return Ok(format!(
                        "the run is an execution of the reference machine: {steps} steps, outcome {shown} ({branchings} choices of a dropping step)"
                    ));
                }
                fail(
                    &n,
                    format!(
                        "the reference machine halts with {shown}; the record expects {} and status {}",
                        logs.expected(&n.cur),
                        logs.status
                    ),
                );
                break;
            }
            let mut ms = moves(&machine, &logs, &n, input)?;
            if ms.is_empty() {
                if logs.status == 4 && logs.followed(&n.cur) {
                    return Ok(format!(
                        "the run is an execution of the reference machine: {steps} steps, then waiting for input ({branchings} choices of a dropping step)"
                    ));
                }
                fail(
                    &n,
                    format!(
                        "the reference machine can take no step that the record allows; it expects {}",
                        logs.expected(&n.cur)
                    ),
                );
                break;
            }
            steps += 1;
            if steps > max_steps {
                return Err(format!("the replay took more than {max_steps} steps"));
            }
            // A step that drops nothing, the next task in turn first.
            let tasks: Vec<String> = n.s.tasks.keys().map(TaskId::to_string).collect();
            let rank = |who: &str| {
                let i = tasks.iter().position(|t| t == who).unwrap_or(0);
                (i + tasks.len() - n.turn.min(tasks.len())) % tasks.len().max(1)
            };
            let free = (0..ms.len()).filter(|&i| !ms[i].drops).min_by_key(|&i| rank(&ms[i].who));
            let impatient = n.idle >= PATIENCE && ms.iter().any(|m| m.drops && (logs.cut || m.marks));
            if let Some(i) = free.filter(|_| !impatient) {
                let m = ms.swap_remove(i);
                let at = tasks.iter().position(|t| *t == m.who).unwrap_or(0);
                let idle = if m.next.cur == n.cur { n.idle + 1 } else { 0 };
                n = Node { turn: at + 1, idle, ..m.next };
                if validating {
                    validate(&machine, &n.s)
                        .map_err(|why| format!("configuration typing fails after step {steps}: {why}"))?;
                }
                continue;
            }
            // Only dropping steps, or no patience left for the others: try each, those of the
            // books log's next `drop` first, and going on without one last.
            branchings += 1;
            if free.is_some() {
                stack.push(Node { idle: 0, ..n.clone() });
                ms.retain(|m| m.drops);
            }
            let hint = |who: &str| logs.drops[n.hints.min(logs.drops.len())..].iter().position(|w| w == who);
            ms.sort_by_key(|m| hint(&m.who).unwrap_or(usize::MAX));
            for m in ms.into_iter().rev() {
                let hints = hint(&m.who).map_or(n.hints, |k| n.hints + k + 1);
                stack.push(Node { hints, ..m.next });
            }
            break;
        }
    }
    let why = best.map_or("no execution fits the record".to_string(), |(_, w)| w);
    Err(format!("no execution of the reference machine follows the record: {why}"))
}
