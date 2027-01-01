//! The replay of programs with v0.13's features (`streamlog_psi::replay`) searches. What it
//! holds while it does (C46): the number of states held in full and the size of a state must
//! not grow with the length of the record, and the verdict must not depend on what is held.
//! The tests count states; they measure neither time nor bytes.
//!
//! That every record of a generated run replays is held by `differential.rs`.

use std::collections::BTreeSet;
use std::sync::Arc;
use std::time::Duration;
use streamlog_check::elaborate;
use streamlog_core::{Label, Outcome, Program, Term};
use streamlog_gen::{Rng, concurrent_v013};
use streamlog_pim::code::Code;
use streamlog_pim::{Config, Event, Machine as Pim};
use streamlog_psi::Machine;
use streamlog_psi::replay::{Effort, HEADER, Memory, replay_counted};

fn runs() -> u64 {
    std::env::var("STREAMLOG_PROPERTY_RUNS").ok().and_then(|s| s.parse().ok()).unwrap_or(150)
}

fn first() -> u64 {
    std::env::var("STREAMLOG_PROPERTY_FIRST").ok().and_then(|s| s.parse().ok()).unwrap_or(0)
}

/// The generated program of a seed.
fn generated(seed: u64) -> (Program, Arc<Code>) {
    let src = concurrent_v013(&mut Rng::new(seed), 4 + (seed % 14) as usize);
    let mut prog = streamlog_syntax::load_formal(&src).unwrap_or_else(|d| panic!("{d:?}\n{src}"));
    elaborate(&mut prog).unwrap_or_else(|e| panic!("{e:?}\n{src}"));
    let code = streamlog_pim::load(&prog).unwrap();
    (prog, code)
}

/// One recorded run whose environment answers the quiescent states with `inputs`, in turn,
/// then stays silent: the record as `streamlog run --record` writes it.
fn record(code: &Arc<Code>, config: Config, inputs: &[i64]) -> String {
    let machine = Pim::start(code.clone(), Config { recording: true, ..config });
    let mut inputs = inputs.iter();
    let status = loop {
        match machine.next_event(Duration::from_secs(60)) {
            Some(Event::Label(_)) => {}
            Some(Event::Halt(outcome)) => {
                let errors = u8::from(machine.trace().iter().any(|l| matches!(l, Label::Err(_))));
                break if outcome == Outcome::Completed { errors } else { 2 + errors };
            }
            Some(Event::Quiescent) => match inputs.next() {
                Some(v) => {
                    let c = machine.receiving()[0].clone();
                    machine.offer(&c, &Term::int(*v)).unwrap();
                }
                None => break 4,
            },
            other => panic!("unexpected {other:?}; {:?}", machine.census()),
        }
    };
    format!("{HEADER}\n{}status {status}\n", machine.record())
}

fn replay(prog: &Program, record: &str, limit: usize, memory: Memory) -> (Result<String, String>, Effort) {
    let input = |v: &str| v.parse::<i64>().map(Term::int).map_err(|e| e.to_string());
    replay_counted(prog, record, limit, false, &input, memory)
}

/// The numbers of the lines that begin with one of `words`.
fn lines_of(lines: &[String], words: &[&str]) -> Vec<usize> {
    (0..lines.len()).filter(|i| words.iter().any(|w| lines[*i].split(' ').next() == Some(*w))).collect()
}

fn text(lines: &[String]) -> String {
    lines.join("\n") + "\n"
}

/// `examples/soak.kl1`: every round makes tasks, channels and futures, closes streams, abandons a
/// channel and catches a failure, and nothing of it is left when it ends.
fn soak() -> Program {
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples/soak.kl1");
    let (mut prog, _) = streamlog_syntax::load_file(&path).unwrap_or_else(|d| panic!("{d:?}"));
    elaborate(&mut prog).unwrap_or_else(|e| panic!("{e:?}"));
    prog
}

/// A server on one channel for the whole run, whose requests carry the promise of their
/// answer. A member of a group of its own works on each; every third fails, which poisons the
/// promise and fails the asker's group too.
fn service() -> Program {
    let src = "Ext: jobs : ch(int), total : ch(int)
proc serve : +rcv(int ; prom(int))
serve(i) :- on i(n ; p) then (νw:std::outcome) group w! work(n, p) . wait w(o) . serve(i) . 0 else 0
proc work : +int × prom(int)
work(n, p) :- (∃m:int) once int::mod(n, 3, m) . once ord::lt(0, m) . p := n . 0
proc ask : +int × +snd(int ; prom(int)) × prom(int)
ask(n, o, g) :- (νf:int) o⟨n ; f!⟩ . wait f(x) . g := x . 0
proc client : +int × +int × +int × +snd(int ; prom(int))
client(i, r, a, o) :- if ord::lt(i, r)
  then (νw:std::outcome) (νg:int) group w! ask(i, o, g!) . wait w(e) . next(e, g, i, r, a, o) . 0
  else total⟨a⟩ . 0
pred good : +std::outcome
good(e) :- (e = std::done) . 0
proc next : +std::outcome × +fut(int) × +int × +int × +int × +snd(int ; prom(int))
next(e, g, i, r, a, o) :- (∃j:int) once int::add(i, 1, j) . if good(e)
  then wait g(x) . (∃b:int) once int::add(a, x, b) . client(j, r, b, o) . 0
  else client(j, r, a, o) . 0
P₀ = jobs(r) . (νc:int ; prom(int), 4) spawn serve(c⁻) . client(0, r, 0, c⁺) . 0
";
    let mut prog = streamlog_syntax::load_formal(src).unwrap_or_else(|d| panic!("{d:?}"));
    elaborate(&mut prog).unwrap_or_else(|e| panic!("{e:?}"));
    prog
}

/// The states that may be held in full: `window` of those used last, as many per doubling of
/// the path, and `window` more until the next clearing.
fn bound(effort: &Effort, memory: Memory) -> usize {
    memory.window * (3 + effort.visits.next_power_of_two().ilog2() as usize)
}

/// A record four times as long: as many entries, steps and choices more, but no larger state
/// and only a few more states held. A wrong end is found at the end, and then every other way
/// is tried, back to the start, with no more held than before.
#[test]
fn a_long_record_is_replayed_with_few_states_held() {
    for (name, prog, rounds, entries) in [("soak", soak(), 15, 1_500), ("service", service(), 100, 1_500)] {
        let code = streamlog_pim::load(&prog).unwrap();
        let mut before: Option<Effort> = None;
        for times in [1, 4] {
            let config = Config { workers: 4, ..Config::default() };
            let record = record(&code, config, &[rounds * times]);
            let lines: Vec<String> = record.lines().map(str::to_string).collect();
            assert!(lines.len() > entries * times as usize, "{name}: {} entries", lines.len());
            let (verdict, effort) = replay(&prog, &record, 1_000_000, Memory::default());
            println!("{name}, {} entries: {effort:?}", lines.len());
            verdict.unwrap_or_else(|why| panic!("{name}: {why}"));
            assert!(effort.kept <= bound(&effort, Memory::default()), "{name}: {effort:?}");
            assert!(effort.store <= 100, "{name}: a state grows with the record: {effort:?}");
            assert_eq!(effort.again, 0, "{name}: {effort:?}");
            if let Some(before) = before {
                assert!(effort.visits > 3 * before.visits, "{name}: {before:?} {effort:?}");
                assert!(effort.store <= before.store + 10, "{name}: {before:?} {effort:?}");
                assert!(effort.kept <= before.kept + 3 * Memory::default().window, "{name}: {effort:?}");
            }
            before = Some(effort);
            // Without the hints of the books log the same record is found right.
            let mut plain = lines.clone();
            plain.retain(|l| !l.starts_with("drop "));
            let (verdict, _) = replay(&prog, &text(&plain), 1_000_000, Memory::default());
            verdict.unwrap_or_else(|why| panic!("{name} without the books log: {why}"));
            // The last event is another one; a step in the middle is another task's.
            let mut last = lines.clone();
            let k = *lines_of(&last, &["event"]).last().unwrap();
            last[k].push('0');
            let mut middle = lines.clone();
            let steps = lines_of(&middle, &["chan"]);
            middle[steps[steps.len() / 2]].push_str(".s99");
            let mut status = lines.clone();
            *status.last_mut().unwrap() = "status 2".to_string();
            for (what, wrong) in [("last event", last), ("a step's task", middle), ("status", status)] {
                let (verdict, tried) = replay(&prog, &text(&wrong), 1_000_000, Memory::default());
                println!("{name}, {} entries, wrong {what}: {tried:?}", wrong.len());
                let why = verdict.expect_err("a wrong record is accepted");
                assert!(why.contains("follows the record: "), "{name}, wrong {what}: {why}");
                assert!(tried.kept <= bound(&tried, Memory::default()), "{name}, wrong {what}: {tried:?}");
                assert!(tried.store <= 100, "{name}, wrong {what}: {tried:?}");
                // Going back walks some paths again, but none from the start.
                assert!(tried.again < 5 * tried.steps, "{name}, wrong {what}: {tried:?}");
            }
        }
    }
}

/// One entry of a record altered, by `kind`, or `None` if it has none of the sort.
fn altered(record: &str, kind: usize, rng: &mut Rng) -> Option<String> {
    let mut lines: Vec<String> = record.lines().map(str::to_string).collect();
    let mut one = |of: Vec<usize>| (!of.is_empty()).then(|| of[rng.below(of.len())]);
    match kind {
        0 => {
            lines.remove(one(lines_of(&lines, &["chan", "event", "member"]))?);
        }
        1 => {
            let steps = lines_of(&lines, &["chan"]);
            let k = one((1..steps.len()).collect())?;
            lines.swap(steps[k - 1], steps[k]);
        }
        2 => {
            let events = lines_of(&lines, &["event"]);
            let k = one((1..events.len()).collect())?;
            lines.swap(events[k - 1], events[k]);
        }
        3 => {
            let k = one(lines_of(&lines, &["member"]))?;
            lines[k].push('0');
        }
        4 => {
            let k = one(lines_of(&lines, &["chan"]))?;
            lines.insert(k, lines[k].clone());
        }
        _ => {
            // Two channels of one number, which no run writes.
            let mut channels = lines_of(&lines, &["alloc"]);
            channels.retain(|k| !lines[*k].contains(" f"));
            let k = one(channels)?;
            lines.insert(k, lines[k].clone());
        }
    }
    Some(text(&lines))
}

/// The verdict on a record, right or altered, and its text are the same whether every state
/// is held, or next to none and most are walked again, or states share their hashes. The books
/// log is a hint: without it, or in the wrong order, a right record takes more tries and is
/// still accepted.
#[test]
fn the_verdict_does_not_depend_on_what_is_held() {
    let all = Memory { window: usize::MAX / 2, ..Memory::default() };
    let little = Memory { window: 2, ..Memory::default() };
    let colliding = Memory { window: 2, hash_bits: 4 };
    let (mut right, mut refused, mut again, mut most) = (0, 0, 0, 0);
    for seed in first()..first() + runs() {
        let (prog, code) = generated(seed);
        let rng = &mut Rng::new(50_000 + seed);
        for (workers, quantum) in [(1, 256), (4, 1)] {
            let config = Config { workers, quantum, jitter: Some(seed), ..Config::traced() };
            let record = record(&code, config, &[41, 42][..(seed % 3) as usize]);
            let lines: Vec<String> = record.lines().map(str::to_string).collect();
            let mut plain = lines.clone();
            plain.retain(|l| !l.starts_with("drop "));
            let mut reversed = lines.clone();
            let drops = lines_of(&lines, &["drop"]);
            for (k, i) in drops.iter().rev().enumerate() {
                reversed[drops[k]] = lines[*i].clone();
            }
            let mut check = |record: &str, wanted: Option<bool>, what: &str| {
                let what = format!("seed {seed}, {workers} workers, {what}");
                let (verdict, _) = replay(&prog, record, 20_000, all);
                if let Some(wanted) = wanted {
                    assert_eq!(verdict.is_ok(), wanted, "{what}: {verdict:?}\n{record}");
                }
                for memory in [little, colliding, Memory::default()] {
                    let (other, effort) = replay(&prog, record, 20_000, memory);
                    assert_eq!(other, verdict, "{what}, {memory:?}\n{record}");
                    again += effort.again;
                    most = most.max(effort.visits);
                }
                right += usize::from(verdict.is_ok());
                refused += usize::from(verdict.is_err());
            };
            check(&record, Some(true), "as recorded");
            check(&text(&plain), Some(true), "without the books log");
            check(&text(&reversed), Some(true), "the books log reversed");
            for kind in 0..6 {
                if let Some(record) = altered(&record, kind, rng) {
                    // Some alterations are other runs of the program; a step too many is not.
                    let wanted = matches!(kind, 3 | 4).then_some(false);
                    check(&record, wanted, &format!("alteration {kind}"));
                }
            }
        }
    }
    println!("{right} records accepted, {refused} refused; {again} steps walked again, up to {most} states");
    assert!(right > 100 && refused > 100 && again > 1_000, "the records are not varied enough");
}

/// §3.3, v0.13.2: a send that finds room on a channel whose receive end only a value out of
/// reach still names may fail and may go through. The replay follows both runs, so what it
/// drops from its states (`streamlog_psi::collect`) must keep that value.
#[test]
fn a_send_that_only_a_lost_value_lets_through_replays() {
    let src = "Ext: out : ch(int)
P₀ = (νc:int, 1) (νφ:rcv(int)) φ! := c⁻ . c⁺⟨1⟩ . out⟨1⟩ . 0
";
    let mut prog = streamlog_syntax::load_formal(src).unwrap();
    elaborate(&mut prog).unwrap();
    let went = format!("{HEADER}\nalloc 0 0\nchan 0 send 0\nevent 0 out!1\nstatus 0\n");
    let failed = format!("{HEADER}\nalloc 0 0\nevent 0 err(closed)\nstatus 1\n");
    let neither = format!("{HEADER}\nalloc 0 0\nevent 0 out!1\nstatus 0\n");
    for (record, accepted) in [(went, true), (failed, true), (neither, false)] {
        let (verdict, _) = replay(&prog, &record, 1_000, Memory::default());
        assert_eq!(verdict.is_ok(), accepted, "{verdict:?}\n{record}");
    }
}

/// A program without a choice for a long time: the types of the variables a loop opens go as
/// well, though no step drops a name.
#[test]
fn a_long_computation_holds_no_more_the_longer_it_goes_on() {
    let src = "Ext: in : ch(int), out : ch(int)
proc count : +int × +int × +snd(int)
count(i, n, o) :- if ord::lt(i, n) then (∃j:int) once int::add(i, 1, j) . count(j, n, o) . 0 else o⟨i⟩ . 0
P₀ = in(n) . (νc:int, 1) spawn count(0, n, c⁺) . c⁻(x) . out⟨x⟩ . 0
";
    let mut prog = streamlog_syntax::load_formal(src).unwrap();
    elaborate(&mut prog).unwrap();
    let code = streamlog_pim::load(&prog).unwrap();
    let record = record(&code, Config::default(), &[2_000]);
    let (verdict, effort) = replay(&prog, &record, 100_000, Memory::default());
    println!("{verdict:?}; {effort:?}");
    verdict.unwrap();
    assert!(effort.steps > 10_000 && effort.choices < 10 && effort.store < 200, "{effort:?}");
}

/// A record that gives two channels one number, which no run writes, is followed as it always
/// was: the steps under the number are those of both, in their order, and each is followed
/// once, though the first channel is gone when the second one comes.
#[test]
fn two_channels_of_one_number_share_their_steps() {
    let src = "Ext: out : ch(int)
P₀ = (νc:int, 1) c⁺⟨1⟩ . c⁻(x) . (νd:int, 1) d⁺⟨2⟩ . d⁻(y) . out⟨y⟩ . 0
";
    let mut prog = streamlog_syntax::load_formal(src).unwrap();
    elaborate(&mut prog).unwrap();
    let round = "chan 0 send 0\nchan 0 recv 0\n";
    for (rounds, accepted) in [(1, false), (2, true), (3, false)] {
        let record =
            format!("{HEADER}\nalloc 0 0\nalloc 0 0\n{}event 0 out!2\nstatus 0\n", round.repeat(rounds));
        let (verdict, _) = replay(&prog, &record, 1_000, Memory::default());
        assert_eq!(verdict.is_ok(), accepted, "{verdict:?}\n{record}");
    }
}

/// A run cut off after a send that a task came to by a long computation, while another task was
/// about to drop the receive end: the replay loses patience with the computation and tries
/// the drop, after which the send cannot go through any more. Going on without it must stay
/// open, each time the patience ends.
#[test]
fn going_on_without_a_dropping_step_stays_open() {
    let src = "proc slow : +int × +snd(int)
slow(n, o) :- if ord::lt(0, n) then (∃m:int) once int::sub(n, 1, m) . slow(m, o) . 0 else o⟨1⟩ . 0
proc drop : +rcv(int)
drop(i) :- 0
P₀ = (νc:int, 1) spawn slow(200, c⁺) . spawn drop(c⁻) . 0
";
    let mut prog = streamlog_syntax::load_formal(src).unwrap();
    elaborate(&mut prog).unwrap_or_else(|e| panic!("{e:?}"));
    let record = |task: &str| format!("{HEADER}\nalloc 0 0\nchan 0 send {task}\ncut\nstatus 4\n");
    for memory in [Memory::default(), Memory { window: 2, hash_bits: 1 }] {
        let (verdict, effort) = replay(&prog, &record("0.s0"), 100_000, memory);
        assert!(verdict.is_ok() && effort.choices > 4, "{verdict:?} {effort:?}");
        let (verdict, effort) = replay(&prog, &record("0.s1"), 100_000, memory);
        assert!(verdict.is_err() && effort.steps < 10_000, "{verdict:?} {effort:?}");
    }
}

/// The mark of a channel is that of the first failure, and a member that a failure removes
/// sets one without a label. The record does not say when, only what the reader saw: both
/// orders are runs, and the replay finds each.
#[test]
fn the_silent_mark_of_a_removed_member_waits_for_the_others() {
    let src = "proc hold : +snd(int)
hold(o) :- o⟨1⟩ . 0
proc crew : +snd(int)
crew(o) :- spawn hold(o) . (1 = 2) . 0
proc bad : +snd(int)
bad(o) :- (1 = 2) . o⟨2⟩ . 0
proc read : +rcv(int)
read(i) :- i(x) . 0
P₀ = (νc:int, 1) (νw:std::outcome) group w! crew(c⁺) . spawn bad(c⁺) . spawn read(c⁻) . 0
";
    let mut prog = streamlog_syntax::load_formal(src).unwrap();
    elaborate(&mut prog).unwrap_or_else(|e| panic!("{e:?}"));
    for (seen, accepted) in [("poisoned(fail)", true), ("poisoned(aborted)", true), ("closed", false)] {
        let record = format!(
            "{HEADER}\nalloc 0 0\nalloc 0 f1\nmember 0.s0 1\nevent 0.s0 caught(fail)\n\
             event 0.s1 err(fail)\nevent 0.s2 err({seen})\nstatus 1\n"
        );
        let (verdict, _) = replay(&prog, &record, 10_000, Memory::default());
        assert_eq!(verdict.is_ok(), accepted, "{verdict:?}\n{record}");
    }
}

/// Groups within groups, one of which fails while the last member of an inner one ends: in the
/// specification the end of a group and of the groups above it is one step, and a failure comes
/// before it or after it. The record must say which: every run replays, and the steps that the replay
/// finds lead the reference machine to the same end.
#[test]
fn a_failure_comes_before_the_end_of_an_inner_group_or_after_it() {
    // The innermost member shows one, two or three outputs. So a machine that always runs the tasks in the
    // same order, as a busy one with few processors does, still has runs in which the failure comes first.
    let sources = [
        // The outer member fails while the inner one shows its outputs and ends.
        "ext out : ch(int)\next end : ch(std::outcome)\n\
         proc outer : prom(std::outcome)\nouter(v) :- group v inner(0) . 1 = 2 . 0\n\
         proc inner : +int\ninner(n) :- out⟨1⟩ . MORE0\n\
         main = (νw:std::outcome) (νv:std::outcome) group w! outer(v!) . wait w(x) . end⟨x⟩ .\n\
                wait v(y) . end⟨y⟩ . 0\n",
        // Three groups: the innermost one ends, and with it the middle one, while the outer one fails.
        "ext out : ch(int)\next end : ch(std::outcome)\n\
         proc one : prom(std::outcome) × prom(std::outcome)\none(v, u) :- group v two(u) . out⟨1⟩ . 1 = 2 . 0\n\
         proc two : prom(std::outcome)\ntwo(u) :- group u three(0) . 0\n\
         proc three : +int\nthree(n) :- out⟨3⟩ . MORE0\n\
         main = (νw:std::outcome) (νv:std::outcome) (νu:std::outcome) group w! one(v!, u!) .\n\
                wait w(x) . end⟨x⟩ . wait v(y) . end⟨y⟩ . wait u(z) . end⟨z⟩ . 0\n",
    ];
    for src in sources {
        let variants: Vec<(Program, Arc<Code>)> = (0..3)
            .map(|more| {
                let src = src.replace("MORE", &"out⟨2⟩ . ".repeat(more));
                let mut prog = streamlog_syntax::load_formal(&src).unwrap_or_else(|d| panic!("{d:?}\n{src}"));
                elaborate(&mut prog).unwrap_or_else(|e| panic!("{e:?}\n{src}"));
                let code = streamlog_pim::load(&prog).unwrap();
                (prog, code)
            })
            .collect();
        let input = |v: &str| Err(format!("no input is expected: {v}"));
        let mut ends = BTreeSet::new();
        // With an end of the inner group and one of the group above it that are two steps, one run in
        // some 270 of the second program with one output does not replay (measured with such a runtime).
        // Which runs come up is up to the machine, so there are up to 20 times as many until one with
        // a removal was there.
        let removed = |ends: &BTreeSet<Vec<String>>| {
            ends.iter().any(|t| t.iter().any(|l: &String| l.contains("std::aborted")))
        };
        for seed in first()..first() + 480 * runs() {
            if seed >= first() + 24 * runs() && removed(&ends) {
                break;
            }
            let (prog, code) = &variants[seed as usize % 3];
            let workers = 2 + (seed / 3) as usize % 3;
            let config = Config { workers, quantum: 1, jitter: Some(seed), ..Config::traced() };
            let record = record(code, config, &[]);
            let steps = streamlog_psi::replay::steps(prog, &record, 10_000, &input)
                .unwrap_or_else(|why| panic!("seed {seed}: {why}\n{record}"));
            let machine = Machine::new(prog).unwrap();
            let mut s = machine.initial();
            let mut shown = Vec::new();
            for (id, rule, _) in &steps {
                shown.push(machine.step_with(&mut s, id, *rule).unwrap().label);
            }
            assert_eq!(machine.halt(&s), Some(Outcome::Completed), "seed {seed}\n{record}");
            let shown: Vec<String> =
                shown.iter().filter(|l| l.is_visible()).map(ToString::to_string).collect();
            let events = record.lines().filter_map(|l| l.strip_prefix("event ")?.split_once(' '));
            assert_eq!(shown, events.map(|(_, l)| l.to_string()).collect::<Vec<_>>(), "seed {seed}");
            ends.insert(shown);
        }
        // Without such a run the test would show nothing.
        assert!(removed(&ends), "{ends:?}");
    }
}
