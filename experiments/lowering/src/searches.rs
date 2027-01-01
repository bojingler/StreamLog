//! Searches as the reference machine does them, one program on a line with its queries and their answers: to be held against the search that is proven in Lean
//! (`proofs/Run/Searches.lean`).
//!
//! The queries are those that the tasks of a program ask in one of its runs. For each: the answers in their order, as instances of the arguments, whether the
//! traversal has ended, and how many steps it took.

use super::runs::accepted;
use super::schedules::together;
use super::{bulk, list, lowered, q, query, read, term};
use std::collections::BTreeSet;
use std::path::Path;
use streamlog_core::*;
use streamlog_gen::edits::{EditRng, edit};
use streamlog_gen::sources::{Source, conformance, fenced};
use streamlog_gen::{Rng, concurrent_program, concurrent_v013, eligible, eligible_v012};
use streamlog_psi::search::Traversal;
use streamlog_psi::{Enabled, Machine, Status};
use streamlog_syntax::Syntax;

const STEPS: u64 = 600;

/// The queries at the heads of the tasks in a run, one task after the other.
fn asked(p: &Program) -> Vec<Query> {
    let Ok(machine) = Machine::new(p) else { return vec![] };
    let machine = machine.with_sub_steps(4);
    let mut s = machine.initial();
    let (mut seen, mut all) = (BTreeSet::new(), vec![]);
    for turn in 0..300_usize {
        for task in s.tasks.values().filter(|t| matches!(t.status, Status::Run)) {
            let asks = match &task.proc {
                Proc::If(c, ..) => Some(c),
                Proc::Act(Action::Once(c) | Action::All(_, _, _, c), _) => Some(c),
                _ => None,
            };
            if let Some(c) = asks {
                if seen.insert(query(c)) {
                    all.push(c.clone());
                }
            }
        }
        let ready: Vec<_> = machine
            .enabled_all(&s)
            .into_iter()
            .filter(|(_, e)| matches!(e, Enabled::Step(_)))
            .map(|(id, _)| id)
            .collect();
        if ready.is_empty() || machine.step(&mut s, &ready[turn % ready.len()], None).is_err() {
            break;
        }
    }
    all
}

/// The traversal of a query, as far as `STEPS` go.
fn searched(p: &Program, c: &Query) -> Option<String> {
    let mut t = Traversal::start(c, Supply(1_000_000));
    let mut steps = 0;
    while steps < STEPS && t.yielded.len() < 200 {
        // A traversal within this one that does not end soon is left out.
        match t.advance_with(p, 300) {
            Ok(true) if t.pending.is_none() => steps += 1,
            Ok(false) => break,
            _ => return None,
        }
    }
    let answers = list(&t.yielded, |eta| {
        let eta = Subst(eta.iter().cloned().collect());
        list(&c.args, |a| term(&eta.apply(a)))
    });
    Some(format!(r#"{{"query":{},"ended":{},"steps":{steps},"answers":{answers}}}"#, query(c), t.exhausted()))
}

/// The line of a program, if it is accepted and asks something.
fn line(text: &str, syntax: Syntax, id: &str) -> Option<String> {
    let form = lowered(streamlog_syntax::load(text, syntax).ok()?)?;
    if form.len() > 60_000 || bulk(&form) {
        return None;
    }
    let p = accepted(read::program(&form).ok()?).ok()?;
    let searches: Vec<String> = asked(&p).iter().take(12).filter_map(|c| searched(&p, c)).collect();
    if searches.is_empty() {
        return None;
    }
    // A line break stands only between the fields: in a text it is written as `\u000a`.
    Some(format!(
        r#"{{"id":{},"program":{},"searches":[{}]}}"#,
        q(id),
        form.replace('\n', ""),
        searches.join(",")
    ))
}

/// `searches <conformance> <skills> <count> <seed>`
pub fn set(cases: &Path, skills: &Path, count: u64, seed: u64) {
    let mut sources = conformance(cases);
    sources.extend(fenced(skills));
    let syntax = |s: &Source| if s.kl1 { Syntax::Kl1 } else { Syntax::Formal };
    let corpus: Vec<_> = sources.iter().filter(|s| !s.includes_files() && !s.is_rejection()).collect();
    together(corpus.len() + count as usize, |i| {
        if let Some(s) = corpus.get(i) {
            return line(&s.text, syntax(s), &s.name);
        }
        let n = seed.wrapping_add((i - corpus.len()) as u64);
        let mut rng = Rng::new(n);
        let (text, syntax) = match n % 6 {
            0 => {
                let e = eligible(&mut rng);
                (e.program(&e.queries[0], "all"), Syntax::Formal)
            }
            1 | 2 => {
                let e = eligible_v012(&mut rng);
                (e.program(&e.queries[0], "all"), Syntax::Formal)
            }
            3 => (concurrent_program(&mut rng, 3), Syntax::Formal),
            4 => (concurrent_v013(&mut rng, 3), Syntax::Formal),
            _ => {
                let mut rng = EditRng::new(n);
                let s = corpus[rng.below(corpus.len())];
                (edit(&s.text, &mut rng).0, syntax(s))
            }
        };
        line(&text, syntax, &format!("random {n}"))
    });
}
