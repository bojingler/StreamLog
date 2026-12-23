//! The visible traces of the runs that end, put together from the graph of states that an
//! exploration found (`explore.rs`).
//!
//! What a state can still show until a run ends is a set of *suffixes*. The states are taken in
//! strongly connected components, each after those it leads to. States that reach one another by
//! steps that show nothing have the same suffixes. If a step inside a component shows an event and
//! an end can be reached from there, a run can show it again and again before it ends: there are
//! traces without end, and only some are kept.

use crate::fair::strong_components;
use std::collections::{BTreeSet, VecDeque};
use std::rc::Rc;
use streamlog_core::Label;

/// A step from one state to another, with its label if that is visible.
#[derive(Clone, Copy, Debug)]
pub struct Shown<'a> {
    pub from: usize,
    pub to: usize,
    pub label: Option<&'a Label>,
}

/// How many events the suffixes of a component with endless traces may have together. Its states
/// get at least one suffix each beyond that, so that the states before it see that there are some.
const LOOPED: usize = 200_000;

type Set = BTreeSet<Vec<Label>>;

/// Adds a suffix to a set that holds at most `keep`; false if there was no room for it.
fn add(set: &mut Set, suffix: Vec<Label>, keep: usize) -> bool {
    if set.len() < keep {
        set.insert(suffix);
        return true;
    }
    set.contains(&suffix)
}

fn after(label: Option<&Label>, suffix: &[Label]) -> Vec<Label> {
    label.into_iter().chain(suffix).cloned().collect()
}

/// The traces of all finite paths from state 0 to an end, and whether there are more than those
/// kept. `ends[n]` is what a run shows that ends in state `n`; `keep` bounds the traces kept. Every
/// state is reached from state 0, as those of an exploration are.
pub fn traces(ends: &[Option<Vec<Label>>], steps: &[Shown<'_>], keep: usize) -> (Set, bool) {
    let mut out: Vec<Vec<usize>> = vec![Vec::new(); ends.len()];
    for (e, step) in steps.iter().enumerate() {
        out[step.from].push(e);
    }
    let successors: Vec<Vec<usize>> =
        out.iter().map(|es| es.iter().map(|&e| steps[e].to).collect()).collect();
    let mut suffixes: Vec<Option<Rc<Set>>> = vec![None; ends.len()];
    let mut more = false;
    for part in strong_components(&successors) {
        let inside: BTreeSet<usize> = part.iter().copied().collect();
        let inner = |e: &usize| inside.contains(&steps[*e].to);
        let looped = part.iter().any(|n| out[*n].iter().any(|e| inner(e) && steps[*e].label.is_some()));
        // What the runs show that end here or leave the component from `n`.
        let mut leaving = |n: usize, set: &mut Set, keep: usize| {
            if let Some(end) = &ends[n] {
                more |= !add(set, end.clone(), keep);
            }
            for &e in out[n].iter().filter(|e| !inner(e)) {
                let Some(there) = &suffixes[steps[e].to] else { continue };
                for suffix in there.iter() {
                    if !add(set, after(steps[e].label, suffix), keep) {
                        more = true;
                        break;
                    }
                }
            }
        };
        if !looped {
            let mut set = Set::new();
            part.iter().for_each(|&n| leaving(n, &mut set, keep));
            let set = Rc::new(set);
            part.iter().for_each(|&n| suffixes[n] = Some(set.clone()));
            continue;
        }
        let mut room = LOOPED;
        let place = |n: usize| part.binary_search(&n).expect("a state of the component");
        let mut sets: Vec<Set> = vec![Set::new(); part.len()];
        let mut into: Vec<Vec<usize>> = vec![Vec::new(); part.len()];
        for &n in &part {
            leaving(n, &mut sets[place(n)], keep);
            for &e in out[n].iter().filter(|e| inner(e)) {
                into[place(steps[e].to)].push(e);
            }
        }
        // Backwards along the steps, breadth first: those of few steps come before the others.
        let mut fresh: VecDeque<(usize, Vec<Label>)> =
            sets.iter().enumerate().flat_map(|(i, set)| set.iter().map(move |s| (i, s.clone()))).collect();
        more |= !fresh.is_empty();
        while let Some((i, suffix)) = fresh.pop_front() {
            for &e in &into[i] {
                let from = place(steps[e].from);
                let longer = after(steps[e].label, &suffix);
                let set = &mut sets[from];
                if (set.is_empty() || set.len() < keep && room > 0) && set.insert(longer.clone()) {
                    room = room.saturating_sub(longer.len() + 1);
                    fresh.push_back((from, longer));
                }
            }
        }
        for (&n, set) in part.iter().zip(sets) {
            suffixes[n] = Some(Rc::new(set));
        }
    }
    let first = suffixes.first_mut().and_then(Option::take).unwrap_or_default();
    drop(suffixes);
    (Rc::unwrap_or_clone(first), more)
}

#[cfg(test)]
mod tests {
    use super::*;
    use streamlog_core::{Outcome, Symbol, Term};

    fn out(n: i64) -> Label {
        Label::Out(Symbol::new("o"), Term::Int(n.into()))
    }

    const DONE: Label = Label::Halt(Outcome::Completed);

    /// Steps `(from, event or 0, to)`.
    fn found(states: usize, ends: &[usize], steps: &[(usize, i64, usize)], keep: usize) -> (Set, bool) {
        let labels: Vec<Option<Label>> = steps.iter().map(|(_, l, _)| (*l != 0).then(|| out(*l))).collect();
        let shown: Vec<Shown<'_>> = steps
            .iter()
            .zip(&labels)
            .map(|((from, _, to), label)| Shown { from: *from, to: *to, label: label.as_ref() })
            .collect();
        let ends: Vec<Option<Vec<Label>>> =
            (0..states).map(|n| ends.contains(&n).then(|| vec![DONE])).collect();
        traces(&ends, &shown, keep)
    }

    /// The states 1 and 2 reach one another. Until 0.4.20 state 2 was finished while 1 was not, and
    /// what 1 can still show was missing where 2 is reached by another way.
    #[test]
    fn a_state_on_a_cycle_shows_what_the_others_on_it_can() {
        let steps = [(0, 1, 1), (0, 0, 3), (1, 0, 2), (1, 0, 4), (2, 0, 1), (3, 0, 0), (3, 2, 2)];
        let (all, more) = found(5, &[4], &steps, usize::MAX);
        assert_eq!(all, BTreeSet::from([vec![out(1), DONE], vec![out(2), DONE]]));
        assert!(!more);
    }

    #[test]
    fn an_event_that_can_be_repeated_before_the_end_makes_traces_without_end() {
        let (some, more) = found(2, &[1], &[(0, 1, 0), (0, 0, 1)], 3);
        assert!(more);
        assert_eq!(some, BTreeSet::from([vec![DONE], vec![out(1), DONE], vec![out(1), out(1), DONE]]));
        // Without a bound of its own as well, and not where no run ends.
        assert!(found(2, &[1], &[(0, 1, 0), (0, 0, 1)], usize::MAX).1);
        assert_eq!(found(2, &[], &[(0, 1, 0), (0, 0, 1)], 3), (Set::new(), false));
    }

    #[test]
    fn exactly_as_many_traces_as_are_kept_are_not_more() {
        let steps = [(0, 1, 1), (0, 2, 1), (0, 0, 2), (2, 1, 1), (2, 2, 1)];
        assert!(!found(3, &[1], &steps, 2).1);
        assert!(found(3, &[1], &steps, 1).1);
    }

    /// Against the definition, on random graphs: every path to an end, up to a length by which each
    /// trace of a graph with finitely many has been seen.
    #[test]
    fn random_graphs_show_the_traces_of_their_paths() {
        let mut seed = 1u64;
        let mut below = |n: usize| {
            seed = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1_442_695_040_888_963_407);
            (seed >> 33) as usize % n
        };
        let (mut finite, mut endless, mut cycles) = (0, 0, 0);
        for _ in 0..2_000 {
            let states = 2 + below(4);
            let steps: Vec<(usize, i64, usize)> = (0..1 + below(8))
                .map(|_| (below(states), if below(3) == 0 { 1 + below(2) as i64 } else { 0 }, below(states)))
                .collect();
            let ends: Vec<usize> = (0..states).filter(|_| below(4) == 0).collect();
            // Every (state, what was shown) that at most `most` events lead to.
            let most = 2 * states;
            let mut seen = BTreeSet::from([(0, Vec::new())]);
            let mut next = vec![(0, Vec::new())];
            while let Some((at, shown)) = next.pop() {
                for (from, l, to) in &steps {
                    let mut shown = shown.clone();
                    shown.extend((*l != 0).then(|| out(*l)));
                    if *from == at && shown.len() <= most && seen.insert((*to, shown.clone())) {
                        next.push((*to, shown));
                    }
                }
            }
            let reached: BTreeSet<usize> = seen.iter().map(|(at, _)| *at).collect();
            let steps: Vec<(usize, i64, usize)> =
                steps.into_iter().filter(|(from, _, _)| reached.contains(from)).collect();
            let by_paths: Set = seen
                .into_iter()
                .filter(|(at, _)| ends.contains(at))
                .map(|(_, mut shown)| {
                    shown.push(DONE);
                    shown
                })
                .collect();
            // A trace with as many events as there are states has passed one of them twice, with an
            // event between; and going round once adds at most as many.
            let without_end = by_paths.iter().any(|t| t.len() > states);
            let (all, more) = found(states, &ends, &steps, 500);
            assert_eq!(more, without_end, "{states} states, ends {ends:?}, steps {steps:?}");
            if without_end {
                endless += 1;
                assert!(all.iter().filter(|t| t.len() <= most).all(|t| by_paths.contains(t)));
            } else {
                finite += usize::from(!all.is_empty());
                assert_eq!(all, by_paths, "{states} states, ends {ends:?}, steps {steps:?}");
            }
            cycles += usize::from(steps.iter().any(|(from, _, to)| from == to));
        }
        assert!(finite > 200 && endless > 100 && cycles > 200, "{finite} {endless} {cycles}");
    }
}
