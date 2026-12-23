//! Fair runs that never end, in a graph of states (specification §3.7).
//!
//! The exploration of every interleaving (`crate::explore`) builds a graph whose nodes are
//! states taken up to renaming, with the live tasks of each numbered by **age**: their rank
//! in the order of creation. A task keeps its number from state to state as long as no older
//! task ends; when one does, the younger ones move down by one, and a new task takes the next
//! number. An edge records the number of the task that acted, whether the step was R-WAKE,
//! and the number of a task that ended in it. So "task `r`" is defined along any path.
//!
//! A run that never ends is a path that stays in one strongly connected component `C` from
//! some point on. Let `m` be the least number at which a task ends on an edge of `C`. No task
//! numbered below `m` ends in `C`, and new tasks take the top numbers, so every number below
//! `m` names one task throughout `C`. A run through all of `C`, repeated, ends a task
//! numbered `m` in every round, so every task numbered `m` or more moves down and disappears
//! after finitely many rounds, and fairness asks nothing of it ("vacuous for an identity that
//! eventually disappears"). For the numbers `r < m`:
//!
//! - **(i)** weak fairness for running tasks: if task `r` is in `run` or `srch` with an
//!   enabled transition other than an input in every state of `C`, some edge of `C` has
//!   actor `r`. Otherwise no run in `C` is fair, nor in any part of `C`.
//! - **(ii)** strong fairness for waking: no task stays suspended through the whole run while
//!   R-WAKE for it is enabled somewhere in it. If task `r` is suspended in every state of `C`
//!   and R-WAKE for it is enabled in some, the states where it is enabled are removed and the
//!   components of the rest are asked again, with `m` computed again there: it can only grow,
//!   and the numbers between the old `m` and the new one take on obligations.
//!
//! A path through all of `C` is the fairest a run in `C` can be for (i) and for the numbers
//! at or above `m`; only (ii) can need a smaller part, which the refinement finds.
//!
//! The cycle reported for a fair component passes every edge and state that an obligation
//! needs, and is checked by the rule for a single cycle before it is reported.

use std::collections::{BTreeSet, VecDeque};

/// What fairness needs to know of a task in a state.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct TaskFacts {
    /// In status `run` or `srch`.
    pub running: bool,
    /// A transition of its own other than an environment input is enabled.
    pub stepping: bool,
    /// Suspended: `waitf`, `waitc` or `blk`.
    pub suspended: bool,
    /// R-WAKE for it is enabled.
    pub wake: bool,
}

/// An edge of the graph: the task that acted (none for an input line that no task took),
/// whether the step was R-WAKE, and the number of the task that ended in it, if one did.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Edge {
    pub from: usize,
    pub to: usize,
    pub actor: Option<usize>,
    pub wake: bool,
    pub ended: Option<usize>,
    /// An R-SEND taken while its channel was abandoned (v0.13.2): clause (iii) of §3.7 says
    /// no channel is the target of infinitely many, so no fair run repeats such an edge, and
    /// the search for fair cycles leaves it out.
    pub unnoticed: bool,
}

/// The facts of each task of each state, by number; `None` for a state not expanded (an
/// exploration cut off), which has no edges and so is in no cycle.
pub type Facts = [Option<Vec<TaskFacts>>];

fn facts(nodes: &Facts, u: usize) -> &[TaskFacts] {
    nodes[u].as_deref().unwrap_or(&[])
}

/// The strongly connected components of a graph, given by the successors of each node: each
/// component in ascending order, and after all those it leads to (Tarjan's algorithm).
pub fn strong_components(successors: &[Vec<usize>]) -> Vec<Vec<usize>> {
    let n = successors.len();
    let (mut index, mut low) = (vec![usize::MAX; n], vec![0; n]);
    let mut on_stack = vec![false; n];
    let mut stack = Vec::new();
    let mut next = 0;
    let mut found = Vec::new();
    for root in 0..n {
        if index[root] != usize::MAX {
            continue;
        }
        let mut work: Vec<(usize, usize)> = vec![(root, 0)];
        index[root] = next;
        low[root] = next;
        next += 1;
        stack.push(root);
        on_stack[root] = true;
        while let Some(&mut (v, ref mut i)) = work.last_mut() {
            if let Some(&w) = successors[v].get(*i) {
                *i += 1;
                if index[w] == usize::MAX {
                    index[w] = next;
                    low[w] = next;
                    next += 1;
                    stack.push(w);
                    on_stack[w] = true;
                    work.push((w, 0));
                } else if on_stack[w] {
                    low[v] = low[v].min(index[w]);
                }
                continue;
            }
            work.pop();
            if let Some(&(parent, _)) = work.last() {
                low[parent] = low[parent].min(low[v]);
            }
            if low[v] == index[v] {
                let mut comp = Vec::new();
                while let Some(w) = stack.pop() {
                    on_stack[w] = false;
                    comp.push(w);
                    if w == v {
                        break;
                    }
                }
                comp.sort_unstable();
                found.push(comp);
            }
        }
    }
    found
}

/// The strongly connected components of the subgraph on `within`, each with at least one
/// edge inside it (Tarjan's algorithm, without recursion).
pub fn components(edges: &[Edge], within: &BTreeSet<usize>) -> Vec<BTreeSet<usize>> {
    let nodes: Vec<usize> = within.iter().copied().collect();
    let index_of = |u: usize| nodes.binary_search(&u).ok();
    let mut out_edges: Vec<Vec<usize>> = vec![Vec::new(); nodes.len()];
    for e in edges.iter().filter(|e| !e.unnoticed) {
        if let (Some(a), Some(b)) = (index_of(e.from), index_of(e.to)) {
            out_edges[a].push(b);
        }
    }
    let mut found: Vec<BTreeSet<usize>> = strong_components(&out_edges)
        .into_iter()
        .map(|c| c.into_iter().map(|v| nodes[v]).collect())
        .collect();
    found.retain(|comp| edges.iter().any(|e| !e.unnoticed && comp.contains(&e.from) && comp.contains(&e.to)));
    found
}

/// The edges inside a set of states.
fn inner<'e>(edges: &'e [Edge], comp: &BTreeSet<usize>) -> Vec<&'e Edge> {
    edges.iter().filter(|e| !e.unnoticed && comp.contains(&e.from) && comp.contains(&e.to)).collect()
}

/// The least number at which a task ends on one of the edges; `usize::MAX` if none does.
fn least_ending(edges: &[&Edge]) -> usize {
    edges.iter().filter_map(|e| e.ended).min().unwrap_or(usize::MAX)
}

/// The numbers that keep their task throughout `comp`: those below `m` and below the number
/// of tasks of every state in it.
fn persistent(nodes: &Facts, comp: &BTreeSet<usize>, m: usize) -> usize {
    comp.iter().map(|&u| facts(nodes, u).len()).min().unwrap_or(0).min(m)
}

/// The part of the component `comp` that holds a fair run that never ends, if there is one
/// (the rule of the module documentation).
pub fn fair_part(nodes: &Facts, edges: &[Edge], comp: &BTreeSet<usize>) -> Option<BTreeSet<usize>> {
    let inside = inner(edges, comp);
    if inside.is_empty() {
        return None;
    }
    let m = least_ending(&inside);
    let numbers = persistent(nodes, comp, m);
    // (i): a task that stays enabled and idle through all of `comp` stays so in every part.
    for r in 0..numbers {
        let enabled_throughout = comp.iter().all(|&u| {
            let f = facts(nodes, u)[r];
            f.running && f.stepping
        });
        if enabled_throughout && !inside.iter().any(|e| e.actor == Some(r)) {
            return None;
        }
    }
    // (ii): a task suspended throughout with R-WAKE enabled somewhere: leave out the states
    // where it is, and ask again of what remains.
    for r in 0..numbers {
        let suspended_throughout = comp.iter().all(|&u| facts(nodes, u)[r].suspended);
        if suspended_throughout && comp.iter().any(|&u| facts(nodes, u)[r].wake) {
            let rest: BTreeSet<usize> = comp.iter().copied().filter(|&u| !facts(nodes, u)[r].wake).collect();
            return components(edges, &rest).iter().find_map(|part| fair_part(nodes, edges, part));
        }
    }
    Some(comp.clone())
}

/// The first part of a component of the graph that holds a fair run that never ends,
/// considering the components in the order of their least state.
pub fn fair_component(nodes: &Facts, edges: &[Edge]) -> Option<BTreeSet<usize>> {
    let all: BTreeSet<usize> = (0..nodes.len()).filter(|&u| nodes[u].is_some()).collect();
    let mut comps = components(edges, &all);
    comps.sort_by_key(|c| c.first().copied());
    comps.iter().find_map(|comp| fair_part(nodes, edges, comp))
}

/// Whether the cycle (the edges in order, the last ending where the first begins), repeated,
/// is a fair run: the rule for a single cycle, the component rule on the states and edges of
/// the cycle alone.
pub fn check_cycle(nodes: &Facts, edges: &[Edge], cycle: &[usize]) -> Result<(), String> {
    let (Some(&first), Some(&last)) = (cycle.first(), cycle.last()) else {
        return Err("the cycle has no edge".into());
    };
    if edges[last].to != edges[first].from || cycle.windows(2).any(|w| edges[w[0]].to != edges[w[1]].from) {
        return Err("the edges do not form a cycle".into());
    }
    let path: Vec<&Edge> = cycle.iter().map(|&i| &edges[i]).collect();
    if path.iter().any(|e| e.unnoticed) {
        return Err("the cycle sends on an abandoned channel again and again (§3.7, clause (iii))".into());
    }
    let states: BTreeSet<usize> = path.iter().map(|e| e.from).collect();
    let m = least_ending(&path);
    for r in 0..persistent(nodes, &states, m) {
        let enabled_throughout = states.iter().all(|&u| {
            let f = facts(nodes, u)[r];
            f.running && f.stepping
        });
        if enabled_throughout && !path.iter().any(|e| e.actor == Some(r)) {
            return Err(format!("task {r} stays enabled through the cycle and never acts"));
        }
        let suspended_throughout = states.iter().all(|&u| facts(nodes, u)[r].suspended);
        if suspended_throughout && states.iter().any(|&u| facts(nodes, u)[r].wake) {
            return Err(format!("task {r} stays suspended through the cycle while R-WAKE for it is enabled"));
        }
    }
    Ok(())
}

/// A shortest path of edges from `from` to `to` inside `comp`.
fn path_inside(edges: &[Edge], comp: &BTreeSet<usize>, from: usize, to: usize) -> Option<Vec<usize>> {
    if from == to {
        return Some(Vec::new());
    }
    let mut reached: std::collections::BTreeMap<usize, usize> = std::collections::BTreeMap::new();
    let mut queue = VecDeque::from([from]);
    while let Some(u) = queue.pop_front() {
        for (i, e) in edges.iter().enumerate() {
            if !e.unnoticed
                && e.from == u
                && comp.contains(&e.to)
                && e.to != from
                && !reached.contains_key(&e.to)
            {
                reached.insert(e.to, i);
                if e.to == to {
                    let mut out = vec![i];
                    let mut at = u;
                    while at != from {
                        let back = reached[&at];
                        out.push(back);
                        at = edges[back].from;
                    }
                    out.reverse();
                    return Some(out);
                }
                queue.push_back(e.to);
            }
        }
    }
    None
}

/// A cycle through the fair part `comp` from its state `entry`, as edges, that passes
/// everything an obligation needs: for each number below `m`, an edge where that task acts,
/// or else a state where it is not enabled; a state where it is not suspended, if there is
/// one; and an edge that ends a task numbered `m`, so that the tasks numbered `m` or more do
/// not persist. Checked by [`check_cycle`] before it is returned.
pub fn cycle_through(
    nodes: &Facts,
    edges: &[Edge],
    comp: &BTreeSet<usize>,
    entry: usize,
) -> Result<Vec<usize>, String> {
    let inside: Vec<usize> = (0..edges.len())
        .filter(|&i| !edges[i].unnoticed && comp.contains(&edges[i].from) && comp.contains(&edges[i].to))
        .collect();
    let refs: Vec<&Edge> = inside.iter().map(|&i| &edges[i]).collect();
    let m = least_ending(&refs);
    enum Stop {
        Edge(usize),
        State(usize),
    }
    let mut stops = Vec::new();
    if let Some(&e) = inside.iter().find(|&&i| edges[i].ended == Some(m)) {
        stops.push(Stop::Edge(e));
    }
    for r in 0..persistent(nodes, comp, m) {
        match inside.iter().find(|&&i| edges[i].actor == Some(r)) {
            Some(&e) => stops.push(Stop::Edge(e)),
            None => {
                if let Some(&u) = comp.iter().find(|&&u| {
                    let f = facts(nodes, u)[r];
                    !(f.running && f.stepping)
                }) {
                    stops.push(Stop::State(u));
                }
            }
        }
        if let Some(&u) = comp.iter().find(|&&u| !facts(nodes, u)[r].suspended) {
            stops.push(Stop::State(u));
        }
    }
    if stops.is_empty() {
        stops.push(Stop::Edge(inside[0]));
    }
    let mut cycle = Vec::new();
    let mut at = entry;
    let unreachable = || "a state of the component cannot be reached inside it".to_string();
    for stop in stops {
        match stop {
            Stop::Edge(e) => {
                cycle.extend(path_inside(edges, comp, at, edges[e].from).ok_or_else(unreachable)?);
                cycle.push(e);
                at = edges[e].to;
            }
            Stop::State(u) => {
                cycle.extend(path_inside(edges, comp, at, u).ok_or_else(unreachable)?);
                at = u;
            }
        }
    }
    cycle.extend(path_inside(edges, comp, at, entry).ok_or_else(unreachable)?);
    if cycle.is_empty() {
        // Every stop was the entry itself: go round once by any edge inside.
        let e = inside[0];
        cycle.extend(path_inside(edges, comp, entry, edges[e].from).ok_or_else(unreachable)?);
        cycle.push(e);
        cycle.extend(path_inside(edges, comp, edges[e].to, entry).ok_or_else(unreachable)?);
    }
    check_cycle(nodes, edges, &cycle)
        .map_err(|why| format!("the cycle built through a fair component is not fair: {why}"))?;
    Ok(cycle)
}

#[cfg(test)]
mod tests {
    use super::*;

    const RUN: TaskFacts = TaskFacts { running: true, stepping: true, suspended: false, wake: false };
    const SUSP: TaskFacts = TaskFacts { running: false, stepping: false, suspended: true, wake: false };
    const WOKEN: TaskFacts = TaskFacts { running: false, stepping: false, suspended: true, wake: true };

    fn edge(from: usize, to: usize, actor: usize) -> Edge {
        Edge { from, to, actor: Some(actor), wake: false, ended: None, unnoticed: false }
    }

    fn fair(nodes: &Facts, edges: &[Edge]) -> bool {
        fair_component(nodes, edges).is_some()
    }

    #[test]
    fn a_task_enabled_throughout_must_act() {
        // Two tasks, both running in the one state; only task 0 acts.
        let nodes = vec![Some(vec![RUN, RUN])];
        assert!(!fair(&nodes, &[edge(0, 0, 0)]));
        // Both act: fair. The two loops are two edges, by actor.
        assert!(fair(&nodes, &[edge(0, 0, 0), edge(0, 0, 1)]));
    }

    #[test]
    fn a_task_not_enabled_somewhere_owes_nothing() {
        // Task 1 runs in state 0 and waits on the environment in state 1 (no step of its own).
        let idle = TaskFacts { running: true, stepping: false, suspended: false, wake: false };
        let nodes = vec![Some(vec![RUN, RUN]), Some(vec![RUN, idle])];
        assert!(fair(&nodes, &[edge(0, 1, 0), edge(1, 0, 0)]));
    }

    #[test]
    fn a_task_woken_infinitely_often_must_be_woken() {
        // Task 1 is suspended throughout; R-WAKE for it is enabled in state 1 and never taken.
        let nodes = vec![Some(vec![RUN, SUSP]), Some(vec![RUN, WOKEN])];
        assert!(!fair(&nodes, &[edge(0, 1, 0), edge(1, 0, 0)]));
        // A loop at state 0 alone avoids the state where the wake is enabled: fair.
        let found = fair_component(&nodes, &[edge(0, 1, 0), edge(1, 0, 0), edge(0, 0, 0)]).unwrap();
        assert_eq!(found, BTreeSet::from([0]));
        // A task that is woken somewhere (it runs in some state) satisfies (ii).
        let nodes = vec![Some(vec![RUN, SUSP]), Some(vec![RUN, WOKEN]), Some(vec![RUN, RUN])];
        let woken = Edge { from: 1, to: 2, actor: Some(1), wake: true, ended: None, unnoticed: false };
        assert!(fair(&nodes, &[edge(0, 1, 0), woken, edge(2, 0, 1)]));
    }

    #[test]
    fn tasks_at_or_above_the_least_ending_owe_nothing() {
        // Task 0 runs throughout and acts; task 1 runs throughout and never acts, but the
        // task numbered 1 ends in every round (a handler), so no task stays at 1.
        let nodes = vec![Some(vec![RUN, RUN]), Some(vec![RUN])];
        let ends = Edge { from: 0, to: 1, actor: Some(0), wake: false, ended: Some(1), unnoticed: false };
        assert!(fair(&nodes, &[ends, edge(1, 0, 0)]));
        // An older task (0) enabled and idle below the ending one: no fair run.
        let nodes = vec![Some(vec![RUN, RUN, RUN]), Some(vec![RUN, RUN])];
        let ends = Edge { from: 0, to: 1, actor: Some(1), wake: false, ended: Some(2), unnoticed: false };
        assert!(!fair(&nodes, &[ends, edge(1, 0, 1)]));
    }

    #[test]
    fn a_refinement_computes_m_again_and_new_obligations_follow() {
        // Task 0 runs and acts. Task 1 is suspended throughout, with a wake enabled in
        // state 2 only. Task 2 runs throughout and never acts. On the way into state 2 a
        // task is created (number 3), and on the way out the task numbered 2 ends, so the
        // new one moves down to 2: in the whole component m = 2, and number 2 owes nothing.
        // Leaving out state 2 for (ii) leaves the loop at 0 and 1, where no task ends: m is
        // infinite there, task 2 persists, and it is enabled and idle: no fair run.
        let three = |t1| Some(vec![RUN, t1, RUN]);
        let nodes = vec![three(SUSP), three(SUSP), Some(vec![RUN, WOKEN, RUN, RUN])];
        let edges = [
            edge(0, 1, 0),
            edge(1, 0, 0),
            edge(1, 2, 0),
            Edge { from: 2, to: 0, actor: Some(0), wake: false, ended: Some(2), unnoticed: false },
        ];
        assert!(!fair(&nodes, &edges));
        // Without the refinement's recomputation, the old m (2) would let task 2 off.
        let comps = components(&edges, &BTreeSet::from([0, 1, 2]));
        assert_eq!(comps, vec![BTreeSet::from([0, 1, 2])]);
        // If task 2 acts in the small loop, the smaller part is fair.
        let mut acting = edges.to_vec();
        acting.push(edge(1, 1, 2));
        assert_eq!(fair_component(&nodes, &acting), Some(BTreeSet::from([0, 1])));
    }

    #[test]
    fn the_cycle_reported_passes_what_the_obligations_need() {
        // Two states; task 1 acts only on the edge 1 → 0. A cycle round state 0 alone would
        // leave it idle; the cycle built must pass that edge.
        let nodes = vec![Some(vec![RUN, RUN]), Some(vec![RUN, RUN])];
        let edges = [edge(0, 0, 0), edge(0, 1, 0), edge(1, 0, 1)];
        let comp = fair_component(&nodes, &edges).unwrap();
        let cycle = cycle_through(&nodes, &edges, &comp, 0).unwrap();
        assert!(cycle.contains(&2), "{cycle:?}");
        assert!(check_cycle(&nodes, &edges, &cycle).is_ok());
        assert!(check_cycle(&nodes, &edges, &[0]).is_err());
    }

    #[test]
    fn components_ignore_states_without_a_cycle() {
        let edges = [edge(0, 1, 0), edge(1, 2, 0), edge(2, 1, 0)];
        let comps = components(&edges, &BTreeSet::from([0, 1, 2]));
        assert_eq!(comps, vec![BTreeSet::from([1, 2])]);
    }
}
