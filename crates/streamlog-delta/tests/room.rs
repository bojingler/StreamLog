//! The room an evaluation takes on its device, counted in elements by a device that knows which
//! of its buffers are alive. The rows of an evaluation are checked elsewhere; this is what no
//! row shows: that a relation goes when nobody reads it any more, and that a step gives back
//! what it has read before it makes the next buffer.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering::SeqCst};
use streamlog_core::{Symbol, Table, Term};
use streamlog_delta::conformance::constant;
use streamlog_delta::datalog::{Atom, Dense, Rule, Rules, Slot, evaluate, evaluate_from};
use streamlog_delta::{Cpu, Device};

type Res<T> = Result<T, String>;

/// The elements in buffers that are alive, and the most there ever were; the most rows that were taken from a table at one time; and how often
/// something was computed.
#[derive(Default)]
struct Room {
    now: AtomicUsize,
    most: AtomicUsize,
    taken: AtomicUsize,
    computed: AtomicUsize,
}

struct Counted {
    data: Vec<u32>,
    room: Arc<Room>,
}

impl Drop for Counted {
    fn drop(&mut self) {
        self.room.now.fetch_sub(self.data.len(), SeqCst);
    }
}

#[derive(Default)]
struct Counting(Arc<Room>);

impl Counting {
    fn hold(&self, data: Vec<u32>) -> Counted {
        let now = self.0.now.fetch_add(data.len(), SeqCst) + data.len();
        self.0.most.fetch_max(now, SeqCst);
        Counted { data, room: self.0.clone() }
    }
}

impl Device for Counting {
    type Buffer = Counted;
    fn name(&self) -> &str {
        "counting"
    }
    fn upload(&self, data: &[u32]) -> Res<Counted> {
        Ok(self.hold(data.to_vec()))
    }
    fn download(&self, buffer: &Counted, len: usize) -> Res<Vec<u32>> {
        Cpu.download(&buffer.data, len)
    }
    fn assemble(&self, parts: &[(&Counted, usize, usize)]) -> Res<Counted> {
        let parts: Vec<_> = parts.iter().map(|(b, at, len)| (&b.data, *at, *len)).collect();
        Ok(self.hold(Cpu.assemble(&parts)?))
    }
    fn matches(&self, store: &Counted, plan: &Counted, pairs: usize) -> Res<Counted> {
        Ok(self.hold(Cpu.matches(&store.data, &plan.data, pairs)?))
    }
    fn scan(&self, x: &Counted, n: usize) -> Res<(Counted, usize)> {
        let (sums, total) = Cpu.scan(&x.data, n)?;
        Ok((self.hold(sums), total))
    }
    fn compact(&self, flags: &Counted, positions: &Counted, n: usize, total: usize) -> Res<Counted> {
        Ok(self.hold(Cpu.compact(&flags.data, &positions.data, n, total)?))
    }
    fn project(
        &self,
        store: &Counted,
        plan: &Counted,
        pairs: &Counted,
        found: usize,
        width: usize,
    ) -> Res<Counted> {
        Ok(self.hold(Cpu.project(&store.data, &plan.data, &pairs.data, found, width)?))
    }
    fn gather(&self, table: &Counted, rows: usize, cols: usize, index: &Counted, m: usize) -> Res<Counted> {
        self.0.taken.fetch_max(m, SeqCst);
        Ok(self.hold(Cpu.gather(&table.data, rows, cols, &index.data, m)?))
    }
    fn sort(&self, table: &Counted, rows: usize, cols: usize) -> Res<Counted> {
        Ok(self.hold(Cpu.sort(&table.data, rows, cols)?))
    }
    fn unique(&self, table: &Counted, rows: usize, cols: usize) -> Res<Counted> {
        Ok(self.hold(Cpu.unique(&table.data, rows, cols)?))
    }
    fn join(
        &self,
        a: &Counted,
        n: usize,
        b: &Counted,
        m: usize,
        cols: usize,
    ) -> Res<(Counted, Counted, usize)> {
        let (left, right, total) = Cpu.join(&a.data, n, &b.data, m, cols)?;
        Ok((self.hold(left), self.hold(right), total))
    }
    fn difference(&self, a: &Counted, n: usize, b: &Counted, m: usize, cols: usize) -> Res<Counted> {
        Ok(self.hold(Cpu.difference(&a.data, n, &b.data, m, cols)?))
    }
    fn merge(&self, a: &Counted, n: usize, b: &Counted, m: usize, cols: usize) -> Res<Counted> {
        Ok(self.hold(Cpu.merge(&a.data, n, &b.data, m, cols)?))
    }
    fn filter(&self, table: &Counted, rows: usize, cols: usize, tests: &[u32]) -> Res<Counted> {
        Ok(self.hold(Cpu.filter(&table.data, rows, cols, tests)?))
    }
    fn reduce(
        &self,
        table: &Counted,
        rows: usize,
        cols: usize,
        keys: usize,
        op: u32,
        value: usize,
    ) -> Res<(Counted, usize)> {
        let (out, groups) = Cpu.reduce(&table.data, rows, cols, keys, op, value)?;
        Ok((self.hold(out), groups))
    }
    fn arith(
        &self,
        table: &Counted,
        rows: usize,
        cols: usize,
        op: u32,
        operands: &[u32],
    ) -> Res<(Counted, Counted)> {
        self.0.computed.fetch_add(1, SeqCst);
        let (out, flags) = Cpu.arith(&table.data, rows, cols, op, operands)?;
        Ok((self.hold(out), self.hold(flags)))
    }
    fn product(&self, a: &Counted, b: &Counted, n: usize) -> Res<Counted> {
        Ok(self.hold(Cpu.product(&a.data, &b.data, n)?))
    }
}

fn atom(pred: &str, vars: &[usize]) -> Atom {
    let args = vars.iter().map(|v| Slot::Var(*v)).collect();
    Atom { pred: Symbol::new(pred), args, negated: false, aggregate: None }
}

type Pairs = Vec<Vec<Term>>;

/// Rules over binary relations: the tables of pairs, and those that the rules define.
fn rules(tables: &[(&str, &Pairs)], rules: Vec<Rule>) -> Rules {
    let tables: BTreeMap<_, _> =
        tables.iter().map(|(t, pairs)| (Symbol::new(t), Table::from((*pairs).clone()).into())).collect();
    let preds = tables.keys().cloned().chain(rules.iter().map(|r| r.head.pred.clone()));
    let arity = preds.map(|p| (p, 2)).collect();
    Rules { tables, arity, rules, dense: Dense::Never, ..Rules::default() }
}

/// Evaluates the rules for one predicate: its rows, and the most elements alive at a time. When
/// what was asked for is dropped, nothing is left on the device.
fn most(rules: &Rules, asked: &str) -> (usize, usize) {
    let device = Counting::default();
    let mut kept = None;
    let asked = BTreeSet::from([Symbol::new(asked)]);
    evaluate_from(&device, rules, &BTreeMap::new(), &asked, &mut |_, columns| kept = Some(columns)).unwrap();
    let kept = kept.expect("the relation asked for");
    let (rows, size) = (kept.rows(), kept.size());
    assert_eq!(device.0.now.load(SeqCst), size, "more than the relation asked for is still on the device");
    drop(kept);
    assert_eq!(device.0.now.load(SeqCst), 0);
    (rows, device.0.most.load(SeqCst))
}

const N: usize = 500;

/// `p1` turns the pairs of `t` round, `p2` those of `p1`, and so on. However long the chain is,
/// there is the relation that is read, and the one that is made.
#[test]
fn a_relation_goes_when_nobody_reads_it_any_more() {
    let chain = |length: usize| {
        let pairs = (0..N).map(|i| vec![constant(i), constant((7 * i + 1) % N)]).collect();
        let name = |i: usize| if i == 0 { "t".to_string() } else { format!("p{i}") };
        let turn = |i: usize| Rule { head: atom(&name(i), &[0, 1]), body: vec![atom(&name(i - 1), &[1, 0])] };
        most(&rules(&[("t", &pairs)], (1..=length).map(turn).collect()), &name(length))
    };
    let (short, long) = (chain(3), chain(12));
    assert_eq!((short.0, long.0), (N, N));
    assert_eq!(short.1, long.1, "a longer chain takes more room");
}

/// One round of a join and what follows it, for a relation far larger than what it is made of:
/// `p(X, Z) :- t(X, Y), t(Z, Y)` for pairs that all have the same `Y`. The most there is at a
/// time is seven columns of its length: while its rows are sorted, the three columns as they
/// were joined (with the zeros), the order of the rows, and the three columns in that order.
#[test]
fn a_step_gives_back_what_it_has_read() {
    let side = 60;
    let pairs = (0..side).map(|i| vec![constant(i), constant(side)]).collect();
    let join = Rule { head: atom("p", &[0, 2]), body: vec![atom("t", &[0, 1]), atom("t", &[2, 1])] };
    let (rows, most) = most(&rules(&[("t", &pairs)], vec![join]), "p");
    assert_eq!(rows, side * side);
    let columns = most as f64 / rows as f64;
    assert!(columns < 7.5, "{columns:.2} columns of the length of the relation at a time");
}

/// Rounds that each add as many rows: from each of many constants a walk of `steps` steps
/// begins, `p(X, Y) :- t(X, Y)` and `p(X, Z) :- p(X, Y), step(Y, Z)`. The most there is at a
/// time is, while the last rows are merged with those before them, the one, the other and both
/// in one, six columns of the length of `p`, and `t`, three of a fifth of it: not also the rows
/// of the round before, which the rules have read, as many as `t`.
#[test]
fn a_round_gives_back_what_the_last_one_added() {
    let steps = 5;
    let start = (0..N).map(|i| vec![constant(steps + i), constant(0)]).collect();
    let step = (1..steps).map(|k| vec![constant(k - 1), constant(k)]).collect();
    let first = Rule { head: atom("p", &[0, 1]), body: vec![atom("t", &[0, 1])] };
    let next = Rule { head: atom("p", &[0, 2]), body: vec![atom("p", &[0, 1]), atom("step", &[1, 2])] };
    let (rows, most) = most(&rules(&[("t", &start), ("step", &step)], vec![first, next]), "p");
    assert_eq!(rows, steps * N);
    let columns = most as f64 / rows as f64;
    assert!(columns < 6.9, "{columns:.2} columns of the length of the relation at a time");
}

/// An evaluation gives back the rows of what is wanted, and computes the rest for it.
#[test]
fn only_what_is_wanted_is_given_back() {
    let pairs = (0..9).map(|i| vec![constant(i), constant(i + 1)]).collect();
    let turn = |p: &str, q: &str| Rule { head: atom(p, &[0, 1]), body: vec![atom(q, &[1, 0])] };
    let all = rules(&[("t", &pairs)], vec![turn("p", "t"), turn("q", "p"), turn("r", "q")]);
    let whole = evaluate(&Cpu, &all).unwrap();
    assert_eq!(whole.ext.len(), 3);
    for wanted in [vec![], vec!["q"], vec!["p", "r"]] {
        let wanted: BTreeSet<Symbol> = wanted.into_iter().map(Symbol::new).collect();
        let device = Counting::default();
        let part = evaluate(&device, &Rules { wanted: Some(wanted.clone()), ..all.clone() }).unwrap();
        let expected: BTreeMap<_, _> = whole
            .ext
            .iter()
            .filter(|(p, _)| wanted.contains(*p))
            .map(|(p, r)| (p.clone(), r.clone()))
            .collect();
        assert_eq!(part.ext, expected);
        assert_eq!((part.rounds, part.inferences), (whole.rounds, whole.inferences));
        assert_eq!(device.0.now.load(SeqCst), 0);
    }
}

/// Groups of constants that have `often` others in common: who shares one with whom, which is found once for each of them, and a rule that leads back and finds nothing new.
/// Only a sample computes anything here. It is taken in the second round, before any time was measured, so what follows from it is the same on every run.
#[test]
fn a_join_that_derives_most_rows_often_is_not_made() {
    let size = 100;
    // The joins are left if more than one and a half pairs lead to a new row: for the way row by row, or by indices, which a third column asks for.
    for (often, third, left) in
        [(1, false, false), (2, false, true), (4, false, true), (1, true, false), (2, true, true)]
    {
        // 240,000 pairs each time: enough to ask, and less than eight for each row that is read, from where on nobody asks.
        let groups = 24 / often;
        let of = |pred: &str, vars: [usize; 2]| match third {
            true => atom(pred, &[vars[0], vars[1], 9]),
            false => atom(pred, &vars),
        };
        let row = |a: usize, b: usize| {
            let pair = [constant(a), constant(b)];
            pair.into_iter().chain(third.then(|| constant(0))).collect::<Vec<Term>>()
        };
        let shared = |group: usize, k: usize| groups * size + often * group + k;
        let members = (0..groups * size).map(|x| (x, x / size));
        let has = members.flat_map(|(x, group)| (0..often).map(move |k| row(x, shared(group, k)))).collect();
        let nowhere = (0..60_000).map(|k| row(10_000 + k, 0));
        let back = [row(0, shared(0, 0))].into_iter().chain(nowhere).collect();
        let rule = |head: Atom, body: Vec<Atom>| Rule { head, body };
        let mut all = rules(
            &[("t", &has), ("back", &back)],
            vec![
                rule(of("p", [0, 1]), vec![of("t", [0, 1])]),
                rule(of("p", [0, 2]), vec![of("q", [0, 1]), of("back", [1, 2])]),
                rule(of("q", [0, 2]), vec![of("p", [0, 1]), of("t", [2, 1])]),
            ],
        );
        all.dense = Dense::Auto;
        all.arity.values_mut().for_each(|arity| *arity += usize::from(third));
        let device = Counting::default();
        let found = evaluate(&device, &all).unwrap();
        let what = format!("{often} times, {third}");
        let rows = found.rows();
        let (p, q) = (&rows[&Symbol::new("p")], &rows[&Symbol::new("q")]);
        assert_eq!((p.len(), q.len()), (groups * size * often, groups * size * size), "{what}");
        let component =
            found.components.iter().find(|component| component.preds.len() == 2).expect("p and q");
        let pairs = often * groups * size * size;
        assert_eq!(component.rounds[1].inferences, pairs as u64, "{what}");
        let (taken, computed) = (device.0.taken.load(SeqCst), device.0.computed.load(SeqCst));
        assert!(computed > 0, "{what}: no sample");
        assert_eq!(taken < pairs, left, "{what}: {taken} rows at one time");
        if left {
            assert_eq!((component.by_rows, component.by_index), (!third, third), "{what}");
        }
    }
}
