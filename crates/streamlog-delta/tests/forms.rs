//! Relations that follow their facts (`streamlog_delta::live`), for rules of any form: not from templates, as in `live.rs`, but made
//! atom by atom, with whatever the language allows at each place. What fails is made smaller before it is shown.

use std::collections::{BTreeMap, BTreeSet};
use std::panic::{AssertUnwindSafe, catch_unwind};
use streamlog_core::{Symbol, Term};
use streamlog_delta::conformance::Rng;
use streamlog_delta::datalog::{Aggregate, Atom, Rule, Rules, Slot, naive, strata};
use streamlog_delta::device::{COUNT, GREATEST, LEAST, SUM};
use streamlog_delta::live::{Change, Live};
use streamlog_delta::{Arg, Request, tuple_cmp};

type Table = Vec<Vec<Term>>;
type Tables = BTreeMap<Symbol, Table>;

/// Rules, and the tables one after the other.
#[derive(Clone)]
struct Case {
    rules: Rules,
    states: Vec<Tables>,
}

fn sym(p: &str) -> Symbol {
    Symbol::new(p)
}

fn sorted(rows: impl IntoIterator<Item = Vec<Term>>) -> Table {
    let mut rows: Table = rows.into_iter().collect();
    rows.sort_by(|a, b| tuple_cmp(a, b));
    rows.dedup();
    rows
}

/// The body of a rule while it is made: which variables have a value.
struct Making<'r> {
    rng: &'r mut Rng,
    constants: &'r [Term],
    variables: usize,
    bound: BTreeSet<usize>,
    /// Variables that no further atom may have.
    barred: BTreeSet<usize>,
    body: Vec<Atom>,
}

impl Making<'_> {
    fn constant(&mut self) -> Slot {
        Slot::Const(self.constants[self.rng.below(self.constants.len())].clone())
    }

    fn any(&mut self) -> Slot {
        if self.rng.below(8) == 0 {
            return self.constant();
        }
        let free: Vec<usize> = (0..self.variables).filter(|v| !self.barred.contains(v)).collect();
        if free.is_empty() { self.constant() } else { Slot::Var(free[self.rng.below(free.len())]) }
    }

    fn known(&mut self) -> Slot {
        let known: Vec<usize> = self.bound.iter().copied().filter(|v| !self.barred.contains(v)).collect();
        if known.is_empty() || self.rng.below(7) == 0 {
            return self.constant();
        }
        Slot::Var(known[self.rng.below(known.len())])
    }

    fn fresh(&mut self) -> usize {
        self.variables += 1;
        self.variables - 1
    }

    fn reads(&mut self, p: &Symbol, arity: usize) {
        let args: Vec<Slot> = (0..arity).map(|_| self.any()).collect();
        self.bound.extend(args.iter().filter_map(|s| if let Slot::Var(v) = s { Some(*v) } else { None }));
        self.body.push(Atom::new(p, args));
    }

    fn not(&mut self, p: &Symbol, arity: usize) {
        let args = (0..arity).map(|_| self.known()).collect();
        self.body.push(Atom { negated: true, ..Atom::new(p, args) });
    }

    fn test(&mut self) {
        let test = ["ord::lt", "ord::le", "ord::eq", "ord::ne"][self.rng.below(4)];
        let args = vec![self.known(), self.known()];
        self.body.push(Atom::new(&sym(test), args));
    }

    /// A value goes to a new variable, to one that has a value, or to a constant.
    fn result(&mut self) -> Slot {
        match self.rng.below(6) {
            0 => self.constant(),
            1 | 2 => self.known(),
            _ => Slot::Var(self.fresh()),
        }
    }

    fn compute(&mut self) {
        let op = ["add", "sub", "mul", "div", "mod"][self.rng.below(5)];
        let args = vec![self.known(), self.known(), self.result()];
        if let Slot::Var(v) = args[2] {
            self.bound.insert(v);
        }
        self.body.push(Atom::new(&sym(&format!("int::{op}")), args));
    }

    fn aggregate(&mut self, p: &Symbol, arity: usize) {
        let mut tuple: Vec<usize> = Vec::new();
        let mut args = Vec::new();
        for _ in 0..arity {
            args.push(match self.rng.below(5) {
                0 | 1 => self.known(),
                2 if !tuple.is_empty() => Slot::Var(tuple[self.rng.below(tuple.len())]),
                _ => {
                    tuple.push(self.fresh());
                    Slot::Var(self.variables - 1)
                }
            });
        }
        if self.rng.below(2) == 0 {
            tuple.reverse();
        }
        let op = if tuple.is_empty() { COUNT } else { [COUNT, SUM, LEAST, GREATEST][self.rng.below(4)] };
        // Now and then one of the group.
        let group: Vec<Slot> =
            args.iter().filter(|s| matches!(s, Slot::Var(v) if !tuple.contains(v))).cloned().collect();
        let result = if !group.is_empty() && self.rng.below(8) == 0 && std::env::var("NO_GROUP").is_err() {
            group[0].clone()
        } else {
            loop {
                let result = self.result();
                if !(std::env::var("NO_GROUP").is_ok() && group.contains(&result)) {
                    break result;
                }
            }
        };
        if let Slot::Var(v) = result {
            self.bound.insert(v);
        }
        self.barred.extend(tuple.iter().copied());
        let aggregate = Some(Aggregate { op, result, tuple });
        self.body.push(Atom { aggregate, ..Atom::new(p, args) });
    }
}

/// Whether there are more constants, and more recursions with few other atoms: then the keys of a closure are many.
fn large() -> bool {
    std::env::var("LARGE").is_ok()
}

fn program(rng: &mut Rng, constants: &[Term]) -> (Rules, Vec<(Symbol, usize)>) {
    let mut rules = Rules::default();
    let wide = !large() && rng.below(12) == 0;
    let arity = |rng: &mut Rng, table: bool| match rng.below(20) {
        0 => 0,
        1..=4 => 1,
        5..=6 => 3,
        7 if wide => 7 + rng.below(7),
        _ if table && wide && rng.below(3) == 0 => 9 + rng.below(5),
        _ => 2,
    };
    let tables: Vec<(Symbol, usize)> =
        (0..2 + rng.below(3)).map(|i| (sym(&format!("t{i}")), arity(rng, true))).collect();
    let derived: Vec<(Symbol, usize)> =
        (0..2 + rng.below(5)).map(|i| (sym(&format!("d{i}")), arity(rng, false))).collect();
    let all: Vec<(Symbol, usize)> = tables.iter().chain(&derived).cloned().collect();
    rules.arity = all.iter().cloned().collect();
    for (i, (p, columns)) in derived.iter().enumerate() {
        let below = tables.len() + i;
        let creates = rng.below(2) == 0;
        let closure = *columns == 2 && (large() || rng.below(3) == 0);
        for r in 0..1 + rng.below(3) {
            let mut making = Making {
                variables: 1 + rng.below(4),
                rng: &mut *rng,
                constants,
                bound: BTreeSet::new(),
                barred: BTreeSet::new(),
                body: Vec::new(),
            };
            // Of the predicates the tables and those before this one; now and then itself or a later one.
            let some = |rng: &mut Rng, positive: bool| -> (Symbol, usize) {
                let most = if !creates && positive && rng.below(5) == 0 {
                    (below + 2).min(all.len())
                } else {
                    below
                };
                all[rng.below(most)].clone()
            };
            let recursive = closure && r > 0;
            let (x, y, z) = (20, 21, 22);
            let kept = making.rng.below(2);
            let pair = |a: usize, b: usize| {
                let mut args = vec![Slot::Var(a), Slot::Var(b)];
                if kept == 1 {
                    args.reverse();
                }
                args
            };
            let call = Atom::new(p, pair(x, y));
            if recursive {
                making.variables = 23;
                making.barred.extend(0..20);
                making.barred.insert(x);
                making.bound.insert(y);
                let (q, _) = &all[making.rng.below(below)];
                if rules.arity[q] == 2 {
                    let args = if making.rng.below(2) == 0 {
                        vec![Slot::Var(y), Slot::Var(z)]
                    } else {
                        vec![Slot::Var(z), Slot::Var(y)]
                    };
                    making.body.push(Atom::new(q, args));
                    making.bound.insert(z);
                }
            }
            let most = if large() { [2, 3] } else { [3, 5] };
            for _ in 0..making.rng.below(most[usize::from(!recursive)]) {
                match making.rng.below(if creates && !recursive { 12 } else { 8 }) {
                    0 => making.test(),
                    1 | 2 => {
                        let (q, n) = some(making.rng, false);
                        making.not(&q, n);
                    }
                    8 | 9 => making.compute(),
                    10 | 11 => {
                        let (q, n) = some(making.rng, false);
                        making.aggregate(&q, n);
                    }
                    _ => {
                        let (q, n) = some(making.rng, true);
                        making.reads(&q, n);
                    }
                }
            }
            let head = if recursive {
                let at = making.rng.below(making.body.len() + 1);
                let at = if making.rng.below(2) == 0 { 0 } else { at };
                making.body.insert(at, call);
                Atom::new(p, pair(x, z))
            } else {
                Atom::new(p, (0..*columns).map(|_| making.known()).collect())
            };
            let body = making.body;
            rules.rules.push(Rule { head, body });
        }
    }
    (rules, tables)
}

/// Whether the language has these rules: they are stratified, and no recursion creates values.
fn allowed(rules: &Rules) -> bool {
    if rules.check().is_err() || strata(rules).is_err() {
        return false;
    }
    let mut leads: BTreeMap<&Symbol, BTreeSet<&Symbol>> = BTreeMap::new();
    for rule in &rules.rules {
        leads.entry(&rule.head.pred).or_default().extend(rule.body.iter().map(|a| &a.pred));
    }
    let recurs = |p: &Symbol| {
        let (mut seen, mut todo) = (BTreeSet::new(), vec![p]);
        while let Some(q) = todo.pop() {
            for r in leads.get(q).into_iter().flatten() {
                if *r == p {
                    return true;
                }
                if seen.insert(*r) {
                    todo.push(r);
                }
            }
        }
        false
    };
    rules.rules.iter().all(|rule| {
        let creates = |a: &Atom| a.aggregate.is_some() || a.pred.as_str().starts_with("int::");
        !rule.body.iter().any(creates) || !recurs(&rule.head.pred)
    })
}

fn case(rng: &mut Rng) -> Option<Case> {
    let n = if large() { 10 + rng.below(16) } else { 2 + rng.below(4) };
    let mut constants: Vec<Term> = (0..n as i64).map(|i| Term::int(i - 1)).collect();
    if rng.below(5) == 0 {
        constants.extend([(1_i64 << 31) - 1, -(1 << 31), 1 << 40].map(Term::int));
    }
    let (rules, tables) = program(rng, &constants);
    if !allowed(&rules) {
        return None;
    }
    let row = |rng: &mut Rng, columns: usize| -> Vec<Term> {
        // Wide rows differ in few columns, or none would ever fit another.
        (0..columns)
            .map(|j| {
                if columns > 4 && j % 4 != 0 {
                    constants[j % 2].clone()
                } else {
                    constants[rng.below(constants.len())].clone()
                }
            })
            .collect()
    };
    let mut state: Tables = BTreeMap::new();
    for (p, columns) in &tables {
        let most = if *columns < 2 { n } else { 2 * n };
        state.insert(p.clone(), sorted((0..rng.below(most + 1)).map(|_| row(rng, *columns))));
    }
    let mut states = vec![state.clone()];
    for _ in 0..10 {
        for (p, columns) in &tables {
            let rows = state.get_mut(p).unwrap();
            if rng.below(if large() { 60 } else { 12 }) == 0 {
                rows.clear();
            }
            for _ in 0..[0, 0, 1, 1, 2, 5][rng.below(6)] {
                let row = if !rows.is_empty() && rng.below(3) == 0 {
                    rows[rng.below(rows.len())].clone()
                } else {
                    row(rng, *columns)
                };
                match rows.iter().position(|r| *r == row) {
                    Some(at) => drop(rows.remove(at)),
                    None => rows.push(row),
                }
            }
            *rows = sorted(std::mem::take(rows));
        }
        states.push(state.clone());
    }
    Some(Case { rules, states })
}

fn all(live: &mut Live, p: &Symbol, columns: usize) -> Table {
    let every = || 0..columns;
    let request = Request {
        pred: p.clone(),
        args: every().map(Arg::Var).collect(),
        project: every().collect(),
        template: None,
    };
    live.answer(p, &request).rows()
}

fn at(rules: &Rules, state: &Tables) -> Rules {
    let mut rules = rules.clone();
    rules.tables =
        state.iter().map(|(p, rows)| (p.clone(), streamlog_core::Table::from(rows.clone()).into())).collect();
    rules
}

/// Of all rows some: with constants, repeated variables, projected.
fn requests(p: &Symbol, columns: usize, rows: &Table, seed: u64) -> Vec<Request> {
    let rng = &mut Rng::new(seed);
    (0..3)
        .map(|_| {
            let mut args: Vec<Arg> = Vec::new();
            for j in 0..columns {
                let some =
                    if rows.is_empty() { Term::int(1) } else { rows[rng.below(rows.len())][j].clone() };
                let first: Vec<usize> = (0..j).filter(|k| args[*k] == Arg::Var(*k)).collect();
                args.push(match rng.below(6) {
                    0 | 1 => Arg::Const(some),
                    2 if !first.is_empty() => Arg::Var(first[rng.below(first.len())]),
                    3 if rng.below(10) == 0 => Arg::Void,
                    _ => Arg::Var(j),
                });
            }
            let project = (0..columns).filter(|j| args[*j] == Arg::Var(*j) && rng.below(3) > 0).collect();
            Request { pred: p.clone(), args, project, template: None }
        })
        .collect()
}

/// What goes wrong, if something does. `seen` counts the rows, the closures and the programs that are not taken.
fn wrong(case: &Case, seen: &mut [u64; 3]) -> Option<String> {
    let run = |seen: &mut [u64; 3]| -> Option<String> {
        let mut live = match Live::new(&at(&case.rules, &case.states[0]), u64::MAX) {
            Some(live) => live.expect("no limit"),
            None => {
                // An aggregate beside another atom on its relation.
                let twice = |rule: &Rule| {
                    let of = |a: &Atom| rule.body.iter().filter(|b| b.pred == a.pred).count() > 1;
                    rule.body.iter().any(|a| a.aggregate.is_some() && of(a))
                };
                seen[2] += 1;
                return (!case.rules.rules.iter().any(twice)).then(|| "not taken".into());
            }
        };
        seen[1] += u64::from(live.closures() > 0);
        for (step, state) in case.states.iter().enumerate() {
            if step > 0 {
                let mut changes = Vec::new();
                for (table, new) in state {
                    let old = &case.states[step - 1][table];
                    let gone = old.iter().filter(|row| !new.contains(row)).cloned().collect();
                    let come = new.iter().filter(|row| !old.contains(row)).cloned().collect();
                    changes.push(Change { table: table.clone(), gone, come });
                }
                live.change(&changes, u64::MAX).expect("no limit");
            }
            let expected = naive(&at(&case.rules, state)).expect("the definition");
            for (p, rows) in &expected {
                let found = all(&mut live, p, case.rules.arity[p]);
                if found != *rows || live.count_of(p) != rows.len() {
                    return Some(format!("`{p}` at step {step}: {found:?}\n   and not {rows:?}"));
                }
                seen[0] += rows.len() as u64;
                for request in requests(p, case.rules.arity[p], rows, step as u64) {
                    let found = live.answer(p, &request).rows();
                    let right = streamlog_delta::answer(&request, rows).rows();
                    if found != right {
                        return Some(format!("{request:?} at step {step}: {found:?}\n   and not {right:?}"));
                    }
                }
            }
        }
        None
    };
    catch_unwind(AssertUnwindSafe(|| run(seen))).unwrap_or_else(|e| {
        let text =
            e.downcast_ref::<String>().cloned().or_else(|| e.downcast_ref::<&str>().map(|s| s.to_string()));
        Some(format!("a panic: {}", text.unwrap_or_default()))
    })
}

/// The case with whatever can go left out.
fn smaller(mut case: Case) -> Case {
    loop {
        let mut tries: Vec<Case> = Vec::new();
        for i in 0..case.states.len() {
            if case.states.len() > 1 {
                let mut less = case.clone();
                less.states.remove(i);
                tries.push(less);
            }
        }
        for i in 0..case.rules.rules.len() {
            let mut less = case.clone();
            less.rules.rules.remove(i);
            tries.push(less);
            for j in 0..case.rules.rules[i].body.len() {
                let mut less = case.clone();
                less.rules.rules[i].body.remove(j);
                tries.push(less);
            }
        }
        for table in case.states[0].keys() {
            let rows: BTreeSet<String> =
                case.states.iter().flat_map(|s| &s[table]).map(|r| format!("{r:?}")).collect();
            for row in rows {
                let mut less = case.clone();
                less.states
                    .iter_mut()
                    .for_each(|s| s.get_mut(table).unwrap().retain(|r| format!("{r:?}") != row));
                tries.push(less);
            }
        }
        match tries.into_iter().find(|less| allowed(&less.rules) && wrong(less, &mut [0; 3]).is_some()) {
            Some(less) => case = less,
            None => return case,
        }
    }
}

fn shown(case: &Case) -> String {
    let slot = |s: &Slot| match s {
        Slot::Var(v) => format!("V{v}"),
        Slot::Const(c) => format!("{c}"),
    };
    let atom = |a: &Atom| {
        let args: Vec<String> = a.args.iter().map(slot).collect();
        let text = format!("{}({})", a.pred, args.join(", "));
        match &a.aggregate {
            Some(g) => format!(
                "{} = {}{{{:?} | {text}}}",
                slot(&g.result),
                ["count", "sum", "least", "greatest"]
                    [[COUNT, SUM, LEAST, GREATEST].iter().position(|o| *o == g.op).unwrap()],
                g.tuple
            ),
            None if a.negated => format!("not {text}"),
            None => text,
        }
    };
    let mut out = String::new();
    for rule in &case.rules.rules {
        let body: Vec<String> = rule.body.iter().map(atom).collect();
        out += &format!("{} :- {}.\n", atom(&rule.head), body.join(", "));
    }
    for (i, state) in case.states.iter().enumerate() {
        let rows: Vec<String> = state
            .iter()
            .filter(|(_, rows)| !rows.is_empty())
            .map(|(p, rows)| {
                format!(
                    "{p} = {:?}",
                    rows.iter()
                        .map(|r| r.iter().map(|c| c.to_string()).collect::<Vec<_>>().join(" "))
                        .collect::<Vec<_>>()
                )
            })
            .collect();
        out += &format!("{i}: {}\n", rows.join("; "));
    }
    out
}

fn many(programs: usize, seed: u64) -> (Vec<String>, [u64; 4]) {
    let rng = &mut Rng::new(seed);
    let (mut found, mut seen, mut made) = (Vec::new(), [0; 3], 0);
    while made < programs {
        let Some(case) = case(rng) else { continue };
        made += 1;
        if wrong(&case, &mut seen).is_some() {
            let less = smaller(case);
            let what = wrong(&less, &mut [0; 3]).unwrap();
            found.push(format!("seed {seed}, program {made}:\n{}{what}", shown(&less)));
            if found.len() == 6 {
                break;
            }
        }
    }
    (found, [made as u64, seen[0], seen[1], seen[2]])
}

/// `STREAMLOG_DEVICE_RUNS` times ten programs from each of four seeds, each with ten changes.
#[test]
fn rules_of_any_form_follow_their_facts() {
    let runs = std::env::var("STREAMLOG_DEVICE_RUNS").ok().and_then(|n| n.parse().ok()).unwrap_or(15);
    let first = std::env::var("FIRST_SEED").ok().and_then(|n| n.parse().ok()).unwrap_or(0);
    std::panic::set_hook(Box::new(|_| {}));
    let mut sum = [0; 4];
    let mut wrong = Vec::new();
    std::thread::scope(|scope| {
        let threads: Vec<_> =
            (first..first + 4).map(|seed| scope.spawn(move || many(10 * runs, seed))).collect();
        for thread in threads {
            let (found, seen) = thread.join().unwrap();
            wrong.extend(found);
            sum.iter_mut().zip(seen).for_each(|(sum, n)| *sum += n);
        }
    });
    let _ = std::panic::take_hook();
    let [made, rows, closures, not] = sum;
    eprintln!("{made} programs, {rows} rows compared; {closures} with a closure, {not} not taken");
    assert!(wrong.is_empty(), "{}", wrong.join("\n\n"));
}
