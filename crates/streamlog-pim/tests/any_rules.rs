//! Instances that are followed from one set to the next (`streamlog_delta::follow`), for random programs over sets: whatever the
//! language takes of what is made here. The answers are those of the machine's own evaluation (`relations.rs`), on the CPU.

use std::collections::BTreeSet;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::Arc;
use streamlog_core::{Program, Symbol, Term};
use streamlog_delta::conformance::Rng;
use streamlog_delta::{Arg, ColumnEngine, Cores, Cpu, Demand, Engine, Follow, Instances, Request, answer};
use streamlog_pim::relations::Relations;

/// A predicate over sets: the columns of its rows; the sets are the same for all, by the columns of their elements.
#[derive(Clone)]
struct Made {
    rules: Vec<(usize, String, Vec<String>)>,
    /// The columns of the elements of each set, and of the rows of each predicate.
    sets: Vec<usize>,
    preds: Vec<usize>,
    /// What each step passes: the elements of each set, as rows; and what is asked.
    steps: Vec<Vec<BTreeSet<Vec<i64>>>>,
    seed: u64,
}

impl Made {
    fn source(&self) -> String {
        let mut out = String::from(":- data r2 = r2(int, int).\n:- data r3 = r3(int, int, int).\n");
        let ty = |n: usize| ["", "+set(int)", "+set(r2)", "+set(r3)"][n];
        out += ":- table fix(-int, -int) = {(0, 1), (1, 2), (2, 0), (3, 3)}.\n";
        for (p, columns) in self.preds.iter().enumerate() {
            let params: Vec<String> = self
                .sets
                .iter()
                .map(|n| ty(*n).to_string())
                .chain((0..*columns).map(|_| "-int".into()))
                .collect();
            out += &format!(":- pred d{p}({}).\n", params.join(", "));
        }
        for (_, head, body) in &self.rules {
            out += &format!("{head}{}{}.\n", if body.is_empty() { "" } else { " :- " }, body.join(", "));
        }
        out += ":- ext out : ch(int).\nmain :- out ! 0";
        for (p, columns) in self.preds.iter().enumerate() {
            let args: Vec<String> = self
                .sets
                .iter()
                .map(|_| "{}".to_string())
                .chain((0..*columns).map(|j| format!("X{j}")))
                .collect();
            let shown = if *columns == 0 { "0" } else { "X0" };
            out += &format!(", A{p} = @gpu all({shown} : d{p}({}))", args.join(", "));
        }
        out + ".\n"
    }
}

struct Making<'r> {
    rng: &'r mut Rng,
    most: i64,
    big: bool,
    variables: usize,
    bound: Vec<usize>,
    tuple: usize,
    body: Vec<String>,
}

impl Making<'_> {
    fn constant(&mut self) -> String {
        if self.big && self.rng.below(5) == 0 {
            return ["1099511627776", "2147483647", "-2147483648"][self.rng.below(3)].into();
        }
        (self.rng.below(self.most as usize) as i64 - 1).to_string()
    }
    fn any(&mut self) -> (String, Option<usize>) {
        if self.rng.below(8) == 0 {
            return (self.constant(), None);
        }
        let v = self.rng.below(self.variables);
        (format!("V{v}"), Some(v))
    }
    fn known(&mut self) -> String {
        if self.bound.is_empty() || self.rng.below(7) == 0 {
            return self.constant();
        }
        format!("V{}", self.bound[self.rng.below(self.bound.len())])
    }
    fn bind(&mut self, vars: impl IntoIterator<Item = usize>) {
        for v in vars {
            if !self.bound.contains(&v) {
                self.bound.push(v);
            }
        }
    }
    fn fresh(&mut self) -> usize {
        self.variables += 1;
        self.variables - 1
    }
}

/// A call of a set, a table or a predicate with these arguments.
fn call(rng: &mut Rng, sets: &[usize], what: usize, args: &[String]) -> String {
    if what < sets.len() {
        let element =
            if sets[what] == 1 { args[0].clone() } else { format!("r{}({})", sets[what], args.join(", ")) };
        return format!("member({element}, S{what})");
    }
    if what == sets.len() {
        return format!("fix({})", args.join(", "));
    }
    // Mostly the same sets; now and then others of the same type.
    let passed = sets.iter().enumerate().map(|(i, n)| {
        let others: Vec<usize> = (0..sets.len()).filter(|j| sets[*j] == *n).collect();
        format!("S{}", if rng.below(8) == 0 { others[rng.below(others.len())] } else { i })
    });
    let args: Vec<String> = passed.chain(args.iter().cloned()).collect();
    format!("d{}({})", what - sets.len() - 1, args.join(", "))
}

fn made(seed: u64, big: bool) -> Made {
    let rng = &mut Rng::new(seed);
    let sets: Vec<usize> = (0..1 + rng.below(3)).map(|_| [1, 2, 2, 2, 3][rng.below(5)]).collect();
    let preds: Vec<usize> = (0..1 + rng.below(4)).map(|_| [0, 1, 1, 2, 2, 2, 2, 3][rng.below(8)]).collect();
    let most = 3 + rng.below(4) as i64;
    let columns: Vec<usize> = sets.iter().copied().chain([2]).chain(preds.iter().copied()).collect();
    let mut rules = Vec::new();
    for (p, n) in preds.iter().enumerate() {
        let below = sets.len() + 1 + p;
        let creates = rng.below(2) == 0;
        let closure = *n == 2 && rng.below(3) > 0;
        for r in 0..1 + rng.below(3) {
            let mut m = Making {
                rng: &mut *rng,
                most,
                big,
                variables: 1 + 4,
                bound: Vec::new(),
                tuple: 0,
                body: Vec::new(),
            };
            m.variables = 1 + m.rng.below(4);
            let recursive = closure && r > 0;
            if recursive {
                // One way or the other.
                let pairs: Vec<usize> = (0..below).filter(|q| columns[*q] == 2).collect();
                let left = m.rng.below(2) == 0;
                let v = |a: &str, b: &str| {
                    if left { vec![a.to_string(), b.into()] } else { vec![b.into(), a.to_string()] }
                };
                let step = pairs[m.rng.below(pairs.len())];
                let itself = call(m.rng, &[], p + 1, &[]).replace("d", "");
                let _ = itself;
                let own: Vec<String> = (0..sets.len()).map(|i| format!("S{i}")).collect();
                let own = |args: Vec<String>| {
                    format!("d{p}({})", own.iter().cloned().chain(args).collect::<Vec<_>>().join(", "))
                };
                let mut body = vec![own(v("X", "Y")), call(m.rng, &sets, step, &v("Y", "Z"))];
                if m.rng.below(2) == 0 {
                    body.reverse();
                }
                if m.rng.below(4) == 0 {
                    let q = pairs[m.rng.below(pairs.len())];
                    body.push(format!("not {}", call(m.rng, &sets, q, &v("Y", "Z"))));
                }
                if m.rng.below(6) == 0 {
                    body.push("X != Z".into());
                }
                rules.push((p, own(v("X", "Z")), body));
                continue;
            }
            for _ in 0..m.rng.below(5) {
                let negative = below;
                let positive =
                    if !creates && m.rng.below(6) == 0 { (below + 2).min(columns.len()) } else { below };
                match m.rng.below(if creates { 12 } else { 8 }) {
                    0 => {
                        let op = ["<", "=<", "=", "!="][m.rng.below(4)];
                        let (a, b) = (m.known(), m.known());
                        m.body.push(format!("{a} {op} {b}"));
                    }
                    1 | 2 => {
                        let q = m.rng.below(negative);
                        let args: Vec<String> = (0..columns[q]).map(|_| m.known()).collect();
                        let atom = call(m.rng, &sets, q, &args);
                        m.body.push(format!("not {atom}"));
                    }
                    8 | 9 => {
                        let op = ["add", "sub", "mul", "div", "mod"][m.rng.below(5)];
                        let (a, b) = (m.known(), m.known());
                        let out = match m.rng.below(5) {
                            0 => m.known(),
                            1 => m.constant(),
                            _ => {
                                let v = m.fresh();
                                m.bind([v]);
                                format!("V{v}")
                            }
                        };
                        m.body.push(format!("int::{op}({a}, {b}, {out})"));
                    }
                    10 | 11 => {
                        let q = m.rng.below(negative);
                        let mut tuple = Vec::new();
                        let args: Vec<String> = (0..columns[q])
                            .map(|_| {
                                if m.rng.below(5) < 2 {
                                    return m.known();
                                }
                                m.tuple += 1;
                                tuple.push(format!("Z{}", m.tuple));
                                tuple[tuple.len() - 1].clone()
                            })
                            .collect();
                        if tuple.is_empty() {
                            continue;
                        }
                        if m.rng.below(2) == 0 {
                            tuple.reverse();
                        }
                        let op = ["count", "sum", "min", "max"][m.rng.below(4)];
                        let atom = call(m.rng, &sets, q, &args);
                        let out = match m.rng.below(5) {
                            0 => m.known(),
                            1 => m.constant(),
                            _ => {
                                let v = m.fresh();
                                m.bind([v]);
                                format!("V{v}")
                            }
                        };
                        m.body.push(format!("{out} = {op}{{{} | {atom}}}", tuple.join(", ")));
                    }
                    _ => {
                        let q = m.rng.below(positive);
                        let args: Vec<(String, Option<usize>)> = (0..columns[q]).map(|_| m.any()).collect();
                        m.bind(args.iter().filter_map(|(_, v)| *v));
                        let args: Vec<String> = args.into_iter().map(|(s, _)| s).collect();
                        let atom = call(m.rng, &sets, q, &args);
                        m.body.push(atom);
                    }
                }
            }
            let args: Vec<String> =
                (0..sets.len()).map(|i| format!("S{i}")).chain((0..*n).map(|_| m.known())).collect();
            let head = if args.is_empty() { format!("d{p}") } else { format!("d{p}({})", args.join(", ")) };
            rules.push((p, head, m.body));
        }
    }
    let value = |rng: &mut Rng| {
        if big && rng.below(6) == 0 {
            [1_i64 << 40, (1 << 31) - 1, -(1 << 31)][rng.below(3)]
        } else {
            rng.below(most as usize) as i64 - 1
        }
    };
    let row = |rng: &mut Rng, n: usize| (0..n).map(|_| value(rng)).collect::<Vec<i64>>();
    let mut state: Vec<BTreeSet<Vec<i64>>> =
        sets.iter().map(|n| (0..rng.below(3 * most as usize)).map(|_| row(rng, *n)).collect()).collect();
    let mut steps = vec![state.clone()];
    for _ in 0..8 {
        for (i, n) in sets.iter().enumerate() {
            for _ in 0..[0, 0, 1, 1, 2, 5][rng.below(6)] {
                let row = row(rng, *n);
                if !state[i].remove(&row) {
                    state[i].insert(row);
                }
            }
            // Now and then the set is that of another place.
            if rng.below(6) == 0 {
                if let Some(j) = (0..sets.len()).find(|j| *j != i && sets[*j] == *n) {
                    state[i] = state[j].clone();
                }
            }
        }
        steps.push(state.clone());
    }
    Made { rules, sets, preds, steps, seed }
}

fn program(made: &Made) -> Option<Program> {
    let source = made.source();
    let mut prog = streamlog_syntax::load_kl1(&source).ok()?;
    streamlog_check::elaborate(&mut prog).ok()?;
    let fit = |p: usize| streamlog_check::gpu_eligible(&prog, &Symbol::new(&format!("d{p}"))).is_ok();
    (0..made.preds.len()).all(fit).then_some(prog)
}

fn set(prog: &Program, rows: &BTreeSet<Vec<i64>>, n: usize) -> Term {
    let element = |row: &Vec<i64>| {
        if n == 1 {
            return Term::int(row[0]);
        }
        let args: Vec<String> = row.iter().map(|x| x.to_string()).collect();
        streamlog_syntax::parse_value(prog, &format!("r{n}({})", args.join(", ")))
            .unwrap_or_else(|e| panic!("{e:?}"))
    };
    Term::set(rows.iter().map(element).collect())
}

/// What goes wrong; `seen` counts the answers, the answers that no engine gave, and the sets followed.
fn wrong(made: &Made, seen: &mut [usize; 3]) -> Option<String> {
    let prog = program(made)?;
    let run = |seen: &mut [usize; 3]| -> Option<String> {
        let roots: Vec<Symbol> = (0..made.preds.len()).map(|p| Symbol::new(&format!("d{p}"))).collect();
        let relations = Arc::new(Relations::new(&prog, &roots));
        let cpu = |demand: Demand, follow: Follow| {
            let engine = ColumnEngine::new(Cpu, &Default::default()).unwrap();
            engine
                .with_instances(Some(relations.clone()))
                .computing_instances()
                .following(follow)
                .by_demand(demand)
        };
        let cores = ColumnEngine::new(Cores::with(2, 1), &Default::default()).unwrap();
        let cores =
            cores.with_instances(Some(relations.clone())).computing_instances().following(Follow::Never);
        // (A part for a number that has no code on the device is empty, whatever the rules say: `restrict`, `table`.)
        let cores = cores.by_demand(Demand::Always);
        let (always, auto) = (cpu(Demand::Always, Follow::Always), cpu(Demand::Auto, Follow::Always));
        let engines = [&always as &dyn Engine, &auto, &cores];
        let rng = &mut Rng::new(made.seed);
        let mut kept: Vec<Vec<Term>> = Vec::new();
        for (k, step) in made.steps.iter().enumerate() {
            let mut sets: Vec<Term> =
                step.iter().zip(&made.sets).map(|(rows, n)| set(&prog, rows, *n)).collect();
            // The same values at the same places in memory, now and then.
            for i in 1..sets.len() {
                if sets[i] == sets[0] && rng.below(2) == 0 {
                    sets[i] = sets[0].clone();
                }
            }
            kept.push(sets.clone());
            for _ in 0..2 {
                let sets = if rng.below(5) == 0 { kept[rng.below(kept.len())].clone() } else { sets.clone() };
                // Some requests about one predicate, or about several.
                let batch: Vec<Request> = {
                    let one = rng.below(made.preds.len());
                    let several = rng.below(3) == 0;
                    let same = rng.below(3);
                    (0..1 + rng.below(3))
                        .map(|_| {
                            let p = if several { rng.below(made.preds.len()) } else { one };
                            let rows = relations.rows(&roots[p], &sets).expect("the machine");
                            let first = sets.len();
                            let mut args: Vec<Arg> = sets.iter().cloned().map(Arg::Const).collect();
                            for j in 0..made.preds[p] {
                                let vars: Vec<usize> =
                                    (first..first + j).filter(|k| args[*k] == Arg::Var(*k)).collect();
                                let some = if rows.is_empty() || rng.below(4) == 0 {
                                    Term::int(rng.below(4) as i64)
                                } else {
                                    rows.cell(rng.below(rows.len()), j).into_owned()
                                };
                                args.push(match rng.below(9) {
                                    0 | 1 => Arg::Const(some),
                                    2..=4 if j == same => Arg::Const(some),
                                    5 if !vars.is_empty() => Arg::Var(vars[rng.below(vars.len())]),
                                    6 if rng.below(8) == 0 => Arg::Void,
                                    _ => Arg::Var(first + j),
                                });
                            }
                            let project = (first..args.len())
                                .filter(|j| args[*j] == Arg::Var(*j) && rng.below(4) > 0)
                                .collect();
                            Request { pred: roots[p].clone(), args, project, template: None }
                        })
                        .collect()
                };
                let right: Vec<Vec<Vec<Term>>> = batch
                    .iter()
                    .map(|request| {
                        let rows = relations.rows(&request.pred, &sets).expect("the machine");
                        let mut of_instance = request.clone();
                        of_instance.args.drain(..sets.len());
                        for arg in &mut of_instance.args {
                            if let Arg::Var(k) = arg {
                                *k -= sets.len();
                            }
                        }
                        of_instance.project.iter_mut().for_each(|k| *k -= sets.len());
                        answer(&of_instance, &rows.to_written()).rows()
                    })
                    .collect();
                for (e, engine) in engines.iter().enumerate() {
                    match engine.evaluate(&batch) {
                        Err(why) => {
                            seen[1] += 1;
                            if std::env::var("WHY").is_ok() {
                                eprintln!("engine {e}: {}", why.chars().take(140).collect::<String>());
                            }
                        }
                        Ok(found) => {
                            seen[0] += found.len();
                            let found: Vec<_> = found.iter().map(|a| a.rows()).collect();
                            if found != right {
                                return Some(format!(
                                    "engine {e}, step {k}: {batch:?}:\n  {found:?}\n  and not {right:?}"
                                ));
                            }
                        }
                    }
                }
            }
        }
        seen[2] += engines[0].instances_computed().followed;
        None
    };
    catch_unwind(AssertUnwindSafe(|| run(seen))).unwrap_or_else(|e| {
        let text =
            e.downcast_ref::<String>().cloned().or_else(|| e.downcast_ref::<&str>().map(|s| s.to_string()));
        Some(format!("a panic: {}", text.unwrap_or_default()))
    })
}

fn smaller(mut made: Made) -> Made {
    loop {
        let mut tries = Vec::new();
        for i in 0..made.steps.len() {
            let mut less = made.clone();
            less.steps.remove(i);
            tries.push(less);
        }
        for i in 0..made.rules.len() {
            let mut less = made.clone();
            less.rules.remove(i);
            tries.push(less);
            for j in 0..made.rules[i].2.len() {
                let mut less = made.clone();
                less.rules[i].2.remove(j);
                tries.push(less);
            }
        }
        for s in 0..made.sets.len() {
            let rows: BTreeSet<Vec<i64>> =
                made.steps.iter().flat_map(|step| step[s].iter().cloned()).collect();
            for row in rows {
                let mut less = made.clone();
                less.steps.iter_mut().for_each(|step| step[s].retain(|r| *r != row));
                tries.push(less);
            }
        }
        match tries
            .into_iter()
            .find(|less| (0..40).any(|seed| wrong(&Made { seed, ..less.clone() }, &mut [0; 3]).is_some()))
        {
            Some(less) => {
                let seed =
                    (0..40).find(|seed| wrong(&Made { seed: *seed, ..less.clone() }, &mut [0; 3]).is_some());
                made = Made { seed: seed.unwrap(), ..less };
            }
            None => return made,
        }
    }
}

/// `STREAMLOG_DEVICE_RUNS` times ten programs from each of four seeds, with nine sets each.
#[test]
fn random_programs_over_sets_are_followed() {
    let number = |name: &str, or: u64| std::env::var(name).ok().and_then(|n| n.parse().ok()).unwrap_or(or);
    let (runs, first, big) =
        (number("STREAMLOG_DEVICE_RUNS", 15), number("FIRST_SEED", 0), number("BIG", 0) == 1);
    std::panic::set_hook(Box::new(|_| {}));
    let many = |seed: u64| {
        let (mut found, mut seen, mut programs, mut taken) = (Vec::new(), [0; 3], 0, 0);
        let mut seed = seed * 1_000_000_007;
        while programs < 10 * runs {
            seed += 1;
            let made = made(seed, big);
            taken += 1;
            if program(&made).is_none() {
                continue;
            }
            programs += 1;
            if wrong(&made, &mut seen).is_some() {
                let less = smaller(made);
                let what = wrong(&less, &mut [0; 3]).unwrap();
                found.push(format!("seed {seed}:\n{}{:?}\n{what}", less.source(), less.steps));
                if found.len() == 3 {
                    break;
                }
            }
        }
        (found, seen, programs, taken)
    };
    let (mut wrong, mut sum) = (Vec::new(), [0; 5]);
    std::thread::scope(|scope| {
        let threads: Vec<_> = (first..first + 4).map(|seed| scope.spawn(move || many(seed))).collect();
        for thread in threads {
            let (found, seen, programs, taken) = thread.join().unwrap();
            wrong.extend(found);
            let of_one = [programs as usize, taken as usize, seen[0], seen[1], seen[2]];
            sum.iter_mut().zip(of_one).for_each(|(sum, n)| *sum += n);
        }
    });
    let _ = std::panic::take_hook();
    let [programs, taken, answers, failed, followed] = sum;
    eprintln!(
        "{programs} programs of {taken}; {answers} answers, {failed} batches failed, {followed} sets followed"
    );
    assert!(wrong.is_empty(), "{}", wrong.join("\n\n"));
}
