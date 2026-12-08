//! `ext(p)` on a device: the least model of the function-free clauses of the GPU-eligible
//! predicates (specification §3.6), computed bottom-up through the primitives of
//! `docs/device-abi.md`.
//!
//! [`Rules`] is the program as this module sees it: tables, and rules whose atoms hold
//! variables and constants. [`naive`] is the definition, the iteration of `T_p` from the
//! empty relations over rows of terms. [`evaluate`] is the semi-naive evaluation on a
//! device, and is tested against it.
//!
//! **On the device.** The constants are numbered in the canonical order, as for batches.
//! Every table has a first column of zeros before its own columns. That column makes an
//! empty key a key (a join on no variable is a join on the zeros: the product), gives a
//! predicate without arguments a table, and is what `project` puts there anyway.
//!
//! A rule is evaluated atom after atom. An atom selects its rows (`matches`, `scan`,
//! `compact`, `project`: constants and repeated variables) and is joined to the rows so
//! far on the variables they share (`join`, `gather`, `assemble`); columns that nothing
//! further needs are dropped. The head rows of all rules of a predicate are put together,
//! sorted, made distinct (`sort`, `gather`, `unique`), and the rows the relation already
//! has are removed (`difference`): what is left is the delta of the round. From the second
//! round on, a rule is evaluated once for each of its atoms on a derived predicate, with
//! that atom reading the delta and the others the full relations, so no derivation is
//! repeated from old rows alone.

use crate::columnar::Dictionary;
use crate::device::{ANY, CONST, Device, Res, SAME};
use crate::request::tuple_cmp;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;
use streamlog_core::{Symbol, Term};

/// An argument of an atom: a variable of the rule, by number, or a constant.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Slot {
    Var(usize),
    Const(Term),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Atom {
    pub pred: Symbol,
    pub args: Vec<Slot>,
}

/// `head :- body`. Every variable of the head occurs in the body.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Rule {
    pub head: Atom,
    pub body: Vec<Atom>,
}

/// The GPU-eligible part of a program.
#[derive(Clone, Debug, Default)]
pub struct Rules {
    /// The rows of every table.
    pub tables: BTreeMap<Symbol, Vec<Vec<Term>>>,
    /// The number of arguments of every predicate, tables and derived predicates.
    pub arity: BTreeMap<Symbol, usize>,
    pub rules: Vec<Rule>,
}

impl Rules {
    /// The derived predicates: those that are no tables.
    pub fn derived(&self) -> impl Iterator<Item = &Symbol> {
        self.arity.keys().filter(|p| !self.tables.contains_key(*p))
    }

    /// Whether the rules are what this module evaluates: known predicates with the right
    /// number of arguments, tables of constants, no rule for a table, and every variable
    /// of a head in its body.
    pub fn check(&self) -> Res<()> {
        for (p, rows) in &self.tables {
            let arity = *self.arity.get(p).ok_or(format!("the table `{p}` has no arity"))?;
            if rows.iter().any(|row| row.len() != arity || !row.iter().all(Term::is_ground)) {
                return Err(format!("a row of `{p}` is not {arity} constants"));
            }
        }
        for rule in &self.rules {
            if self.tables.contains_key(&rule.head.pred) {
                return Err(format!("a rule for the table `{}`", rule.head.pred));
            }
            let mut bound = BTreeSet::new();
            for atom in rule.body.iter().chain([&rule.head]) {
                let arity = *self.arity.get(&atom.pred).ok_or(format!("`{}` has no arity", atom.pred))?;
                if atom.args.len() != arity {
                    return Err(format!("`{}` has {arity} arguments, not {}", atom.pred, atom.args.len()));
                }
                for arg in &atom.args {
                    match arg {
                        Slot::Const(c) if !c.is_ground() => return Err(format!("`{c}` is no constant")),
                        Slot::Var(v) if std::ptr::eq(atom, &rule.head) && !bound.contains(v) => {
                            return Err(format!(
                                "a rule of `{}` has a head variable that its body does not bind",
                                rule.head.pred
                            ));
                        }
                        Slot::Var(v) => {
                            bound.insert(*v);
                        }
                        Slot::Const(_) => {}
                    }
                }
            }
        }
        Ok(())
    }
}

type Relations = BTreeMap<Symbol, BTreeSet<Vec<Term>>>;

/// Every way to satisfy the atoms from `at` on, with the variables bound so far.
fn satisfy(
    body: &[Atom],
    at: usize,
    env: &mut Vec<Option<Term>>,
    relations: &Relations,
    found: &mut dyn FnMut(&[Option<Term>]),
) {
    let Some(atom) = body.get(at) else { return found(env) };
    for row in relations.get(&atom.pred).into_iter().flatten() {
        let before = env.clone();
        let fits = atom.args.iter().zip(row).all(|(arg, value)| match arg {
            Slot::Const(c) => c == value,
            Slot::Var(v) => match &env[*v] {
                Some(bound) => bound == value,
                None => {
                    env[*v] = Some(value.clone());
                    true
                }
            },
        });
        if fits {
            satisfy(body, at + 1, env, relations, found);
        }
        *env = before;
    }
}

fn variables(rule: &Rule) -> usize {
    let all = rule.body.iter().chain([&rule.head]).flat_map(|a| &a.args);
    all.filter_map(|s| if let Slot::Var(v) = s { Some(v + 1) } else { None }).max().unwrap_or(0)
}

fn ascending(rows: BTreeSet<Vec<Term>>) -> Vec<Vec<Term>> {
    let mut rows: Vec<Vec<Term>> = rows.into_iter().collect();
    rows.sort_by(|a, b| tuple_cmp(a, b));
    rows
}

/// The definition: `T_p` iterated from the empty relations until nothing is added. The
/// derived predicates with their rows, ascending in the canonical order.
pub fn naive(rules: &Rules) -> Res<BTreeMap<Symbol, Vec<Vec<Term>>>> {
    rules.check()?;
    let mut relations: Relations =
        rules.tables.iter().map(|(p, rows)| (p.clone(), rows.iter().cloned().collect())).collect();
    for p in rules.derived() {
        relations.insert(p.clone(), BTreeSet::new());
    }
    loop {
        let mut added: Vec<(Symbol, Vec<Term>)> = Vec::new();
        for rule in &rules.rules {
            let mut env = vec![None; variables(rule)];
            satisfy(&rule.body, 0, &mut env, &relations, &mut |env| {
                let row: Vec<Term> = rule
                    .head
                    .args
                    .iter()
                    .map(|arg| match arg {
                        Slot::Const(c) => c.clone(),
                        Slot::Var(v) => env[*v].clone().expect("checked: the body binds it"),
                    })
                    .collect();
                if !relations[&rule.head.pred].contains(&row) {
                    added.push((rule.head.pred.clone(), row));
                }
            });
        }
        if added.is_empty() {
            break;
        }
        for (p, row) in added {
            relations.get_mut(&p).expect("a derived predicate").insert(row);
        }
    }
    Ok(rules.derived().map(|p| (p.clone(), ascending(relations.remove(p).unwrap_or_default()))).collect())
}

// -- on a device ------------------------------------------------------------------------

/// A table on the device: `cols` columns of `rows` elements, the first of them zeros.
struct Table<D: Device> {
    data: Arc<D::Buffer>,
    rows: usize,
    cols: usize,
}

impl<D: Device> Clone for Table<D> {
    fn clone(&self) -> Self {
        Table { data: self.data.clone(), rows: self.rows, cols: self.cols }
    }
}

/// What an evaluation on a device gives.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Evaluation {
    /// The derived predicates with their rows, ascending in the canonical order.
    pub ext: BTreeMap<Symbol, Vec<Vec<Term>>>,
    /// The rounds, the last of which added nothing.
    pub rounds: usize,
    /// The head rows that the rules derived, before the ones already known were removed:
    /// the logical inferences of the evaluation.
    pub inferences: u64,
}

/// An atom of a rule, ready for the device.
struct Step {
    pred: Symbol,
    derived: bool,
    /// Per argument its condition: kind and value (a code, or the column it must equal).
    pattern: Vec<(u32, u32)>,
    /// The distinct variables, each with the column of its first occurrence.
    vars: Vec<(usize, usize)>,
}

enum HeadSlot {
    Var(usize),
    Code(u32),
}

struct Compiled {
    head: Symbol,
    slots: Vec<HeadSlot>,
    steps: Vec<Step>,
}

/// The most rows a table may have on the device during an evaluation.
pub const MAX_ROWS: usize = 1 << 26;

struct Evaluator<'d, D: Device> {
    device: &'d D,
    limit: usize,
    inferences: u64,
}

impl<D: Device> Evaluator<'_, D> {
    fn sized(&self, rows: usize, cols: usize) -> Res<()> {
        if rows > self.limit || rows.saturating_mul(cols) as u64 >= u64::from(u32::MAX) {
            return Err(format!("a table of {rows} rows and {cols} columns is too large for the device"));
        }
        Ok(())
    }

    fn table(&self, data: D::Buffer, rows: usize, cols: usize) -> Table<D> {
        Table { data: Arc::new(data), rows, cols }
    }

    /// The table with these of its columns, after the zeros.
    fn columns(&self, t: &Table<D>, cols: &[usize]) -> Res<Table<D>> {
        if cols.iter().copied().eq(1..t.cols) {
            return Ok(t.clone());
        }
        let mut parts = vec![(&*t.data, 0, t.rows)];
        parts.extend(cols.iter().map(|j| (&*t.data, j * t.rows, t.rows)));
        Ok(self.table(self.device.assemble(&parts)?, t.rows, 1 + cols.len()))
    }

    /// The rows at the indices that are flagged.
    fn flagged(&self, t: &Table<D>, flags: &D::Buffer) -> Res<Table<D>> {
        let (positions, found) = self.device.scan(flags, t.rows)?;
        if found == t.rows {
            return Ok(t.clone());
        }
        let index = self.device.compact(flags, &positions, t.rows, found)?;
        Ok(self.table(self.device.gather(&t.data, t.rows, t.cols, &index, found)?, found, t.cols))
    }

    /// The rows of the relation that fit the atom, as columns of its distinct variables.
    fn select(&self, t: &Table<D>, step: &Step) -> Res<Table<D>> {
        let cols: Vec<usize> = step.vars.iter().map(|(_, col)| *col).collect();
        if t.rows == 0 || step.pattern.iter().all(|(kind, _)| *kind == ANY) {
            return self.columns(t, &cols);
        }
        // One request over all the rows of the table (see `device`, *Plans*).
        let (rows, pattern_at) = (t.rows as u32, 8u32);
        let projection_at = pattern_at + 3 * t.cols as u32;
        let mut plan = vec![1, 0, 0, rows, pattern_at, t.cols as u32, projection_at, cols.len() as u32];
        plan.extend([0, ANY, 0]);
        for (j, (kind, value)) in step.pattern.iter().enumerate() {
            let value = if *kind == SAME { value * rows } else { *value };
            plan.extend([(1 + j as u32) * rows, *kind, value]);
        }
        plan.extend(cols.iter().map(|j| *j as u32 * rows));
        let plan = self.device.upload(&plan)?;
        let flags = self.device.matches(&t.data, &plan, t.rows)?;
        let (positions, found) = self.device.scan(&flags, t.rows)?;
        let pairs = self.device.compact(&flags, &positions, t.rows, found)?;
        let data = self.device.project(&t.data, &plan, &pairs, found, cols.len())?;
        Ok(self.table(data, found, 1 + cols.len()))
    }

    /// The head rows of one evaluation of a rule: `sources` are the relations its atoms
    /// read. `None` if there are none.
    fn fire(&mut self, rule: &Compiled, sources: &[&Table<D>]) -> Res<Option<Table<D>>> {
        // The rows so far, and the variable of each column after the zeros.
        let mut acc: Option<(Table<D>, Vec<usize>)> = None;
        for (i, (step, source)) in rule.steps.iter().zip(sources).enumerate() {
            // What a later atom or the head still needs.
            let needed = |v: usize| {
                rule.slots.iter().any(|s| matches!(s, HeadSlot::Var(h) if *h == v))
                    || rule.steps[i + 1..].iter().any(|s| s.vars.iter().any(|(w, _)| *w == v))
            };
            let selected = self.select(source, step)?;
            if selected.rows == 0 {
                return Ok(None);
            }
            let vars: Vec<usize> = step.vars.iter().map(|(v, _)| *v).collect();
            let Some((left, left_vars)) = acc.take() else {
                let keep: Vec<usize> = (0..vars.len()).filter(|k| needed(vars[*k])).collect();
                let kept = self.columns(&selected, &keep.iter().map(|k| k + 1).collect::<Vec<_>>())?;
                acc = Some((kept, keep.iter().map(|k| vars[*k]).collect()));
                continue;
            };
            // The key: the variables on both sides, as columns in the same order.
            let shared: Vec<usize> = left_vars.iter().copied().filter(|v| vars.contains(v)).collect();
            let column =
                |of: &[usize], v: usize| 1 + of.iter().position(|w| *w == v).expect("a variable of it");
            let key_left =
                self.columns(&left, &shared.iter().map(|v| column(&left_vars, *v)).collect::<Vec<_>>())?;
            let key_right =
                self.columns(&selected, &shared.iter().map(|v| column(&vars, *v)).collect::<Vec<_>>())?;
            let (rows_left, rows_right, total) = self.device.join(
                &key_left.data,
                left.rows,
                &key_right.data,
                selected.rows,
                1 + shared.len(),
            )?;
            if total == 0 {
                return Ok(None);
            }
            let keep_left: Vec<usize> = left_vars.iter().copied().filter(|v| needed(*v)).collect();
            let keep_right: Vec<usize> =
                vars.iter().copied().filter(|v| !left_vars.contains(v) && needed(*v)).collect();
            self.sized(total, 1 + keep_left.len() + keep_right.len())?;
            let from_left =
                self.columns(&left, &keep_left.iter().map(|v| column(&left_vars, *v)).collect::<Vec<_>>())?;
            let mut data =
                self.device.gather(&from_left.data, left.rows, from_left.cols, &rows_left, total)?;
            if !keep_right.is_empty() {
                let from_right = self
                    .columns(&selected, &keep_right.iter().map(|v| column(&vars, *v)).collect::<Vec<_>>())?;
                let right = self.device.gather(
                    &from_right.data,
                    selected.rows,
                    from_right.cols,
                    &rows_right,
                    total,
                )?;
                data = self.device.assemble(&[
                    (&data, 0, from_left.cols * total),
                    (&right, total, keep_right.len() * total),
                ])?;
            }
            let cols = 1 + keep_left.len() + keep_right.len();
            acc = Some((self.table(data, total, cols), keep_left.into_iter().chain(keep_right).collect()));
        }

        let head = match acc {
            // No atoms: the head is one row of constants.
            None => {
                let mut row = vec![0];
                for slot in &rule.slots {
                    match slot {
                        HeadSlot::Code(c) => row.push(*c),
                        HeadSlot::Var(_) => return Err("a head variable without a body".into()),
                    }
                }
                self.table(self.device.upload(&row)?, 1, row.len())
            }
            Some((rows, vars)) => {
                // A column of the rows for a variable, a new column for a constant.
                let constants: Vec<Option<D::Buffer>> = rule
                    .slots
                    .iter()
                    .map(|slot| match slot {
                        HeadSlot::Code(c) => self.device.upload(&vec![*c; rows.rows]).map(Some),
                        HeadSlot::Var(_) => Ok(None),
                    })
                    .collect::<Res<_>>()?;
                let mut parts = vec![(&*rows.data, 0, rows.rows)];
                for (slot, constant) in rule.slots.iter().zip(&constants) {
                    parts.push(match (slot, constant) {
                        (HeadSlot::Var(v), _) => {
                            let col =
                                1 + vars.iter().position(|w| w == v).ok_or("a head variable was dropped")?;
                            (&*rows.data, col * rows.rows, rows.rows)
                        }
                        (HeadSlot::Code(_), Some(buffer)) => (buffer, 0, rows.rows),
                        (HeadSlot::Code(_), None) => return Err("a constant column is missing".into()),
                    });
                }
                self.table(self.device.assemble(&parts)?, rows.rows, 1 + rule.slots.len())
            }
        };
        self.inferences += head.rows as u64;
        Ok(Some(head))
    }

    /// The rows of several tables of the same columns, one table after the other.
    fn union(&self, tables: &[&Table<D>], cols: usize) -> Res<Table<D>> {
        if let [one] = tables {
            return Ok((*one).clone());
        }
        let rows = tables.iter().map(|t| t.rows).sum();
        self.sized(rows, cols)?;
        let mut parts = Vec::with_capacity(cols * tables.len());
        for j in 0..cols {
            parts.extend(tables.iter().map(|t| (&*t.data, j * t.rows, t.rows)));
        }
        Ok(self.table(self.device.assemble(&parts)?, rows, cols))
    }

    /// The rows in lexicographic order.
    fn sorted(&self, t: &Table<D>) -> Res<Table<D>> {
        let order = self.device.sort(&t.data, t.rows, t.cols)?;
        Ok(self.table(self.device.gather(&t.data, t.rows, t.cols, &order, t.rows)?, t.rows, t.cols))
    }

    /// The distinct rows, ascending, that `known` does not have. `known` is ascending and
    /// distinct.
    fn fresh(&self, candidates: &Table<D>, known: &Table<D>) -> Res<Table<D>> {
        let sorted = self.sorted(candidates)?;
        let first = self.device.unique(&sorted.data, sorted.rows, sorted.cols)?;
        let distinct = self.flagged(&sorted, &first)?;
        if known.rows == 0 || distinct.rows == 0 {
            return Ok(distinct);
        }
        let new =
            self.device.difference(&distinct.data, distinct.rows, &known.data, known.rows, distinct.cols)?;
        self.flagged(&distinct, &new)
    }
}

fn compile(rules: &Rules, dictionary: &Dictionary) -> Vec<Compiled> {
    let mut out = Vec::new();
    'rules: for rule in &rules.rules {
        let mut steps = Vec::new();
        for atom in &rule.body {
            let mut vars: Vec<(usize, usize)> = Vec::new();
            let mut pattern = Vec::new();
            for (j, arg) in atom.args.iter().enumerate() {
                pattern.push(match arg {
                    Slot::Const(c) => match dictionary.code(c) {
                        Some(code) => (CONST, code),
                        // A constant that no table and no rule has: the rule derives nothing.
                        None => continue 'rules,
                    },
                    Slot::Var(v) => match vars.iter().find(|(w, _)| w == v) {
                        Some((_, first)) => (SAME, *first as u32),
                        None => {
                            vars.push((*v, 1 + j));
                            (ANY, 0)
                        }
                    },
                });
            }
            steps.push(Step {
                pred: atom.pred.clone(),
                derived: !rules.tables.contains_key(&atom.pred),
                pattern,
                vars,
            });
        }
        let slots = rule.head.args.iter().map(|arg| match arg {
            Slot::Var(v) => Some(HeadSlot::Var(*v)),
            Slot::Const(c) => dictionary.code(c).map(HeadSlot::Code),
        });
        let Some(slots) = slots.collect::<Option<Vec<_>>>() else { continue };
        out.push(Compiled { head: rule.head.pred.clone(), slots, steps });
    }
    out
}

/// `ext(p)` of the derived predicates, computed on the device.
pub fn evaluate<D: Device>(device: &D, rules: &Rules) -> Res<Evaluation> {
    evaluate_within(device, rules, MAX_ROWS)
}

/// As [`evaluate`], with a limit on the rows of a table on the device; an evaluation that
/// would exceed it is an error.
pub fn evaluate_within<D: Device>(device: &D, rules: &Rules, limit: usize) -> Res<Evaluation> {
    rules.check()?;
    // Every constant of the tables and of the rules has a code.
    let mut constants: Vec<Vec<Term>> = rules.tables.values().flatten().cloned().collect();
    for rule in &rules.rules {
        for atom in rule.body.iter().chain([&rule.head]) {
            constants.extend(atom.args.iter().filter_map(|s| match s {
                Slot::Const(c) => Some(vec![c.clone()]),
                Slot::Var(_) => None,
            }));
        }
    }
    let dictionary = Dictionary::of(constants.iter())?;
    let compiled = compile(rules, &dictionary);
    let mut run = Evaluator { device, limit, inferences: 0 };

    // The tables, uploaded once: distinct rows, the zeros first.
    let mut full: BTreeMap<Symbol, Table<D>> = BTreeMap::new();
    for (p, rows) in &rules.tables {
        let arity = rules.arity[p];
        let mut coded: BTreeSet<Vec<u32>> = BTreeSet::new();
        for row in rows {
            coded.insert(
                row.iter()
                    .map(|c| dictionary.code(c).ok_or("a constant without a code"))
                    .collect::<Result<_, _>>()?,
            );
        }
        let n = coded.len();
        run.sized(n, 1 + arity)?;
        let mut data = vec![0; (1 + arity) * n];
        for (i, row) in coded.iter().enumerate() {
            for (j, code) in row.iter().enumerate() {
                data[(1 + j) * n + i] = *code;
            }
        }
        full.insert(p.clone(), run.table(device.upload(&data)?, n, 1 + arity));
    }
    let empty = |arity: usize| -> Res<Table<D>> {
        Ok(Table { data: Arc::new(device.upload(&[])?), rows: 0, cols: 1 + arity })
    };
    let derived: Vec<Symbol> = rules.derived().cloned().collect();
    let mut delta: BTreeMap<Symbol, Table<D>> = BTreeMap::new();
    for p in &derived {
        full.insert(p.clone(), empty(rules.arity[p])?);
        delta.insert(p.clone(), empty(rules.arity[p])?);
    }

    let mut rounds = 0;
    loop {
        // The head rows of the round, per predicate.
        let mut heads: BTreeMap<&Symbol, Vec<Table<D>>> = BTreeMap::new();
        for rule in &compiled {
            let reading_derived: Vec<usize> =
                (0..rule.steps.len()).filter(|i| rule.steps[*i].derived).collect();
            // In the first round a rule is evaluated once; the derived relations are empty
            // then. Later, once for each atom on a derived predicate, which reads the delta.
            let variants: Vec<Option<usize>> =
                if rounds == 0 { vec![None] } else { reading_derived.iter().map(|i| Some(*i)).collect() };
            for restricted in variants {
                let sources: Vec<&Table<D>> = rule
                    .steps
                    .iter()
                    .enumerate()
                    .map(
                        |(i, step)| {
                            if restricted == Some(i) { &delta[&step.pred] } else { &full[&step.pred] }
                        },
                    )
                    .collect();
                if sources.iter().any(|t| t.rows == 0) {
                    continue;
                }
                if let Some(rows) = run.fire(rule, &sources)? {
                    heads.entry(&rule.head).or_default().push(rows);
                }
            }
        }
        rounds += 1;

        // What is new, against the relations as the round found them.
        let mut added = false;
        let mut next: BTreeMap<Symbol, Table<D>> = BTreeMap::new();
        for p in &derived {
            let cols = 1 + rules.arity[p];
            let new = match heads.get(p) {
                None => empty(rules.arity[p])?,
                Some(tables) => run.fresh(&run.union(&tables.iter().collect::<Vec<_>>(), cols)?, &full[p])?,
            };
            added |= new.rows > 0;
            next.insert(p.clone(), new);
        }
        if !added {
            break;
        }
        for (p, new) in &next {
            if new.rows > 0 {
                // Both are ascending and distinct, and they share no row.
                let merged = run.sorted(&run.union(&[&full[p], new], new.cols)?)?;
                full.insert(p.clone(), merged);
            }
        }
        delta = next;
    }

    let mut ext = BTreeMap::new();
    for p in &derived {
        let t = &full[p];
        let data = device.download(&t.data, t.rows * t.cols)?;
        let mut rows = Vec::with_capacity(t.rows);
        for i in 0..t.rows {
            let row: Option<Vec<Term>> =
                (1..t.cols).map(|j| dictionary.constant(data[j * t.rows + i]).cloned()).collect();
            rows.push(row.ok_or(format!("the device returned a number that is no code in `{p}`"))?);
        }
        // The codes ascend with the canonical order, so the rows do; a device that returns
        // them otherwise has failed.
        if rows.windows(2).any(|w| tuple_cmp(&w[0], &w[1]) != std::cmp::Ordering::Less) {
            return Err(format!("the device returned the rows of `{p}` out of order"));
        }
        ext.insert(p.clone(), rows);
    }
    Ok(Evaluation { ext, rounds, inferences: run.inferences })
}
