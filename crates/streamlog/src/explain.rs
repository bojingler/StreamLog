//! `streamlog explain <file> <query>` (docs/reference/queries.md, *Explanations*): why each answer of a
//! query of GPU-eligible predicates holds, as one derivation of it, the same on every run
//! and device: of least stage (a shortest proof), then by the first clause, then by the
//! least premises in `≺` (`streamlog_psi::ext::derivations`).
//!
//! The query is read as `streamlog query` reads it, into a generated predicate whose clause
//! body is the query; its answers are the rows of that predicate's `ext`, and each answer
//! is explained by the derivations of the query's atoms. A set that the query gives as a relation
//! argument is a relation parameter of that predicate, whose relation instances are derived as
//! predicates of their own (`streamlog_psi::ext::specialized`) and shown under their own names.

use crate::{EX_USAGE, load_source};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use streamlog_core::{Goal, PredKind, Printer, Program, Query, Style, Symbol, Term, Ty, Var, canon_cmp};
use streamlog_psi::ext::{
    Aggregated, Instance, Premise, Specialized, Staged, Stages, Step, derivations, relation_positions,
    specialized, stages_within,
};
use streamlog_syntax::QUERY_FILE;
use streamlog_syntax::data::{Column, Encoding, Format, decode};

#[derive(Default)]
pub struct Options {
    pub query: Option<String>,
    pub answers: Option<usize>,
    pub json: bool,
}

/// A node of a derivation as it is shown: the atom, what derives it, where that stands, and
/// its premises; `repeated` when its derivation was shown above.
struct Node {
    atom: String,
    by: String,
    at: Option<String>,
    repeated: bool,
    premises: Vec<Node>,
}

/// What `explain` needs of the program besides its clauses: the name the root file is
/// shown by, and the lines of the rows of tables read from files, found when first asked.
struct Places<'a> {
    prog: &'a Program,
    /// The relation instances that predicates of `prog` stand for.
    instances: &'a BTreeMap<Symbol, Instance>,
    root: &'a str,
    rows: BTreeMap<Symbol, BTreeMap<Vec<Term>, (String, u32)>>,
}

impl Places<'_> {
    /// The predicate of the program as written that `q` stands for.
    fn written<'s>(&'s self, q: &'s Symbol) -> &'s Symbol {
        self.instances.get(q).map_or(q, |(q, _)| q)
    }

    /// An atom as the program writes it, with its relation arguments in their places.
    fn atom(&self, printer: &mut Printer, q: &Symbol, args: &[Term]) -> String {
        let Some((written, relations)) = self.instances.get(q) else { return atom_text(printer, q, args) };
        let mut all = args.to_vec();
        for (i, w) in relation_positions(self.prog, written).into_iter().zip(relations) {
            all.insert(i, w.clone());
        }
        atom_text(printer, written, &all)
    }

    /// The file a spot names, as shown: the root by the path it was given as.
    fn file(&self, name: &str) -> String {
        if name.is_empty() { self.root.to_string() } else { name.to_string() }
    }

    fn spot(&self, place: &str) -> Option<String> {
        self.prog.sources.spots.get(place).map(|s| format!("{}:{}", self.file(&s.file), s.line))
    }

    /// Where a row of a table read from a file stands in it, if it does.
    fn file_row(&mut self, q: &Symbol, row: &[Term]) -> Option<String> {
        if !self.rows.contains_key(q) {
            let found = self.read_rows(q).unwrap_or_default();
            self.rows.insert(q.clone(), found);
        }
        self.rows[q].get(row).map(|(file, line)| format!("{file}:{line}"))
    }

    /// The rows of a table's file with their lines, read again as the loader reads them.
    fn read_rows(&self, q: &Symbol) -> Option<BTreeMap<Vec<Term>, (String, u32)>> {
        let tf = self.prog.table_files.get(q)?;
        let declared = self.prog.sources.spots.get(&format!("table {q}"))?;
        let dir = Path::new(&self.file(&declared.file)).parent().map(Path::to_path_buf).unwrap_or_default();
        let path: PathBuf = dir.join(&tf.path);
        let columns: Vec<Column> =
            self.prog.preds.get(q)?.params.iter().map(|(_, ty)| column(ty)).collect::<Option<_>>()?;
        let format = match &tf.format {
            Some(f) => Format::parse(f)?,
            None => Format::of_path(&tf.path)?,
        };
        let declared_encoding = tf.encoding.as_deref().and_then(Encoding::parse);
        let (text, _) = decode(&std::fs::read(&path).ok()?, declared_encoding).ok()?;
        let rows = format.rows(&text, &columns, 0).ok()?;
        let shown = path.display().to_string();
        let mut out = BTreeMap::new();
        for row in rows {
            let line = row.first().map_or(0, |c| c.pos().line);
            let values: Option<Vec<Term>> = row
                .iter()
                .map(|c| streamlog_syntax::lower_value(self.prog, c).ok().map(|t| t.strip()))
                .collect();
            out.entry(values?).or_insert((shown.clone(), line));
        }
        Some(out)
    }
}

fn column(ty: &Ty) -> Option<Column> {
    Some(match ty {
        Ty::Int => Column::Int,
        Ty::Rat => Column::Rat,
        Ty::Str => Column::Str,
        Ty::Data(_, args) if args.is_empty() => Column::Constant,
        _ => return None,
    })
}

fn atom_text(printer: &mut Printer, q: &Symbol, args: &[Term]) -> String {
    if args.is_empty() {
        return q.to_string();
    }
    let args: Vec<String> = args.iter().map(|a| printer.term(a)).collect();
    format!("{q}({})", args.join(", "))
}

/// The node of the atom `q(row)` and, below it, its premises; an atom shown before is shown
/// again without its premises.
fn node(
    places: &mut Places,
    steps: &BTreeMap<(Symbol, Vec<Term>), Step>,
    printer: &mut Printer,
    shown: &mut BTreeSet<(Symbol, Vec<Term>)>,
    q: &Symbol,
    row: &[Term],
) -> Node {
    let atom = places.atom(printer, q, row);
    let key = (q.clone(), row.to_vec());
    let step = &steps[&key];
    let table = places.prog.preds.get(q).is_some_and(|s| s.kind == PredKind::Table);
    let (by, at) = if table {
        let written =
            places.prog.table_files.get(q).is_none_or(|f| f.written.iter().any(|w| w.as_slice() == row));
        let at = if written { places.spot(&format!("table {q}")) } else { places.file_row(q, row) };
        (format!("table {q}"), at)
    } else {
        let place = format!("clause {} of {}", step.clause + 1, places.written(q));
        let at = places.spot(&place);
        (place, at)
    };
    if !step.premises.is_empty() && !shown.insert(key) {
        return Node { atom, by, at, repeated: true, premises: Vec::new() };
    }
    let premises = step.premises.iter().map(|p| premise_node(places, steps, printer, shown, p)).collect();
    Node { atom, by, at, repeated: false, premises }
}

/// The node of a premise: an atom with its derivation, a built-in that holds, a negated
/// call whose atom has no row, or an aggregate with the rows its tuples come from.
fn premise_node(
    places: &mut Places,
    steps: &BTreeMap<(Symbol, Vec<Term>), Step>,
    printer: &mut Printer,
    shown: &mut BTreeSet<(Symbol, Vec<Term>)>,
    p: &Premise,
) -> Node {
    let leaf = |atom: String, by: String| Node { atom, by, at: None, repeated: false, premises: Vec::new() };
    match p {
        Premise::Atom(r, args) => node(places, steps, printer, shown, r, args),
        Premise::Test(b, args) => leaf(atom_text(printer, b, args), "built-in".into()),
        Premise::Absent(r, args) => {
            leaf(format!("¬{}", places.atom(printer, r, args)), format!("no row of {}", places.written(r)))
        }
        Premise::Aggregate(found) => {
            let Aggregated { kind, tuple, atom, args, value, members } = found;
            let vars: Vec<String> = tuple.iter().map(|z| printer.term(&Term::Var(z.clone()))).collect();
            let vars = if vars.is_empty() { String::new() } else { format!("{} ", vars.join(", ")) };
            let text = format!(
                "{}{{{vars}| {}}} = {}",
                kind.word(),
                places.atom(printer, atom, args),
                printer.term(value)
            );
            let of = places.written(atom);
            let by = match members.len() {
                _ if streamlog_core::builtin(atom.as_str()).is_some() => format!("aggregate over {of}"),
                1 => format!("aggregate over 1 row of {of}"),
                n => format!("aggregate over {n} rows of {of}"),
            };
            let premises = members.iter().map(|row| node(places, steps, printer, shown, atom, row)).collect();
            Node { atom: text, by, at: None, repeated: false, premises }
        }
    }
}

/// The lines of a tree: the atom on the left, drawn with `├─`, `└─` and `│`, and what
/// derives it in a column on the right.
fn lines(n: &Node, prefix: &str, branch: &str, out: &mut Vec<(String, String)>) {
    let mut right = n.by.clone();
    if let Some(at) = &n.at {
        right.push_str(&format!(", {at}"));
    }
    if n.repeated {
        right.push_str(" (as above)");
    }
    out.push((format!("{prefix}{branch}{}", n.atom), right));
    let inner = match branch {
        "├─ " => format!("{prefix}│  "),
        "└─ " => format!("{prefix}   "),
        _ => prefix.to_string(),
    };
    for (i, p) in n.premises.iter().enumerate() {
        let last = i + 1 == n.premises.len();
        lines(p, &inner, if last { "└─ " } else { "├─ " }, out);
    }
}

fn json(n: &Node, out: &mut String) {
    use streamlog_syntax::data::json_quote;
    out.push_str("{\"atom\": ");
    json_quote(&n.atom, out);
    out.push_str(", \"by\": ");
    json_quote(&n.by, out);
    if let Some(at) = &n.at {
        out.push_str(", \"at\": ");
        json_quote(at, out);
    }
    if n.repeated {
        out.push_str(", \"as_above\": true");
    }
    out.push_str(", \"premises\": [");
    for (i, p) in n.premises.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        json(p, out);
    }
    out.push_str("]}");
}

/// The generated predicate of the query: the one the query's file declares.
pub(crate) fn query_predicate(prog: &Program) -> Option<Symbol> {
    prog.sources
        .included
        .iter()
        .find(|(s, f)| f.as_str() == QUERY_FILE && prog.preds.contains_key(*s))
        .map(|(s, _)| s.clone())
}

/// One answer explained: the values of the query's variables in their written form (§1.2), and
/// the derivations of the query's atoms.
pub(crate) struct Answer {
    pub values: Vec<(String, String)>,
    roots: Vec<Node>,
}

/// What `explain` found.
pub(crate) enum Explained {
    /// The first answers, explained, and how many there are in all.
    Answers(Vec<Answer>, usize),
    /// No answer, and why, in a line or two.
    None(Vec<String>),
    /// The budget was spent before the fixpoint was reached.
    Budget,
    /// The caller stopped it.
    Stopped,
}

/// Why the query has no answer: an atom that matches no row, or else that each atom matches
/// rows on its own and no values satisfy them all.
fn reasons(places: &Places, stages: &Stages, q: &Symbol, printer: &mut Printer) -> Vec<String> {
    let Some(clause) = places.prog.clauses.get(q).and_then(|c| c.first()) else { return Vec::new() };
    let mut atoms = Vec::new();
    let mut at = &clause.body;
    loop {
        match at {
            Goal::True => break,
            // The query's own clause is generated from its atoms: no negation, no aggregate.
            Goal::Unify(_, _, rest) | Goal::Exists(_, _, rest) | Goal::Not(_, rest) | Goal::Agg(_, rest) => {
                at = rest
            }
            Goal::Call(c, rest) => {
                if streamlog_core::builtin(c.pred.as_str()).is_none() {
                    let args = Term::Tup(c.args.clone().into());
                    let matches = stages.get(&c.pred).map_or(0, |rows| {
                        rows.keys()
                            .filter(|r| streamlog_core::mgu(&args, &Term::Tup((*r).clone().into())).is_some())
                            .count()
                    });
                    atoms.push((
                        places.atom(printer, &c.pred, &c.args),
                        places.written(&c.pred).clone(),
                        matches,
                    ));
                }
                at = rest;
            }
        }
    }
    if let Some((text, pred, _)) = atoms.iter().find(|(_, _, m)| *m == 0) {
        return vec![format!("{text} matches no row of {pred}")];
    }
    if atoms.len() > 1 {
        let counts: Vec<String> =
            atoms.iter().map(|(t, _, m)| format!("{t}: {m} row{}", if *m == 1 { "" } else { "s" })).collect();
        return vec![format!(
            "each atom matches rows ({}), but no values satisfy them all together",
            counts.join(", ")
        )];
    }
    vec!["a test of the query fails for every row".to_string()]
}

/// The answers of a query, each explained, the first `limit` of them; within a budget of work
/// (`stages_within`).
pub(crate) fn explained(
    asked: &Specialized,
    vars: &[String],
    root: &str,
    limit: usize,
    budget: u64,
    stop: &mut dyn FnMut() -> bool,
) -> Result<Explained, String> {
    let (prog, q) = (&asked.prog, &asked.root);
    let stages = match stages_within(prog, q, budget, stop)? {
        Staged::Done(s) => s,
        Staged::Budget => return Ok(Explained::Budget),
        Staged::Stopped => return Ok(Explained::Stopped),
    };
    let mut printer = Printer::new(Style::Unicode);
    printer.anonymous = true;
    let mut answers: Vec<&Vec<Term>> = stages.get(q).map(|s| s.keys().collect()).unwrap_or_default();
    answers.sort_by(|a, b| canon_cmp(&Term::Tup((*a).clone().into()), &Term::Tup((*b).clone().into())));
    let mut places = Places { prog, instances: &asked.instances, root, rows: BTreeMap::new() };
    if answers.is_empty() {
        return Ok(Explained::None(reasons(&places, &stages, q, &mut printer)));
    }
    let mut out = Vec::new();
    for answer in answers.iter().take(limit) {
        let steps = derivations(prog, &stages, q, answer)?;
        let mut shown = BTreeSet::new();
        let top = &steps[&(q.clone(), (*answer).clone())];
        let roots: Vec<Node> = top
            .premises
            .iter()
            .map(|p| premise_node(&mut places, &steps, &mut printer, &mut shown, p))
            .collect();
        let values = vars.iter().zip(answer.iter()).map(|(x, v)| (x.clone(), printer.term(v))).collect();
        out.push(Answer { values, roots });
    }
    Ok(Explained::Answers(out, answers.len()))
}

impl Answer {
    /// The answer as text: a line with the values, if any, and the tree.
    pub fn text(&self) -> String {
        let mut out = String::new();
        if !self.values.is_empty() {
            let values: Vec<String> = self.values.iter().map(|(x, v)| format!("{x} = {v}")).collect();
            out.push_str(&values.join(", "));
            out.push('\n');
        }
        let mut rows = Vec::new();
        for r in &self.roots {
            lines(r, "", "", &mut rows);
        }
        let width = rows.iter().map(|(l, _)| l.chars().count()).max().unwrap_or(0).min(60) + 3;
        for (left, right) in rows {
            let pad = width.saturating_sub(left.chars().count()).max(2);
            out.push_str(&format!("{left}{}{right}\n", " ".repeat(pad)));
        }
        out
    }

    /// The answer as one line of JSON: `{"answer": {…}, "derivation": [node, …]}`.
    pub fn json(&self) -> String {
        let mut out = String::from("{\"answer\": {");
        for (i, (x, v)) in self.values.iter().enumerate() {
            if i > 0 {
                out.push_str(", ");
            }
            streamlog_syntax::data::json_quote(x, &mut out);
            out.push_str(": ");
            streamlog_syntax::data::json_quote(v, &mut out);
        }
        out.push_str("}, \"derivation\": [");
        for (i, r) in self.roots.iter().enumerate() {
            if i > 0 {
                out.push_str(", ");
            }
            json(r, &mut out);
        }
        out.push_str("]}");
        out
    }
}

/// The program with the sets that the clause of `q` gives as relation arguments made relation
/// parameters of `q`, at its end, and these sets.
fn with_relations(prog: &Program, q: &Symbol) -> (Program, Vec<Term>) {
    let mut out = prog.clone();
    let mut sets = Vec::new();
    let mut params = Vec::new();
    let mut relations = |atom: &mut Query| {
        for i in relation_positions(prog, &atom.pred) {
            if matches!(&atom.args[i], Term::Set(_)) && atom.args[i].is_ground() {
                let x = Var::new("#set", sets.len() as u32);
                sets.push(std::mem::replace(&mut atom.args[i], Term::Var(x.clone())));
                params.push((x, prog.preds[&atom.pred].params[i].clone()));
            }
        }
    };
    if let Some(clause) = out.clauses.get_mut(q).and_then(|c| c.first_mut()) {
        let mut at = &mut clause.body;
        loop {
            at = match at {
                Goal::True => break,
                Goal::Unify(_, _, rest) | Goal::Exists(_, _, rest) => rest,
                Goal::Call(atom, rest) | Goal::Not(atom, rest) => {
                    relations(atom);
                    rest
                }
                Goal::Agg(a, rest) => {
                    relations(&mut a.atom);
                    rest
                }
            };
        }
        clause.params.extend(params.iter().map(|(x, _)| x.clone()));
        if let Some(sig) = out.preds.get_mut(q) {
            sig.params.extend(params.into_iter().map(|(_, param)| param));
        }
    }
    (out, sets)
}

/// The query loaded with `prog`, as the predicate whose rows are its answers, if it is over
/// GPU-eligible predicates; else the message.
pub(crate) fn eligible_query(prog: &Program) -> Result<Specialized, String> {
    let q = query_predicate(prog).ok_or("internal error: the query has no predicate")?;
    let (prog, sets) = with_relations(prog, &q);
    streamlog_check::gpu_eligible(&prog, &q).map_err(|why| {
        format!(
            "explain shows derivations in ext(p), and the query is not over GPU-eligible predicates: {why}"
        )
    })?;
    specialized(&prog, &q, &sets)
}

pub fn explain(path: &str, options: &Options) -> ExitCode {
    let Some(query) = &options.query else {
        eprintln!("streamlog: explain takes a query, as `query` does: streamlog explain <file> '<query>'");
        return ExitCode::from(EX_USAGE);
    };
    let (prog, vars) = match load_source(path, Some(query), false) {
        Ok(loaded) => loaded,
        Err(code) => return code,
    };
    let asked = match eligible_query(&prog) {
        Ok(asked) => asked,
        Err(why) => {
            eprintln!("streamlog: {why}");
            return ExitCode::from(EX_USAGE);
        }
    };
    let limit = options.answers.unwrap_or(usize::MAX);
    match streamlog_core::deep(|| explained(&asked, &vars, path, limit, u64::MAX, &mut || false)) {
        Ok(Explained::Answers(answers, _)) => {
            for (n, a) in answers.iter().enumerate() {
                if options.json {
                    println!("{}", a.json());
                } else {
                    if n > 0 {
                        println!();
                    }
                    print!("{}", a.text());
                }
            }
            ExitCode::SUCCESS
        }
        Ok(Explained::None(reasons)) => {
            println!("no");
            for r in reasons {
                eprintln!("streamlog: {r}");
            }
            ExitCode::from(1)
        }
        Ok(Explained::Budget | Explained::Stopped) => unreachable!("no budget and no stop"),
        Err(why) => {
            eprint!("streamlog: internal error: {why}\n{}", crate::please_report());
            ExitCode::from(crate::EX_INTERNAL)
        }
    }
}
