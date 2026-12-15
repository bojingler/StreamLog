//! `streamlog explain <file> <query>` (docs/syntax.md, *Explanations*): why each answer of a
//! query of GPU-eligible predicates holds, as one derivation of it, the same on every run
//! and device: of least stage (a shortest proof), then by the first clause, then by the
//! least premises in `≺` (`streamlog_psi::ext::derivations`).
//!
//! The query is read as `streamlog query` reads it, into a generated predicate whose clause
//! body is the query; its answers are the rows of that predicate's `ext`, and each answer
//! is explained by the derivations of the query's atoms.

use crate::{EX_USAGE, load_source};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use streamlog_core::{PredKind, Printer, Program, Style, Symbol, Term, Ty, canon_cmp};
use streamlog_psi::ext::{Premise, Stages, Step, derivations, stages};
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
    root: &'a str,
    rows: BTreeMap<Symbol, BTreeMap<Vec<Term>, (String, u32)>>,
}

impl Places<'_> {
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
    let atom = atom_text(printer, q, row);
    let key = (q.clone(), row.to_vec());
    let step = &steps[&key];
    let table = places.prog.preds.get(q).is_some_and(|s| s.kind == PredKind::Table);
    let (by, at) = if table {
        let written =
            places.prog.table_files.get(q).is_none_or(|f| f.written.iter().any(|w| w.as_slice() == row));
        let at = if written { places.spot(&format!("table {q}")) } else { places.file_row(q, row) };
        (format!("table {q}"), at)
    } else {
        let place = format!("clause {} of {q}", step.clause + 1);
        let at = places.spot(&place);
        (place, at)
    };
    if !step.premises.is_empty() && !shown.insert(key) {
        return Node { atom, by, at, repeated: true, premises: Vec::new() };
    }
    let premises = step
        .premises
        .iter()
        .map(|p| match p {
            Premise::Atom(r, args) => node(places, steps, printer, shown, r, args),
            Premise::Test(b, args) => Node {
                atom: atom_text(printer, b, args),
                by: "built-in".into(),
                at: None,
                repeated: false,
                premises: Vec::new(),
            },
        })
        .collect();
    Node { atom, by, at, repeated: false, premises }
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
fn query_predicate(prog: &Program) -> Option<Symbol> {
    prog.sources
        .included
        .iter()
        .find(|(s, f)| f.as_str() == QUERY_FILE && prog.preds.contains_key(*s))
        .map(|(s, _)| s.clone())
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
    let Some(q) = query_predicate(&prog) else {
        eprintln!("streamlog: internal error: the query has no predicate");
        return ExitCode::from(crate::EX_INTERNAL);
    };
    if let Err(why) = streamlog_check::gpu_eligible(&prog, &q) {
        eprintln!(
            "streamlog: explain shows derivations in ext(p), and the query is not over GPU-eligible predicates: {why}"
        );
        return ExitCode::from(EX_USAGE);
    }
    streamlog_core::deep(|| run(&prog, &q, &vars, path, options))
}

fn run(prog: &Program, q: &Symbol, vars: &[String], path: &str, options: &Options) -> ExitCode {
    let stages: Stages = match stages(prog, q) {
        Ok(s) => s,
        Err(why) => {
            eprintln!("streamlog: internal error: {why}");
            return ExitCode::from(crate::EX_INTERNAL);
        }
    };
    let mut answers: Vec<&Vec<Term>> = stages.get(q).map(|s| s.keys().collect()).unwrap_or_default();
    answers.sort_by(|a, b| canon_cmp(&Term::Tup((*a).clone()), &Term::Tup((*b).clone())));
    if answers.is_empty() {
        println!("no");
        return ExitCode::from(1);
    }
    let mut printer = Printer::new(Style::Unicode);
    printer.lists = true;
    let mut places = Places { prog, root: path, rows: BTreeMap::new() };
    for (n, answer) in answers.iter().take(options.answers.unwrap_or(usize::MAX)).enumerate() {
        let steps = match derivations(prog, &stages, q, answer) {
            Ok(s) => s,
            Err(why) => {
                eprintln!("streamlog: internal error: {why}");
                return ExitCode::from(crate::EX_INTERNAL);
            }
        };
        let mut shown = BTreeSet::new();
        let top = &steps[&(q.clone(), (*answer).clone())];
        let roots: Vec<Node> = top
            .premises
            .iter()
            .map(|p| match p {
                Premise::Atom(r, args) => node(&mut places, &steps, &mut printer, &mut shown, r, args),
                Premise::Test(b, args) => Node {
                    atom: atom_text(&mut printer, b, args),
                    by: "built-in".into(),
                    at: None,
                    repeated: false,
                    premises: Vec::new(),
                },
            })
            .collect();
        let values: Vec<String> =
            vars.iter().zip(answer.iter()).map(|(x, v)| format!("{x} = {}", printer.term(v))).collect();
        if options.json {
            let mut out = String::from("{\"answer\": {");
            for (i, (x, v)) in vars.iter().zip(answer.iter()).enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                streamlog_syntax::data::json_quote(x, &mut out);
                out.push_str(": ");
                streamlog_syntax::data::json_quote(&printer.term(v), &mut out);
            }
            out.push_str("}, \"derivation\": [");
            for (i, r) in roots.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                json(r, &mut out);
            }
            out.push_str("]}");
            println!("{out}");
            continue;
        }
        if n > 0 {
            println!();
        }
        if !values.is_empty() {
            println!("{}", values.join(", "));
        }
        let mut rows = Vec::new();
        for r in &roots {
            lines(r, "", "", &mut rows);
        }
        let width = rows.iter().map(|(l, _)| l.chars().count()).max().unwrap_or(0).min(60) + 3;
        for (left, right) in rows {
            let pad = width.saturating_sub(left.chars().count()).max(2);
            println!("{left}{}{right}", " ".repeat(pad));
        }
    }
    ExitCode::SUCCESS
}
