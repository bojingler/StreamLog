//! `streamlog plan <file> <query>` and `run --bulk-report` (docs/reference/queries.md, *Plans*): how
//! the bulk engine evaluates `ext(p)` (`streamlog_delta::datalog`), and what it did. The
//! derived predicates are evaluated by components, each after those it reads; a rule is
//! evaluated atom after atom, each atom selecting its rows and joined to the rows so far on
//! the variables they share, a test applied once its variables are bound; from the second
//! round on, a rule of a recursive component is evaluated once for each atom on a predicate
//! of its component, that atom reading the rows the last round added. There is no
//! optimizer: the atoms are taken in the order they are written.

use crate::ways::{BY_INDEX, BY_ROWS, DENSE, EACH_VALUE};
use crate::{EX_UNAVAILABLE, EX_USAGE, load_source};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::process::ExitCode;
use std::time::Duration;
use streamlog_core::{Printer, Program, Style, Symbol};
use streamlog_delta::Tuples;
use streamlog_delta::datalog::{Atom, Evaluation, Rules, Slot, computed_of, test_of};
use streamlog_syntax::QUERY_FILE;

#[derive(Default)]
pub struct Options {
    pub query: Option<String>,
    pub device: Option<String>,
}

fn time(d: Duration) -> String {
    let us = d.as_secs_f64() * 1e6;
    if us < 1000.0 {
        format!("{us:.0} µs")
    } else if us < 1e6 {
        format!("{:.2} ms", us / 1000.0)
    } else {
        format!("{:.2} s", us / 1e6)
    }
}

fn inferences(n: u64) -> String {
    if n == 1 { "1 inference".into() } else { format!("{n} inferences") }
}

fn atom_text(printer: &mut Printer, atom: &Atom) -> String {
    let not = if atom.negated { "¬" } else { "" };
    let mut slot = |s: &Slot| match s {
        Slot::Var(v) => format!("x{}", v + 1),
        Slot::Const(c) => printer.term(c),
    };
    let text = if atom.args.is_empty() {
        format!("{not}{}", atom.pred)
    } else {
        let args: Vec<String> = atom.args.iter().map(&mut slot).collect();
        format!("{not}{}({})", atom.pred, args.join(", "))
    };
    match &atom.aggregate {
        None => text,
        Some(a) => {
            let word = ["count", "sum", "min", "max"][a.op as usize % 4];
            let tuple: Vec<String> = a.tuple.iter().map(|v| format!("x{}", v + 1)).collect();
            format!("{} = {word}{{{} | {text}}}", slot(&a.result), tuple.join(", "))
        }
    }
}

/// What the engine does with each atom of a rule, in order.
fn steps(
    printer: &mut Printer,
    body: &[Atom],
    component: &BTreeSet<&Symbol>,
    rules: &Rules,
) -> Vec<(String, String)> {
    // Where an atom outside the component reads its rows.
    let source = |p: &Symbol| {
        if rules.computed.contains(p) {
            "a table computed at load on the CPU (values the device does not compute)"
        } else if rules.tables.contains_key(p) {
            "a table"
        } else {
            "complete, from an earlier component"
        }
    };
    let mut bound: BTreeSet<usize> = BTreeSet::new();
    let mut relations = 0;
    let mut out = Vec::new();
    for atom in body {
        let text = atom_text(printer, atom);
        let vars: Vec<usize> =
            atom.args.iter().filter_map(|s| if let Slot::Var(v) = s { Some(*v) } else { None }).collect();
        if test_of(&atom.pred).is_some() {
            let names: Vec<String> = vars.iter().map(|v| format!("x{}", v + 1)).collect();
            out.push((
                text,
                format!(
                    "test, applied once {} {} bound",
                    names.join(" and "),
                    if names.len() == 1 { "is" } else { "are" }
                ),
            ));
            continue;
        }
        if atom.negated {
            let names: Vec<String> = vars.iter().map(|v| format!("x{}", v + 1)).collect();
            let on = if names.is_empty() { "no variable".to_string() } else { names.join(", ") };
            let from = source(&atom.pred);
            out.push((text, format!("anti-join on {on}: keeps the rows that match no row; {from}")));
            continue;
        }
        if computed_of(&atom.pred).is_some() {
            let what = match &atom.args[2] {
                Slot::Var(v) if !bound.contains(v) => {
                    bound.insert(*v);
                    format!("x{} computed per row", v + 1)
                }
                _ => "computed per row and compared".to_string(),
            };
            out.push((text, format!("{what} (arith; a row that divides by zero goes)")));
            continue;
        }
        if let Some(a) = &atom.aggregate {
            let group: Vec<String> =
                vars.iter().filter(|v| !a.tuple.contains(v)).map(|v| format!("x{}", v + 1)).collect();
            let by = if group.is_empty() {
                "to one value".to_string()
            } else {
                format!("per {}", group.join(", "))
            };
            let zero = if a.op < 2 { ", 0 where no row matches" } else { "" };
            let from = source(&atom.pred);
            if let Slot::Var(v) = &a.result {
                bound.insert(*v);
            }
            out.push((text, format!("reduce {by} over distinct tuples{zero}, then join; {from}")));
            continue;
        }
        let mut what = Vec::new();
        let constants: Vec<String> = atom
            .args
            .iter()
            .enumerate()
            .filter_map(|(i, s)| match s {
                Slot::Const(c) => Some(format!("column {} = {}", i + 1, printer.term(c))),
                Slot::Var(_) => None,
            })
            .collect();
        let mut seen: BTreeMap<usize, usize> = BTreeMap::new();
        let mut repeated = Vec::new();
        for (i, s) in atom.args.iter().enumerate() {
            if let Slot::Var(v) = s {
                match seen.get(v) {
                    Some(first) => repeated.push(format!("column {} = column {}", i + 1, first + 1)),
                    None => {
                        seen.insert(*v, i);
                    }
                }
            }
        }
        let selections: Vec<String> = constants.into_iter().chain(repeated).collect();
        if !selections.is_empty() {
            what.push(format!("select {}", selections.join(", ")));
        }
        let shared: Vec<String> =
            seen.keys().filter(|v| bound.contains(v)).map(|v| format!("x{}", v + 1)).collect();
        let op = if relations == 0 {
            "scan".to_string()
        } else if shared.is_empty() {
            "product with the rows so far".to_string()
        } else {
            format!("join on {}", shared.join(", "))
        };
        what.insert(0, op);
        if component.contains(&atom.pred) {
            what.push("of this component: from round 2, the rows the last round added".to_string());
        } else {
            what.push(source(&atom.pred).to_string());
        }
        relations += 1;
        bound.extend(vars);
        out.push((text, what.join("; ")));
    }
    out
}

/// The plan of the rules and the report of their evaluation, as text: the components in
/// the order they were evaluated, each with its rules and their steps, and its rounds.
pub fn report(
    prog: &Program,
    root: &str,
    rules: &Rules,
    origins: &[(Symbol, usize)],
    evaluation: &Evaluation,
    device: &str,
) -> String {
    let mut printer = Printer::new(Style::Unicode);
    let mut out = String::new();
    let spot = |place: &str| {
        prog.sources
            .spots
            .get(place)
            .map(|s| format!(", {}:{}", if s.file.is_empty() { root } else { s.file.as_str() }, s.line))
    };
    let shown_name = |p: &Symbol| {
        if prog.sources.included.get(p).is_some_and(|f| f == QUERY_FILE) {
            format!("the query ({p})")
        } else {
            p.to_string()
        }
    };
    let n = evaluation.components.len();
    if n == 0 {
        let rows: usize = evaluation.ext.values().map(Tuples::len).sum();
        if evaluation.ext.is_empty() {
            let _ = writeln!(
                out,
                "{device}: nothing to compute at load; what the queries ask of sets that tasks hold is \
                 computed when they ask (`run --counters` counts it)"
            );
            return out;
        }
        let _ = writeln!(
            out,
            "{device}: {rows} rows derived by the definition, the iteration of T_p, which counts no rounds"
        );
        return out;
    }
    let (mut rounds, mut started) = (0, Duration::ZERO);
    for (c, component) in evaluation.components.iter().enumerate() {
        let members: BTreeSet<&Symbol> = component.preds.iter().collect();
        let own: Vec<usize> =
            (0..rules.rules.len()).filter(|i| members.contains(&rules.rules[*i].head.pred)).collect();
        let recursive = members.len() > 1
            || own
                .iter()
                .any(|i| rules.rules[*i].body.iter().any(|a| !a.negated && members.contains(&a.pred)));
        let names: Vec<String> = component.preds.iter().map(shown_name).collect();
        let _ = writeln!(
            out,
            "component {} of {n}{}: {}",
            c + 1,
            if recursive { ", recursive" } else { "" },
            names.join(", ")
        );
        // The dense plan (A8): its rounds are products of bit matrices, not the joins below.
        if let Some(dense) = &component.dense {
            let size = dense.n;
            let after = match dense.from {
                1 => "after the first round".to_string(),
                rounds => format!("after round {rounds}"),
            };
            let product = match dense.products.as_str() {
                "" => "computed on the host, from the bits of its first matrix".to_string(),
                devices => format!("`product` on {devices}"),
            };
            let _ = writeln!(
                out,
                "  {DENSE}, n = {size}: {after}, each round is a product of bit matrices of {size} constants ({product}), the rows that are not new removed on the host",
            );
        }
        // The rounds after the first in one go, value by value.
        if let Some(apart) = component.apart {
            let (which, values) = (["first", "second"][apart.argument], apart.values);
            let _ = writeln!(
                out,
                "  {EACH_VALUE}: after the first round, all others for one value of the {which} argument after the other, on the host; {values} values have rows; every recursive rule keeps this argument, so nothing is sorted or merged (the time of round 2 is that of all rounds after the first)",
            );
        }
        // The rounds as the joins would have them, without a join.
        if component.by_rows {
            let _ = writeln!(
                out,
                "  {BY_ROWS}: from the round on where the joins took too long for what they found, or would have by a sample, or had no memory for it, the new rows of each round are found on the host, one first argument after the other; every recursive rule is a chain of atoms with two arguments, so nothing is sorted or merged",
            );
        }
        // The same without a derived row that is not new.
        if component.by_index && !recursive {
            let _ = writeln!(
                out,
                "  {BY_INDEX}: the joins would have too many pairs, and derive most rows many times; so each rule goes through the rows of one atom and looks the others up, on the host, and a row that is derived again is dropped at once",
            );
        } else if component.by_index {
            let _ = writeln!(
                out,
                "  {BY_INDEX}: from the round on where the joins took too long for what they found, or would have by a sample, or had no memory for it, each rule goes through the new rows of one atom and looks the others up, on the host; a derived row that is there already is dropped at once, so nothing is sorted or merged",
            );
        }
        for i in own {
            let rule = &rules.rules[i];
            let (p, index) = &origins[i];
            let query = prog.sources.included.get(p).is_some_and(|f| f == QUERY_FILE);
            let place = format!("clause {} of {p}", index + 1);
            let label = if query {
                "the query".to_string()
            } else {
                format!("{place}{}", spot(&place).unwrap_or_default())
            };
            let body: Vec<String> = rule.body.iter().map(|a| atom_text(&mut printer, a)).collect();
            let own_atoms = rule.body.iter().filter(|a| !a.negated && members.contains(&a.pred)).count();
            let when = match own_atoms {
                0 if recursive => " (round 1 only: it reads no predicate of its component)",
                0 | 1 => "",
                _ => " (from round 2 once for each atom of its component, that atom reading the new rows)",
            };
            let _ = writeln!(
                out,
                "  {label}: {} :- {}{when}",
                atom_text(&mut printer, &rule.head),
                body.join(", ")
            );
            let steps = steps(&mut printer, &rule.body, &members, rules);
            let width = steps.iter().map(|(t, _)| t.chars().count()).max().unwrap_or(0) + 2;
            for (k, (text, what)) in steps.iter().enumerate() {
                let pad = width - text.chars().count();
                let _ = writeln!(out, "    {}. {text}{}{what}", k + 1, " ".repeat(pad));
            }
        }
        let mut total: BTreeMap<&Symbol, usize> = BTreeMap::new();
        for (r, round) in component.rounds.iter().enumerate() {
            let added: Vec<String> = round
                .added
                .iter()
                .map(|(p, a)| {
                    let t = total.entry(p).or_default();
                    *t += a;
                    format!("{p} +{a} ({t})")
                })
                .collect();
            let _ = writeln!(
                out,
                "  round {}: {}; {}; {}",
                r + 1,
                added.join(", "),
                inferences(round.inferences),
                time(round.time)
            );
            started += round.time;
        }
        rounds += component.rounds.len();
    }
    let rows: usize = evaluation.ext.values().map(Tuples::len).sum();
    let _ = writeln!(
        out,
        "{device}: {n} component{}, {rounds} rounds, {rows} rows derived, {}, {}",
        if n == 1 { "" } else { "s" },
        inferences(evaluation.inferences),
        time(started)
    );
    out
}

/// The rules of the predicates that `p` reaches, with their clauses.
fn restricted(prog: &Program, p: &Symbol) -> Result<(Rules, Vec<(Symbol, usize)>), String> {
    let (all, origins) = streamlog_pim::tabled::rules_with_origins(prog)?;
    let reach = streamlog_check::reach(prog, p);
    let mut rules = Rules {
        tables: all.tables.into_iter().filter(|(q, _)| reach.contains(q)).collect(),
        arity: all.arity.into_iter().filter(|(q, _)| reach.contains(q)).collect(),
        computed: all.computed.into_iter().filter(|q| reach.contains(q)).collect(),
        types: all.types.into_iter().filter(|(q, _)| reach.contains(q)).collect(),
        ..Rules::default()
    };
    let mut kept = Vec::new();
    for (rule, origin) in all.rules.into_iter().zip(origins) {
        if reach.contains(&rule.head.pred) {
            rules.rules.push(rule);
            kept.push(origin);
        }
    }
    Ok((rules, kept))
}

pub fn plan(path: &str, options: &Options) -> ExitCode {
    let Some(query) = &options.query else {
        eprintln!("streamlog: plan takes a query, as `query` does: streamlog plan <file> '<query>'");
        return ExitCode::from(EX_USAGE);
    };
    let device = options.device.as_deref().unwrap_or("cores");
    if let Err(why) = streamlog_devices::usable(device) {
        eprintln!("streamlog: the device `{device}` cannot be used: {why}");
        return ExitCode::from(EX_UNAVAILABLE);
    }
    let (prog, _) = match load_source(path, Some(query), false) {
        Ok(loaded) => loaded,
        Err(code) => return code,
    };
    let Some(q) = prog
        .sources
        .included
        .iter()
        .find(|(s, f)| f.as_str() == QUERY_FILE && prog.preds.contains_key(*s))
        .map(|(s, _)| s.clone())
    else {
        eprint!("streamlog: internal error: the query has no predicate\n{}", crate::please_report());
        return ExitCode::from(crate::EX_INTERNAL);
    };
    if let Err(why) = streamlog_check::gpu_eligible(&prog, &q) {
        eprintln!(
            "streamlog: plan shows the evaluation of ext(p), and the query is not over GPU-eligible predicates: {why}"
        );
        return ExitCode::from(EX_USAGE);
    }
    if streamlog_check::reaches_relation_positions(&prog, &q) {
        eprintln!(
            "streamlog: the query is over predicates with relation positions (specification v0.12), whose extensions depend on the sets of each query: they are computed when a query asks, on the device of the run, and plan shows the evaluation of ext(p) at load"
        );
        return ExitCode::from(EX_USAGE);
    }
    let evaluated = restricted(&prog, &q).map(|(rules, origins)| {
        match streamlog_devices::extensions(device, &rules) {
            Ok(evaluation) => report(&prog, path, &rules, &origins, &evaluation, device),
            // What a run does then is the answer: numbers beyond 32 bits, for example, are for no device.
            Err(why) => format!(
                "the device `{device}` does not compute this: {why}; a run computes it on the CPU, which has no rounds to show\n"
            ),
        }
    });
    match evaluated {
        Ok(text) => {
            print!("{text}");
            ExitCode::SUCCESS
        }
        Err(why) => {
            eprintln!("streamlog: the evaluation failed: {why}");
            ExitCode::from(crate::EX_INTERNAL)
        }
    }
}
