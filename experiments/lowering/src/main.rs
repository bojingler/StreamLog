//! Writes programs in a neutral form, the abstract syntax of Section 1 of the specification as JSON, and the verdicts of our checker apart from them.
//!
//! usage: lowering <conformance directory> <skills directory> <output directory> <number of hidden programs> [<first seed>]
//!        lowering judge <directory>: our verdict on each program in the neutral form, as it is and after it was written and read again in the formal syntax
//!        lowering runs <conformance directory> <skills directory> <output directory> <number of hidden programs> <first seed>: programs with every trace that they may show
//!        lowering builtins <number for each> <seed>: calls of every built-in and 20 times as many problems of unification, for what is proven in Lean
//!        lowering searches <conformance directory> <skills directory> <number of random programs> <seed>: queries of programs with their answers, for the search that is proven in Lean
//!        lowering schedules <conformance directory> <skills directory> <number of random programs> <seed>: runs with their steps, for the checker of traces that is proven in Lean
//!        lowering explored <conformance directory> <skills directory> <number of random programs> <seed>: programs with every trace that they may show, for the explorer that is proven in Lean
//!        lowering whole <program> [<most states>]: one program with every trace that it may show, for the same explorer
//!        lowering checked <conformance directory> <skills directory> <number of random programs> <seed>: programs with the verdict of our checker, for the one that is proven in Lean
//!        lowering record <program> <record>: a run of the parallel runtime that `streamlog run --record` wrote down, for the same checker
//!        lowering traces <directory>: every trace of each case of it; lowering probe <directory>: whether programs of somebody else do what their writer expects

mod built;
mod read;
mod runs;
mod schedules;
mod searches;

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::path::Path;
use streamlog_check::{CallInstance, Checker, Delta, Gamma, Obligations};
use streamlog_core::*;
use streamlog_gen::edits::{EditRng, edit, over_random_types};
use streamlog_gen::sources::{conformance, fenced};
use streamlog_syntax::Syntax;

fn q(s: &str) -> String {
    let mut out = String::from("\"");
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            c if c < ' ' => {
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out + "\""
}

fn list<T>(items: impl IntoIterator<Item = T>, f: impl FnMut(T) -> String) -> String {
    format!("[{}]", items.into_iter().map(f).collect::<Vec<_>>().join(","))
}

fn ty(t: &Ty) -> String {
    match t {
        Ty::Int => r#"{"type":"int"}"#.into(),
        Ty::Rat => r#"{"type":"rat"}"#.into(),
        Ty::Str => r#"{"type":"string"}"#.into(),
        Ty::Data(d, args) => {
            format!(r#"{{"type":"data","name":{},"args":{}}}"#, q(d.as_str()), list(args, ty))
        }
        Ty::Param(a, free) => format!(r#"{{"type":"param","name":{},"name_free":{free}}}"#, q(a.as_str())),
        Ty::Ch(ends, msg) => {
            format!(
                r#"{{"type":"{}","payload":{},"promises":{}}}"#,
                ends.word(),
                ty(&msg[0]),
                list(&msg[1..], ty)
            )
        }
        Ty::Fut(t) => format!(r#"{{"type":"fut","of":{}}}"#, ty(t)),
        Ty::Set(t) => format!(r#"{{"type":"set","of":{}}}"#, ty(t)),
        Ty::Meta(_) => unreachable!("an unknown of the checker in a program as written"),
    }
}

fn var(x: &Var) -> String {
    q(&if x.id == 0 { x.base.to_string() } else { format!("{}#{}", x.base, x.id) })
}

/// A binder inside another one of the same name is another channel or future, and has its number in writing, as a variable has.
fn name(n: &Name) -> String {
    match n {
        Name::Bound(base, id) if *id > 0 => q(&format!("{base}#{id}")),
        n => q(&n.to_string()),
    }
}

fn term(t: &Term) -> String {
    match t {
        Term::Var(x) => format!(r#"{{"term":"var","name":{}}}"#, var(x)),
        Term::Int(n) => format!(r#"{{"term":"int","value":"{n}"}}"#),
        Term::Rat(r) => format!(r#"{{"term":"rat","value":"{r}"}}"#),
        Term::Str(s) => format!(r#"{{"term":"string","value":{}}}"#, q(s)),
        Term::Ctor(c, args) => {
            format!(
                r#"{{"term":"con","name":{},"args":{}}}"#,
                q(c.name.as_str()),
                list(args.as_slice(), term)
            )
        }
        Term::Name(n) => format!(r#"{{"term":"name","name":{}}}"#, name(n)),
        Term::End(n, pole) => {
            let pole = if *pole == Pole::Send { "send" } else { "receive" };
            format!(r#"{{"term":"end","name":{},"pole":"{pole}"}}"#, name(n))
        }
        Term::Set(items) => format!(r#"{{"term":"set","elements":{}}}"#, list(items.iter(), term)),
        Term::Tup(args) => format!(r#"{{"term":"tuple","args":{}}}"#, list(args.as_slice(), term)),
        Term::Asc(a) => format!(r#"{{"term":"ascription","of":{},"as":{}}}"#, term(&a.0), ty(&a.1)),
    }
}

fn query(p: &Query) -> String {
    format!(r#"{{"predicate":{},"args":{}}}"#, q(p.pred.as_str()), list(&p.args, term))
}

/// The steps of a pure goal one after the other; each ends with `0`.
fn goal(g: &Goal) -> String {
    let (mut g, mut out) = (g, Vec::new());
    loop {
        let (step, rest) = match g {
            Goal::True => return format!("[{}]", out.join(",")),
            Goal::Unify(a, b, rest) => {
                (format!(r#"{{"goal":"unify","left":{},"right":{}}}"#, term(a), term(b)), rest)
            }
            Goal::Call(p, rest) => (format!(r#"{{"goal":"call","query":{}}}"#, query(p)), rest),
            Goal::Not(p, rest) => (format!(r#"{{"goal":"not","query":{}}}"#, query(p)), rest),
            Goal::Exists(x, t, rest) => {
                (format!(r#"{{"goal":"exists","variable":{},"type":{}}}"#, var(x), ty(t)), rest)
            }
            Goal::Agg(a, rest) => {
                let tuple = list(&a.tuple, |(x, t)| format!(r#"{{"variable":{},"type":{}}}"#, var(x), ty(t)));
                let agg = a.kind.word();
                let step = format!(
                    r#"{{"goal":"aggregate","aggregate":"{agg}","destination":{},"tuple":{tuple},"query":{}}}"#,
                    term(&a.dest),
                    query(&a.atom)
                );
                (step, rest)
            }
        };
        out.push(step);
        g = rest;
    }
}

fn cap(c: &Cap) -> String {
    match c {
        Cap::Fut(n) => format!(r#"{{"capability":"future","name":{}}}"#, name(n)),
        Cap::Var(x) => format!(r#"{{"capability":"variable","name":{}}}"#, var(x)),
    }
}

fn actual(a: &Actual) -> String {
    match a {
        Actual::Term(t) => term(t),
        Actual::Cap(c) => cap(c),
    }
}

fn action(a: &Action) -> String {
    let call = |kind: &str, p: &Symbol, args: &[Actual]| {
        format!(r#""action":"{kind}","procedure":{},"args":{}"#, q(p.as_str()), list(args, actual))
    };
    let body = match a {
        Action::Send(k, v, caps) => {
            format!(
                r#""action":"send","channel":{},"value":{},"capabilities":{}"#,
                term(k),
                term(v),
                list(caps, cap)
            )
        }
        Action::Recv(k, x, caps) => {
            format!(
                r#""action":"receive","channel":{},"variable":{},"promises":{}"#,
                term(k),
                var(x),
                list(caps, var)
            )
        }
        Action::Unify(a, b) => format!(r#""action":"unify","left":{},"right":{}"#, term(a), term(b)),
        Action::Bind(c, t) => format!(r#""action":"resolve","promise":{},"value":{}"#, cap(c), term(t)),
        Action::Wait(k, x) => format!(r#""action":"wait","future":{},"variable":{}"#, term(k), var(x)),
        Action::Call(p, args) => call("call", p, args),
        Action::Spawn(p, args) => call("spawn", p, args),
        Action::Group(w, p, args) => format!(r#"{},"outcome":{}"#, call("group", p, args), cap(w)),
        Action::Once(p) => format!(r#""action":"once","query":{}"#, query(p)),
        Action::All(kind, dest, template, p) => {
            let form = match kind {
                AllKind::Dfs => "all",
                AllKind::Tabled => "tabled all",
                AllKind::Gpu => "@gpu all",
            };
            format!(
                r#""action":"all","form":"{form}","destination":{},"template":{},"query":{}"#,
                term(dest),
                term(template),
                query(p)
            )
        }
    };
    format!("{{{body}}}")
}

fn process(p: &Proc) -> String {
    match p {
        Proc::Nil => r#"{"process":"0"}"#.into(),
        Proc::Act(a, rest) => format!(r#"{{"process":"act","act":{},"then":{}}}"#, action(a), process(rest)),
        Proc::If(c, a, b) => {
            format!(r#"{{"process":"if","query":{},"then":{},"else":{}}}"#, query(c), process(a), process(b))
        }
        Proc::Par(a, b) => format!(r#"{{"process":"par","left":{},"right":{}}}"#, process(a), process(b)),
        Proc::On(k, x, ps, a, b) => format!(
            r#"{{"process":"on","channel":{},"variable":{},"promises":{},"then":{},"else":{}}}"#,
            term(k),
            var(x),
            list(ps, var),
            process(a),
            process(b)
        ),
        Proc::NewChan(n, msg, capacity, rest) => format!(
            r#"{{"process":"new channel","name":{},"payload":{},"promises":{},"capacity":{capacity},"in":{}}}"#,
            name(n),
            ty(&msg.value),
            list(&msg.caps, ty),
            process(rest)
        ),
        Proc::NewFut(n, t, rest) => {
            format!(
                r#"{{"process":"new future","name":{},"type":{},"in":{}}}"#,
                name(n),
                ty(t),
                process(rest)
            )
        }
        Proc::Exists(x, t, rest) => {
            format!(r#"{{"process":"exists","variable":{},"type":{},"in":{}}}"#, var(x), ty(t), process(rest))
        }
    }
}

fn mode(m: Mode) -> &'static str {
    if m == Mode::In { "+" } else { "-" }
}

/// The program, if it uses nothing beyond Section 1: no operator notation, no included file, no table from a file.
fn program(p: &Program) -> Option<String> {
    let beyond = p.has_notation() || !p.sources.includes.is_empty() || !p.table_files.is_empty();
    (!beyond).then(|| core(p))
}

/// The program in the neutral form: as it is written, or, once the checker has gone over it, with operator notation expanded and what it includes in its place.
fn core(p: &Program) -> String {
    let p = p.as_written();
    let datas = list(p.datas.iter().filter(|d| !d.is_prelude()), |d| {
        let params =
            list(&d.params, |(a, free)| format!(r#"{{"name":{},"name_free":{free}}}"#, q(a.as_str())));
        let alts = list(&d.alts, |(c, args)| {
            format!(r#"{{"constructor":{},"args":{}}}"#, q(c.as_str()), list(args, ty))
        });
        format!(r#"{{"name":{},"parameters":{params},"alternatives":{alts}}}"#, q(d.name.as_str()))
    });
    let ext = list(&p.ext, |(c, t)| format!(r#"{{"name":{},"type":{}}}"#, q(c.as_str()), ty(t)));
    let pure = |kind: PredKind| p.preds.iter().filter(move |(_, sig)| sig.kind == kind);
    let params =
        |sig: &PredSig| list(&sig.params, |(m, t)| format!(r#"{{"mode":"{}","type":{}}}"#, mode(*m), ty(t)));
    let preds = list(pure(PredKind::Pred), |(n, sig)| {
        let clauses = list(p.clauses.get(n).into_iter().flatten(), |c| {
            format!(r#"{{"parameters":{},"body":{}}}"#, list(&c.params, var), goal(&c.body))
        });
        format!(r#"{{"name":{},"signature":{},"clauses":{clauses}}}"#, q(n.as_str()), params(sig))
    });
    let tables = list(pure(PredKind::Table), |(n, sig)| {
        let rows = p.tables.get(n).map_or("[]".into(), |t| list(0..t.len(), |i| list(t.row(i).iter(), term)));
        format!(r#"{{"name":{},"signature":{},"rows":{rows}}}"#, q(n.as_str()), params(sig))
    });
    let procs = list(&p.procs, |(n, sig)| {
        let params = list(&sig.params, |t| match t {
            ParamTy::Val(m, t) => format!(r#"{{"mode":"{}","type":{}}}"#, mode(*m), ty(t)),
            ParamTy::Prom(t) => format!(r#"{{"promise":{}}}"#, ty(t)),
        });
        let clauses = list(p.proc_clauses.get(n).into_iter().flatten(), |c| {
            format!(r#"{{"parameters":{},"body":{}}}"#, list(&c.params, var), process(&c.body))
        });
        format!(r#"{{"name":{},"signature":{params},"clauses":{clauses}}}"#, q(n.as_str()))
    });
    format!(
        "{{\n\"data\":{datas},\n\"ext\":{ext},\n\"predicates\":{preds},\n\"tables\":{tables},\n\"procedures\":{procs},\n\"main\":{}\n}}\n",
        process(&p.main)
    )
}

/// The type instance at each call of a polymorphic predicate or procedure, which our checker has found: for each clause and for the initial process, in the order in
/// which the calls stand. The neutral form does not say it, since nobody has to believe it: whoever reads it can check it.
fn instances(p: &Program) -> String {
    let p = p.as_written();
    let checker = Checker::new(p);
    let written = |calls: Result<Vec<CallInstance>, String>| {
        list(calls.unwrap_or_default(), |c| {
            list(c.sigma, |((a, free), t)| {
                format!(r#"{{"name":{},"name_free":{free},"type":{}}}"#, q(a.as_str()), ty(&t))
            })
        })
    };
    let ground = |m: Mode| m == Mode::In;
    let preds = list(&p.clauses, |(n, clauses)| {
        // A program that is refused may have clauses without a declaration; then there is nothing to say.
        let sig = p.preds.get(n).map_or(&[][..], |s| &s.params);
        let of = list(clauses, |c| {
            let head = || c.params.iter().zip(sig);
            let gamma: Gamma = head().map(|(x, (m, t))| (x.clone(), (t.clone(), ground(*m)))).collect();
            let open: Obligations =
                head().filter(|(_, (m, _))| !ground(*m)).map(|(x, _)| x.clone()).collect();
            written(checker.unit_goal(&open, &gamma, &Delta::new(), &c.body))
        });
        format!(r#"{{"name":{},"clauses":{of}}}"#, q(n.as_str()))
    });
    let procs = list(&p.proc_clauses, |(n, clauses)| {
        let of = list(clauses, |c| {
            let (mut gamma, mut open, mut promises) = (Gamma::new(), Obligations::new(), BTreeMap::new());
            for (x, param) in c.params.iter().zip(p.procs.get(n).map_or(&[][..], |s| &s.params)) {
                match param {
                    ParamTy::Val(m, t) => {
                        gamma.insert(x.clone(), (t.clone(), ground(*m)));
                        if !ground(*m) {
                            open.insert(x.clone());
                        }
                    }
                    ParamTy::Prom(t) => {
                        promises.insert(x.clone(), t.clone());
                    }
                }
            }
            written(checker.unit_proc(&open, &gamma, &p.delta0(), &promises, &c.body).map(|(_, calls)| calls))
        });
        format!(r#"{{"name":{},"clauses":{of}}}"#, q(n.as_str()))
    });
    let main = checker.unit_proc(&Obligations::new(), &Gamma::new(), &p.delta0(), &BTreeMap::new(), &p.main);
    format!(
        r#"{{"predicates":{preds},"procedures":{procs},"main":{}}}"#,
        written(main.map(|(_, calls)| calls))
    )
}

/// The program of a text in the neutral form, if the checker accepts it: whatever notation it uses.
fn lowered(mut p: Program) -> Option<String> {
    streamlog_check::elaborate(&mut p).ok()?;
    Some(core(&p))
}

/// Whether the program asks a bulk query: the reference machine computes the whole extensions for it, when it is made, and takes its time.
fn bulk(form: &str) -> bool {
    form.contains(r#""form":"tabled all""#) || form.contains(r#""form":"@gpu all""#)
}

/// The program in the neutral form, and why our checker refuses it, if it does.
fn judged(text: &str, syntax: Syntax) -> Option<(String, Option<String>)> {
    let mut p = streamlog_syntax::load(text, syntax).ok()?;
    let form = program(&p)?;
    let why = streamlog_check::elaborate(&mut p).err().map(|errors| errors[0].to_string());
    Some((form, why))
}

/// `checked <conformance> <skills> <count> <seed>`: programs with the verdict of our checker, for the one that is proven in Lean: those of the suite, the cases to be refused
/// among them, of the skills and of `examples/`, and `count` more, most of them edited at random, so that about half are refused.
fn checked(cases: &Path, skills: &Path, count: u64, seed: u64) {
    let mut sources: Vec<(String, Syntax, String)> = conformance(cases)
        .into_iter()
        .chain(conformance(&cases.join("coverage")))
        .chain(fenced(skills))
        .filter(|s| !s.includes_files() && !s.is_large())
        .map(|s| (s.name, if s.kl1 { Syntax::Kl1 } else { Syntax::Formal }, s.text))
        .collect();
    let corpus = sources.len();
    let mut files: Vec<_> =
        std::fs::read_dir(cases.join("../examples")).unwrap().map(|f| f.unwrap().path()).collect();
    files.sort();
    for file in files {
        if file.extension().is_some_and(|e| e == "kl1" || e == "sl") {
            let text = std::fs::read_to_string(&file).unwrap();
            let name = file.to_string_lossy().into_owned();
            sources.push((name.clone(), Syntax::of_path(&name), text));
        }
    }
    schedules::together(sources.len() + count as usize, |i| {
        let (id, syntax, text) = sources.get(i).cloned().unwrap_or_else(|| {
            let n = seed.wrapping_add((i - sources.len()) as u64);
            let (mut rng, id) = (EditRng::new(n), format!("random {n}"));
            let well = |src: &str| judged(src, Syntax::Kl1).is_some_and(|(_, why)| why.is_none());
            match n % 8 {
                0 => return (id, Syntax::Kl1, over_random_types(n, well)),
                1 => {
                    let mut rng = streamlog_gen::Rng::new(n);
                    return (id, Syntax::Formal, streamlog_gen::concurrent_v013(&mut rng, 6));
                }
                _ => (),
            }
            let (_, syntax, text) = &sources[rng.below(corpus)];
            let edited = (0..1 + n / 8 % 3).fold(text.clone(), |text, _| edit(&text, &mut rng).0);
            (id, *syntax, edited)
        });
        let p = streamlog_syntax::load(&text, syntax).ok()?;
        // With notation there is a program in the neutral form only if the checker has gone over it.
        let why = streamlog_check::elaborate(&mut p.clone()).err().map(|e| e[0].to_string());
        let form = if why.is_none() { lowered(p)? } else { program(&p)? };
        if form.len() > 200_000 {
            return None;
        }
        let read = read::program(&form).ok()?;
        let instances = match &why {
            None => instances(&runs::accepted(read).ok()?),
            Some(_) => instances(&read),
        };
        let (form, kind) = (form.replace('\n', ""), why.map_or(String::new(), |w| kind(&w)));
        Some(format!(
            r#"{{"id":{},"program":{form},"instances":{instances},"refused":{}}}"#,
            q(&id),
            q(&kind)
        ))
    });
}

/// A message without the names of the program: what kind of error it is.
fn kind(why: &str) -> String {
    let parts: Vec<&str> = why.split('`').collect();
    let text: String = parts.iter().step_by(2).copied().collect::<Vec<_>>().join("…");
    let text: String = text.chars().map(|c| if c.is_ascii_digit() { '0' } else { c }).collect();
    text.chars().skip(text.find(": ").map_or(0, |at| text[..at].chars().count())).take(90).collect()
}

/// The verdicts on the programs of a directory: of the checker alone, and of the front end and the checker on the printed program.
fn judge(dir: &Path) {
    let mut files: Vec<_> = std::fs::read_dir(dir).unwrap().map(|f| f.unwrap().path()).collect();
    files.sort();
    let verdict = |r: Result<(), String>| match r {
        Ok(()) => ("accept", String::new()),
        Err(why) => ("reject", why.replace(['\n', '\t'], " ")),
    };
    let checked = |mut p: Program| streamlog_check::elaborate(&mut p).map_err(|e| e[0].to_string());
    for file in files {
        let name = file.file_stem().unwrap().to_string_lossy().into_owned();
        let read = read::program(&std::fs::read_to_string(&file).unwrap());
        let printed = read.as_ref().map(|p| program_to_string(p, Style::Unicode)).map_err(Clone::clone);
        let (core, why) = verdict(read.and_then(checked));
        let again = printed.and_then(|text| {
            streamlog_syntax::load_formal(&text).map_err(|d| d[0].to_string()).and_then(checked)
        });
        let (text, why_text) = verdict(again);
        println!("{name}\t{core}\t{text}\t{why}\t{why_text}");
    }
}

/// The bytes in use are counted, so that the limit holds.
#[global_allocator]
static MEMORY: streamlog_memory::Counting = streamlog_memory::Counting;

/// An exploration keeps every state, and one small program can have very large ones: without a limit 3,000 random programs took
/// 859 GiB of a machine that others used as well. The explorers stop at seven eighths of it, and the program counts as left out.
/// `LOWERING_MEMORY` names another limit, in MiB.
fn limit_memory() {
    const DEFAULT: usize = 32 << 10;
    let installed = streamlog_memory::installed().map_or(8 << 10, |bytes| (bytes / 5 * 4) >> 20);
    let named =
        std::env::var("LOWERING_MEMORY").ok().map(|n| n.parse().expect("LOWERING_MEMORY is a number of MiB"));
    let most: usize = named.unwrap_or(DEFAULT.min(installed));
    streamlog_memory::set_limit(Some(most << 20));
    streamlog_memory::exit_at_limit(5, format!("lowering: the memory limit of {most} MiB is reached"));
}

fn main() {
    limit_memory();
    let args: Vec<String> = std::env::args().collect();
    if args[1] == "judge" {
        return judge(Path::new(&args[2]));
    }
    if args[1] == "builtins" {
        built::calls(args[2].parse().unwrap(), args[3].parse().unwrap());
        return built::problems(20 * args[2].parse::<u64>().unwrap(), args[3].parse().unwrap());
    }
    if ["searches", "schedules", "explored", "checked"].contains(&args[1].as_str()) {
        let n = |i: usize| args[i].parse::<u64>().unwrap();
        let set = match args[1].as_str() {
            "searches" => searches::set,
            "schedules" => schedules::set,
            "checked" => checked,
            _ => schedules::explored,
        };
        return set(Path::new(&args[2]), Path::new(&args[3]), n(4), n(5));
    }
    if args[1] == "record" {
        return println!(
            "{}",
            schedules::own(Path::new(&args[2]), Path::new(&args[3])).unwrap_or_else(|why| panic!("{why}"))
        );
    }
    if args[1] == "whole" {
        let most = args.get(3).map_or(20_000, |n| n.parse().unwrap());
        return println!(
            "{}",
            schedules::whole_program(Path::new(&args[2]), most).unwrap_or_else(|why| {
                eprintln!("{}: {why}", args[2]);
                std::process::exit(1)
            })
        );
    }
    if args[1] == "traces" {
        return runs::traces(Path::new(&args[2]));
    }
    if args[1] == "probe" {
        return runs::probe(Path::new(&args[2]));
    }
    if args[1] == "runs" {
        let n = |i: usize| args[i].parse::<u64>().unwrap();
        return runs::set(Path::new(&args[2]), Path::new(&args[3]), Path::new(&args[4]), n(5) as usize, n(6));
    }
    let (cases, skills, out, count) =
        (&args[1], &args[2], Path::new(&args[3]), args[4].parse::<usize>().unwrap());
    let first = args.get(5).map_or(2_027_010_100_000, |n| n.parse::<u64>().unwrap());
    for dir in ["cases", "hidden"] {
        std::fs::create_dir_all(out.join(dir)).unwrap();
    }
    // The required cases that are programs in the sense of Section 1.
    let (mut given, mut beyond) = (Vec::new(), Vec::new());
    let mut files: Vec<_> =
        std::fs::read_dir(Path::new(cases).join("static")).unwrap().map(|f| f.unwrap().path()).collect();
    files.sort();
    for file in files {
        let (name, text) = (
            file.file_stem().unwrap().to_string_lossy().into_owned(),
            std::fs::read_to_string(&file).unwrap(),
        );
        let expected = if text.contains("% expect: reject") { "reject" } else { "accept" };
        match judged(&text, Syntax::Formal) {
            Some((form, why)) => {
                let ours = if why.is_some() { "reject" } else { "accept" };
                std::fs::write(out.join("cases").join(format!("{name}.json")), form).unwrap();
                given.push(format!("{name}\t{expected}\t{ours}"));
            }
            None => beyond.push(name),
        }
    }
    std::fs::write(out.join("cases.tsv"), given.join("\n") + "\n").unwrap();
    println!(
        "{} required cases in the neutral form; {} are refused before there is a program: {}",
        given.len(),
        beyond.len(),
        beyond.join(" ")
    );

    // The hidden ones: programs of the suite, of the skills and of the generators, edited at random.
    let known: BTreeSet<String> = std::fs::read_dir(out.join("cases"))
        .unwrap()
        .map(|f| std::fs::read_to_string(f.unwrap().path()).unwrap())
        .collect();
    let mut sources: Vec<(Syntax, String)> = conformance(Path::new(cases))
        .into_iter()
        .chain(fenced(Path::new(skills)))
        .filter(|s| !s.includes_files())
        .map(|s| (if s.kl1 { Syntax::Kl1 } else { Syntax::Formal }, s.text))
        .collect();
    for seed in 0..150 {
        let accepted = |src: &str| judged(src, Syntax::Kl1).is_some_and(|(_, why)| why.is_none());
        sources.push((Syntax::Kl1, over_random_types(seed, accepted)));
        sources.push((Syntax::Formal, streamlog_gen::concurrent_v013(&mut streamlog_gen::Rng::new(seed), 6)));
    }
    let mut seen = known;
    let mut by_kind: BTreeMap<String, Vec<(String, String)>> = BTreeMap::new();
    let (mut tried, mut loaded) = (0, 0);
    for seed in 0..120_000u64 {
        let (syntax, text) = &sources[seed as usize % sources.len()];
        let mut rng = EditRng::new(seed.wrapping_add(first));
        let mut text = text.clone();
        for _ in 0..1 + seed / 7 % 3 {
            text = edit(&text, &mut rng).0;
        }
        tried += 1;
        let Some((form, why)) = judged(&text, *syntax) else { continue };
        loaded += 1;
        if form.len() > 40_000 || !seen.insert(form.clone()) {
            continue;
        }
        let why = why.unwrap_or_default();
        by_kind.entry(if why.is_empty() { String::new() } else { kind(&why) }).or_default().push((form, why));
    }
    let accepted = by_kind.remove("").unwrap_or_default();
    println!(
        "{tried} edits, {loaded} are programs; {} different ones are accepted, and refused ones are of {} kinds",
        accepted.len(),
        by_kind.len()
    );
    // Nine in twenty are accepted; the others are taken in turn from each kind of refusal, so that the rare ones are there.
    let step = (accepted.len() / (count * 9 / 20)).max(1);
    let mut chosen: Vec<(String, String)> = accepted.into_iter().step_by(step).take(count * 9 / 20).collect();
    let mut at = 0;
    while chosen.len() < count && by_kind.values().any(|v| v.len() > at) {
        for all in by_kind.values() {
            if let Some(one) = all.get(at) {
                if chosen.len() < count {
                    chosen.push(one.clone());
                }
            }
        }
        at += 1;
    }
    // In an order by chance, so that neither the number nor the neighbours tell anything.
    let mut rng = EditRng::new(7);
    for i in (1..chosen.len()).rev() {
        chosen.swap(i, rng.below(i + 1));
    }
    let mut verdicts = String::new();
    for (i, (form, why)) in chosen.iter().enumerate() {
        std::fs::write(out.join("hidden").join(format!("H{:04}.json", i + 1)), form).unwrap();
        let _ = writeln!(
            verdicts,
            "H{:04}\t{}\t{}",
            i + 1,
            if why.is_empty() { "accept" } else { "reject" },
            why.replace(['\n', '\t'], " ")
        );
    }
    std::fs::write(out.join("hidden.tsv"), verdicts).unwrap();
    println!(
        "{} hidden programs, {} of them accepted by our checker",
        chosen.len(),
        chosen.iter().filter(|(_, why)| why.is_empty()).count()
    );
}
