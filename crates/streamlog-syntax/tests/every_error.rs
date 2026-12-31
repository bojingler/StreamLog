//! Every error of a program's text and names is told at once, and none that is the mere consequence
//! of another (docs/reference/diagnostics.md, *Diagnostics*).

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use streamlog_core::{Symbol, Term};
use streamlog_syntax::{Diag, ItemKind, Pos, Syntax, item_spans, load_in, load_query};

/// The errors of a program, each as `file:line:col message`.
fn errors(src: &str, syntax: Syntax, path: Option<&Path>) -> Vec<String> {
    let told = |d: Diag| {
        let file = d.file.map(|f| f.rsplit(['/', '\\']).next().unwrap().to_string() + ":");
        let file = file.unwrap_or_default();
        match d.pos {
            Some(p) => format!("{file}{p} {}", d.msg),
            None => format!("{file}{}", d.msg),
        }
    };
    load_in(src, syntax, path).map(drop).unwrap_err().into_iter().map(told).collect()
}

/// Holds the errors to the beginnings expected, all of them and in this order.
#[track_caller]
fn has(errors: &[String], expected: &[&str]) {
    let same = errors.len() == expected.len() && errors.iter().zip(expected).all(|(e, x)| e.starts_with(x));
    assert!(same, "told:\n  {}\nexpected:\n  {}", errors.join("\n  "), expected.join("\n  "));
}

const KL1: &str = r#":- include(listkit).
:- data colour = red | green | blue.
:- data shape = square(int) | 1circle(int) | dot.
:- pred area(+shape, -int).
area(square(N), A) :- A = N * N.
area(dot, 0) :- nowhere(0).
:- pred name(+colour, -string).
name(red, "red").
name(green, "green) .
name(blue, "blue").
:- pred twice(+int, -int)
twice(N, M) :- M = N + N.
:- proc show(+colour).
show(C) :- once name(C, S), out ! S.
:- proc count(+int).
count(0).
count(N) :- N > 0 | out ! "tick" count(N - 1).
count(N) :- missing(N).
:- proc other(+int).
other(N) :- once listkit::sum([N], M), num ! M.
:- ext out : ch(string).
main :- once twice(1, X), show(red), count(X), nothing(5).
"#;

#[test]
fn a_program_with_errors_everywhere() {
    has(
        &errors(KL1, Syntax::Kl1, None),
        &[
            "3:31 `1circle` is neither a number nor a name",
            "9:13 unterminated string literal",
            "12:1 expected `.`, found `twice`",
            "17:34 expected `.`, found `count`",
            // Not told: `nowhere` at 6:17, since the clause is about a `shape`, which could not be read;
            // `missing` at 18:13, since another clause of its procedure could not be read; `nothing` at
            // 22:48, since the initial process asks `twice`, whose declaration could not be read.
            "20:40 unknown identifier `num`",
        ],
    );
    // Once they are repaired, the others show.
    let repaired = KL1
        .replace("1circle", "circle")
        .replace("\"green) ", "\"green\") ")
        .replace("twice(+int, -int)\n", "twice(+int, -int).\n")
        .replace("\"tick\" count", "\"tick\", count")
        .replace("num ! M", "out ! \"x\"");
    has(
        &errors(&repaired, Syntax::Kl1, None),
        &[
            "6:17 `nowhere` is not a declared pure predicate (query)",
            "18:13 unknown procedure or channel `missing`",
            "22:48 unknown procedure or channel `nothing`",
        ],
    );
}

#[test]
fn the_formal_syntax() {
    let src = "data colour = red | green
Ext: out : ch(string)
pred name : +colour × −string
name(c, s) :- c = red . s = \"red\" . 0
name(c, s) :- c = green , s = \"green\" . 0
proc show : +colour
show(c) :- (∃s:string) once name(c, s) . out⟨s⟩ . 0
proc twice : +int
twice(n) :- (∃s:string) once nme(red, s) . out⟨s⟩ . 0
pred twice : −int
proc again : +int
again(n) :- (∃x:shade) unknown(n) . 0
P₀ = (show(red) | twice(3) | again(4)
";
    has(
        &errors(src, Syntax::Formal, None),
        &[
            "5:25 expected `.`, found `,`",
            // `twice` is declared a second time: nothing is told about its clause.
            "10:1 `twice` is already declared as a procedure",
            "12:17 unknown type `shade`",
            "13:17 expected `.`, found `|`",
        ],
    );
}

#[test]
fn after_a_missing_full_stop_the_next_line_may_be_an_item_or_not() {
    // An item: it is read, and its own errors told.
    let item = ":- ext out : ch(int).\n:- pred p(+int)\n:- pred q(+int).\nq(X) :- r(X).\nmain :- out ! 1.\n";
    has(
        &errors(item, Syntax::Kl1, None),
        &["3:1 expected `.`, found `:-`", "4:9 `r` is not a declared pure predicate"],
    );
    // The rest of the item with the error, whose lines all begin at the margin: nothing is made of it.
    let rest = "main :-\nout ! 1\nout ! 2,\nbar(3).\n:- ext out : ch(int).\n:- proc bar(+int).\nbar(N) :- out ! N.\n";
    has(&errors(rest, Syntax::Kl1, None), &["3:1 expected `.`, found `out`"]);
}

#[test]
fn one_error_stays_one() {
    // `t` could not be read, so nothing is told about `p` and the initial process.
    let one =
        ":- ext out : ch(int).\n:- data t = a | 1b.\n:- pred p(+t).\np(a).\nmain :- once p(b), out ! 1.\n";
    has(&errors(one, Syntax::Kl1, None), &["2:17 `1b` is neither a number nor a name"]);
    has(&errors("main :- true", Syntax::Kl1, None), &["1:13 expected `.`, found end of input"]);
    has(&errors("", Syntax::Kl1, None), &["the program has no initial process"]);
    has(
        &errors(":- pred p(+int).\np(X) :- q(X).\n", Syntax::Kl1, None),
        &["2:9 `q` is not a declared pure predicate", "the program has no initial process"],
    );
}

fn dir(name: &str, files: &[(&str, &str)]) -> PathBuf {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("every-error").join(name);
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    files.iter().for_each(|(file, text)| std::fs::write(dir.join(file), text).unwrap());
    dir.join("root.kl1")
}

#[test]
fn a_broken_declaration_loses_its_name_and_no_other() {
    // A type and a procedure of one name: whichever is broken, nothing is told about its uses. What
    // the broken one only mentions is declared.
    let good = ":- data u = one.\n:- data ev = a(u).\n:- proc ev(+ev, +u).\nev(_, _) :- true.\nmain :- ev(a(one), one), zz(1).\n";
    for (from, to, col) in [("data ev", "data ) ev", "2:9"), ("data ev", "data 07 ev", "2:9")] {
        has(&errors(&good.replace(from, to), Syntax::Kl1, None), &[col]);
    }
    has(&errors(&good.replace("proc ev", "proc ) ev"), Syntax::Kl1, None), &["3:9"]);
    let other = good
        .replace("a(u)", "a(u")
        .replace("main :- ev(a(one), one), ", ":- pred p(+u).\np(_) :- q(1).\nmain :- ");
    has(
        &errors(&other, Syntax::Kl1, None),
        &["2:17", "6:9 `q` is not", "7:9 unknown procedure or channel `zz`"],
    );
}

#[test]
fn several_files() {
    let root = ":- include(\"a.kl1\").\n:- include(\"b.sl\").\n:- ext out : ch(int).\nmain :- once p(1), out ! 07, foo(1).\n:- pred u(+int).\nu(X) :- v(X).\n";
    let a = ":- pred p(+int).\np(X) :- nope(X).\n:- pred u(+int).\nu(_).\n";
    let b = "pred w : +int\nw(x) :- x = 1 , 0\npred z : +int\nz(x) :- zz(x) . 0\n";
    let path = dir("several", &[("root.kl1", root), ("a.kl1", a), ("b.sl", b)]);
    has(
        &errors(root, Syntax::Kl1, Some(&path)),
        &[
            "4:26 `07` has a leading zero",
            "a.kl1:2:9 `nope` is not a declared pure predicate",
            // At the later declaration; of the clauses of `u` nothing is told.
            "a.kl1:3:1 `u` is declared in two files",
            "b.sl:2:15 expected",
            "b.sl:4:9 `zz` is not a declared pure predicate",
        ],
    );
    // A file that cannot be read could declare any name: errors of names are not told.
    let gone = root.replace("b.sl", "c.sl");
    has(
        &errors(&gone, Syntax::Kl1, Some(&path)),
        &["2:1 cannot read the included file", "4:26 `07` has a leading zero"],
    );
}

#[test]
fn tables_from_files() {
    let root = ":- data c = a | b.\n:- table t(-int, -c) from \"t.tsv\".\n:- table s(-int) from \"s.tsv\".\n:- table n(-int) from \"none.tsv\".\n:- pred p(-int).\np(X) :- t(X, a), s(X), n(X), m(X).\nmain :- once p(X), X.\n";
    let path = dir("tables", &[("root.kl1", root), ("t.tsv", "1\ta\n2\tz\n"), ("s.tsv", "1\nx\n")]);
    has(
        &errors(root, Syntax::Kl1, Some(&path)),
        &[
            "4:18 cannot read the table file",
            "6:30 `m` is not a declared pure predicate",
            "7:21 expected",
            "t.tsv:2:3 `z` is not a constant of the data type c",
            "s.tsv:2:1",
        ],
    );
}

#[test]
fn a_query_and_its_program() {
    let told = |src: &str, query: &str| -> Vec<String> {
        let told = load_query(src, Syntax::Kl1, None, query).map(drop).unwrap_err();
        told.iter().map(|d| d.located("root")).collect()
    };
    let good = ":- pred p(-int).\np(1).\nmain :- true.\n";
    has(&told(good, "q(X)"), &["<query>:1:1: `q` is not a declared predicate or table"]);
    // The program's errors, without a word on the query or on a missing initial process.
    let bad = ":- pred p(-int).\np(X) :- X = 01.\n:- pred r(-int).\nr(X) :- s(X).\n";
    has(&told(bad, "q(X)"), &["root:2:13: `01` has a leading zero", "root:4:9: `s` is not a declared"]);
}

struct Rng(u64);

impl Rng {
    /// xorshift64*, enough for choosing places.
    fn below(&mut self, n: usize) -> usize {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        (self.0.wrapping_mul(0x2545_F491_4F6C_DD1D) >> 33) as usize % n
    }
}

/// How often each program is broken: more often for a heavy run.
fn rounds() -> usize {
    std::env::var("STREAMLOG_PROPERTY_RUNS").ok().and_then(|n| n.parse().ok()).unwrap_or(4)
}

/// The programs of the repository that are accepted.
fn programs() -> Vec<(PathBuf, String, Syntax)> {
    let repo = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..");
    let mut out = Vec::new();
    let mut dirs = vec![repo.join("examples"), repo.join("conformance"), repo.join("lib/tests")];
    while let Some(dir) = dirs.pop() {
        let mut entries: Vec<PathBuf> = std::fs::read_dir(dir).unwrap().map(|e| e.unwrap().path()).collect();
        entries.sort();
        for path in entries {
            if path.is_dir() {
                dirs.push(path);
            } else if path.extension().is_some_and(|e| e == "sl" || e == "kl1") {
                let src = std::fs::read_to_string(&path).unwrap().replace("\r\n", "\n");
                let syntax = Syntax::of_path(&path.to_string_lossy());
                if load_in(&src, syntax, Some(&path)).is_ok() {
                    out.push((path, src, syntax));
                }
            }
        }
    }
    out
}

/// The items of a program that have their lines for themselves: those that share a line are lost
/// together.
fn items_apart(src: &str, syntax: Syntax) -> Vec<(Pos, Pos)> {
    let mut all: Vec<_> = item_spans(src, syntax).unwrap().into_iter().map(|s| (s.start, s.end)).collect();
    all.dedup();
    let apart = |k: usize| {
        all[k].0.col == 1
            && (k == 0 || all[k - 1].1.line < all[k].0.line)
            && all.get(k + 1).is_none_or(|n| n.0.line > all[k].1.line && n.0.col == 1)
    };
    (0..all.len()).filter(|k| apart(*k)).map(|k| all[k]).collect()
}

/// The blanks between two words of an item, by line and column, outside strings and comments.
fn gaps(lines: &[Vec<char>], (from, to): (Pos, Pos)) -> Vec<(usize, usize)> {
    let mut out = Vec::new();
    for line in from.line as usize..=to.line as usize {
        let text = &lines[line - 1];
        if text.contains(&'"') {
            continue;
        }
        let end = text.iter().position(|c| *c == '%').unwrap_or(text.len());
        let end = if line == to.line as usize { end.min(to.col as usize - 1) } else { end };
        out.extend((1..end).filter(|c| text[*c] == ' ').map(|c| (line, c)));
    }
    out
}

/// Breaks up to three items of every accepted program of the repository, each with something that can
/// stand nowhere, and holds the errors to it: each stands in a broken item, and each broken item has
/// one. So what is told is no consequence, and nothing is passed over.
#[test]
fn broken_items_and_nothing_else() {
    let mut rng = Rng(20_261_224);
    let (mut seen, mut broken) = (0, 0);
    for (path, src, syntax) in programs() {
        let spans = items_apart(&src, syntax);
        let lines: Vec<Vec<char>> = src.lines().map(|l| l.chars().collect()).collect();
        for _ in 0..rounds() {
            let mut chosen = BTreeMap::new();
            for _ in 0..3.min(spans.len()) {
                let k = rng.below(spans.len());
                let gaps = gaps(&lines, spans[k]);
                if !gaps.is_empty() {
                    let place = gaps[rng.below(gaps.len())];
                    chosen.entry(k).or_insert((place, [" ) ", " # ", " \" ", " 07 "][rng.below(4)]));
                }
            }
            if chosen.is_empty() {
                continue;
            }
            let mut text: Vec<String> = lines.iter().map(|l| l.iter().collect()).collect();
            for ((line, col), what) in chosen.values() {
                let (a, b) = lines[line - 1].split_at(*col);
                text[line - 1] = format!("{}{what}{}", a.iter().collect::<String>(), String::from_iter(b));
            }
            let text = text.join("\n") + "\n";
            let Err(told) = load_in(&text, syntax, Some(&path)) else {
                panic!("{}: accepted with {chosen:?}\n{text}", path.display());
            };
            let stands_in = |d: &Diag, k: usize| {
                let lines = spans[k].0.line..=spans[k].1.line;
                d.file.is_none() && d.pos.is_some_and(|p| lines.contains(&p.line))
            };
            for d in &told {
                let inside = chosen.keys().any(|k| stands_in(d, *k));
                assert!(inside, "{}: `{d}` in no broken item\n{text}", path.display());
            }
            for k in chosen.keys() {
                let named = told.iter().any(|d| stands_in(d, *k));
                let place = spans[*k].0;
                assert!(named, "{}: nothing on the item at {place}, but {told:?}\n{text}", path.display());
            }
            broken += chosen.len();
        }
        seen += 1;
    }
    println!("{broken} broken items in {seen} programs");
    assert!(seen > 150 && broken > 1000, "{broken} broken items in {seen} programs");
}

/// Misspells one word in one clause of every accepted program of the repository: every error stands
/// in that clause.
#[test]
fn a_misspelt_word_and_nothing_else() {
    let mut rng = Rng(24_122_026);
    let (mut told_of, mut unseen) = (0, 0);
    for (path, src, syntax) in programs() {
        let lines: Vec<Vec<char>> = src.lines().map(|l| l.chars().collect()).collect();
        let clauses: Vec<_> = item_spans(&src, syntax).unwrap();
        let clauses: Vec<_> = clauses.iter().filter(|s| s.kind == ItemKind::Clause).collect();
        for _ in 0..rounds() {
            if clauses.is_empty() {
                break;
            }
            let clause = clauses[rng.below(clauses.len())];
            // The words of the clause outside strings and comments, as (line, from, to).
            let mut words = Vec::new();
            for line in clause.start.line as usize..=clause.end.line as usize {
                let text = &lines[line - 1];
                let from = if line == clause.start.line as usize { clause.start.col as usize - 1 } else { 0 };
                let to =
                    if line == clause.end.line as usize { clause.end.col as usize - 1 } else { text.len() };
                let to = text.iter().position(|c| *c == '%').unwrap_or(to).min(to);
                if text.contains(&'"') {
                    continue;
                }
                let mut c = from;
                while c < to {
                    let end =
                        (c..to).find(|i| !(text[*i].is_alphanumeric() || text[*i] == '_')).unwrap_or(to);
                    if end > c && text[c].is_lowercase() {
                        words.push((line, c, end));
                    }
                    c = end.max(c + 1);
                }
            }
            if words.is_empty() {
                continue;
            }
            let (line, from, to) = words[rng.below(words.len())];
            let mut text = lines.clone();
            text[line - 1].splice(from..to, "zzz".chars());
            let text = text.iter().map(|l| l.iter().collect::<String>() + "\n").collect::<String>();
            let Err(told) = load_in(&text, syntax, Some(&path)) else {
                // A variable that is used once, or what only the checker sees.
                unseen += 1;
                continue;
            };
            for d in &told {
                let lines = clause.start.line..=clause.end.line;
                let inside = d.file.is_none() && d.pos.is_some_and(|p| lines.contains(&p.line));
                assert!(inside, "{}: `{d}` is not at {line}:{}\n{text}", path.display(), from + 1);
            }
            told_of += 1;
        }
    }
    println!("{told_of} misspelt words told of, {unseen} accepted here");
    assert!(told_of > 300, "{told_of} misspelt words told of, {unseen} accepted here");
}

/// A table read from a file, which is kept by columns, is the table with the same rows written in the program: cells of every
/// type, rows in any order and more than once, and some of them written beside the file.
#[test]
fn a_table_from_a_file_is_the_one_written_in_the_program() {
    let mut state = 5u64;
    let mut below = |n: usize| {
        state = state.wrapping_mul(0x5851_F42D_4C95_7F2D).wrapping_add(0x1405_7B7E_F767_814F);
        (state >> 33) as usize % n
    };
    // As in the program and as in a file; the third number does not fit in 64 bits.
    let numbers = ["0", "7", "9223372036854775808", "-3", "12", "-9223372036854775809"];
    let ratios = ["1/2", "3", "-7/3", "0", "2/3"];
    let words = ["", "a", "ab", "b", "é", "a longer one than fits into a word"];
    let (reds, forms) = (["red", "green", "blue"], ["dot", "red_", "line"]);
    let head = ":- data colour = red | green | blue.\n:- data form = line | red_ | dot.\n";
    let types = "-int, -rat, -string, -colour, -int, -form";
    let mut by_columns = 0;
    for case in 0..120 {
        // Numbers that fit only, in every other case, so that their column has no list.
        let few = if case % 2 == 0 { 2 } else { numbers.len() };
        let mut row = || {
            let word = words[below(words.len())];
            let other = below(5).to_string();
            let (n, r) = (numbers[below(few)], ratios[below(ratios.len())]);
            let (c, f) = (reds[below(1 + case % 3)], forms[below(3)]);
            (
                format!("({n}, {r}, \"{word}\", {c}, {other}, {f})"),
                format!("{n}\t{r}\t{word}\t{c}\t{other}\t{f}\n"),
            )
        };
        let rows: Vec<(String, String)> = (0..1 + case % 40).map(|_| row()).collect();
        let beside = [0, 0, 1, 3][case % 4].min(rows.len() - 1);
        let written = |rows: &[(String, String)]| {
            let rows: Vec<&str> = rows.iter().map(|(written, _)| written.as_str()).collect();
            if rows.is_empty() { String::new() } else { format!(" = {{{}}}", rows.join(", ")) }
        };
        let inside = format!("{head}:- table t({types}){}.\nmain :- true.\n", written(&rows));
        let (expected, _) =
            load_in(&inside, Syntax::Kl1, None).unwrap_or_else(|e| panic!("{:?}\n{inside}", e[0]));
        let root =
            format!("{head}:- table t({types}){} from \"t.tsv\".\nmain :- true.\n", written(&rows[..beside]));
        let text: String = rows[beside..].iter().map(|(_, line)| line.as_str()).collect();
        let path = dir(&format!("same{case}"), &[("root.kl1", &root), ("t.tsv", &text)]);
        let (found, _) =
            load_in(&root, Syntax::Kl1, Some(&path)).unwrap_or_else(|e| panic!("{:?}\n{root}\n{text}", e[0]));
        let [found, expected] = [found, expected].map(|prog| prog.tables[&Symbol::new("t")].clone());
        assert_eq!(found, expected, "{root}\n{text}");
        assert_eq!(found.to_rows(), expected.as_rows().expect("written"), "{root}\n{text}");
        by_columns += usize::from(found.as_columns().is_some());
    }
    assert_eq!(by_columns, 120);
}

/// A file of tables large enough to be read in several pieces. Every row arrives, each name as
/// the constant it is in every piece, and a name that is wrong in its column is told with its
/// line even in the last piece, and even if the column beside it has the same name.
#[test]
fn a_large_table_is_read_in_pieces() {
    let root =
        ":- data c = a | b.\n:- data d = x | y.\n:- table t(-int, -c, -d) from \"t.tsv\".\nmain :- true.\n";
    let rows = 200_000;
    let names = |i: u32| (["b", "a", "a"][i as usize % 3], ["x", "y"][(i / 7) as usize % 2]);
    let line = |i: u32| format!("{i}\t{}\t{}\n", names(i).0, names(i).1);
    let text: String = (0..rows).map(line).collect();
    let path = dir("large", &[("root.kl1", root), ("t.tsv", &text)]);
    let (prog, _) = load_in(root, Syntax::Kl1, Some(&path)).unwrap_or_else(|e| panic!("{:?}", e[0]));
    let read = &prog.tables[&Symbol::new("t")];
    assert_eq!(read.len(), rows as usize);
    for (i, row) in (0..).zip(read.iter()) {
        let constant =
            |name: &str| Term::Ctor(prog.ctor(&Symbol::new(name)).expect("declared").1, vec![].into());
        assert_eq!(row[..], [Term::int(i), constant(names(i).0), constant(names(i).1)]);
    }
    for (wrong, message) in [
        ("0\ta\tb\n", "`b` is not a constant of the data type d"),
        ("0\ta\tz\n", "`z` is not a constant of the data type d"),
        ("0\tx\tx\n", "`x` is not a constant of the data type c"),
    ] {
        let column = if wrong.starts_with("0\tx") { 3 } else { 5 };
        let path = dir("large", &[("root.kl1", root), ("t.tsv", &(text.clone() + wrong))]);
        let told = format!("t.tsv:{}:{column} {message}", rows + 1);
        has(&errors(root, Syntax::Kl1, Some(&path)), &[&told]);
    }
}
