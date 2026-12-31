//! The names a program can give, and the places it leaves free (§1.1, *What a later version may
//! take*; docs/language/syntax.md, *Restrictions of the concrete syntax*).

use streamlog_check::check_program;
use streamlog_core::{Program, Style, program_to_string};
use streamlog_syntax::{load_formal, load_kl1, program_to_kl1};

fn judged(prog: &Program) -> Result<(), String> {
    check_program(prog).map_err(|es| es.iter().map(|e| e.to_string()).collect::<Vec<_>>().join("; "))
}

fn formal(src: &str) -> Result<Program, String> {
    let prog =
        load_formal(src).map_err(|ds| ds.iter().map(|d| d.to_string()).collect::<Vec<_>>().join("; "))?;
    judged(&prog).map(|()| prog)
}

fn kl1(src: &str) -> Result<Program, String> {
    let prog = load_kl1(src).map_err(|ds| ds.iter().map(|d| d.to_string()).collect::<Vec<_>>().join("; "))?;
    judged(&prog).map(|()| prog)
}

/// The twelve built-in types of §1.2 that have a plain name, those of the prelude last.
const TYPES: [&str; 12] =
    ["int", "rat", "string", "set", "ch", "snd", "rcv", "fut", "prom", "list", "option", "pair"];

/// Programs that use the name `N` as everything but a data type, in the formal syntax.
const FORMAL_USES: [(&str, &str); 9] = [
    ("predicate", "pred N : −int\nN(x) :- (x = 1) . 0\nmain = (∃x:int) once N(x) . 0\n"),
    (
        "predicate asked by all",
        "pred N : −int\nN(1) :- 0\nmain = (∃s:set(int)) (∃x:int) (s = all(x : N(x))) . 0\n",
    ),
    ("table", "table N : −int rows (1), (2)\nmain = (∃x:int) once N(x) . 0\n"),
    ("procedure", "proc N : +int\nN(x) :- (x = 1) . 0\nmain = (N(1) . 0 | spawn N(1) . 0)\n"),
    ("constant", "data t = N | other\npred p : −t\np(N) :- 0\nmain = (∃x:t) once p(x) . 0\n"),
    ("constructor", "data t = N(int) | other\npred p : −t\np(N(1)) :- 0\nmain = (∃x:t) once p(x) . 0\n"),
    ("variable", "pred p : −int\np(N) :- (N = 1) . 0\nmain = (∃N:int) once p((N : int)) . 0\n"),
    ("channel", "Ext: N : ch(int)\nmain = N⟨1⟩ . 0\n"),
    (
        "local names",
        "proc get : +fut(int)\nget(y) :- wait y(z) . 0\nmain = (νN:int, 1) (νf:int) N⟨1⟩ . N(x) . spawn get(f) . (f! := x) . 0\n",
    ),
];

/// The same in the KL1-flavoured syntax, where a variable begins with a capital letter.
const KL1_USES: [(&str, &str); 5] = [
    ("predicate", ":- pred N(-int).\nN(X) :- X = 1.\nmain :- once N(_).\n"),
    ("procedure", ":- proc N(+int).\nN(X) :- X = 1.\nmain :- N(1), spawn N(1).\n"),
    ("constant", ":- data t = N | other.\n:- pred p(-t).\np(N).\nmain :- once p(_).\n"),
    ("constructor", ":- data t = N(int) | other.\n:- pred p(-t).\np(N(1)).\nmain :- once p(_).\n"),
    ("channel", ":- ext N : ch(int).\nmain :- N ! 1.\n"),
];

/// §2.6, N68 and N69: the names of the built-in types are reserved as names of data types, and
/// free as every other name. The programs mean the same in the other syntax and read back.
#[test]
fn the_names_of_types_are_reserved_as_type_names_only() {
    let mut accepted = 0;
    for name in TYPES {
        for (what, text) in FORMAL_USES {
            // `pair` is a constructor of the prelude too, so it is free as the name of nothing
            // that is written like one.
            if name == "pair" {
                continue;
            }
            // The types in these texts, `fut(int)` and `ch(int)` among them, stay what they are.
            let src = text.replace('N', name);
            let prog = formal(&src).unwrap_or_else(|e| panic!("`{name}` as a {what}: {e}\n{src}"));
            let printed = program_to_string(&prog, Style::Unicode);
            formal(&printed).unwrap_or_else(|e| panic!("`{name}` as a {what}, read back: {e}\n{printed}"));
            let other = program_to_kl1(&prog).unwrap();
            let back = kl1(&other).unwrap_or_else(|e| panic!("`{name}` as a {what}, in KL1: {e}\n{other}"));
            let again = program_to_string(&back, Style::Unicode);
            formal(&again).unwrap_or_else(|e| panic!("`{name}` as a {what}, back from KL1: {e}\n{again}"));
            accepted += 1;
        }
        for (what, text) in KL1_USES {
            if name == "pair" {
                continue;
            }
            let src = text.replace('N', name);
            let prog = kl1(&src).unwrap_or_else(|e| panic!("`{name}` as a {what} in KL1: {e}\n{src}"));
            let printed = program_to_string(&prog, Style::Unicode);
            formal(&printed)
                .unwrap_or_else(|e| panic!("`{name}` as a {what}, from KL1 to formal: {e}\n{printed}"));
            accepted += 1;
        }
        // As a data type, with and without parameters.
        for src in
            [format!("data {name} = a0 | b0\nmain = 0\n"), format!("data {name}(α) = a0 | b0(α)\nmain = 0\n")]
        {
            let e = formal(&src).expect_err(&src);
            assert!(e.contains("reserved"), "{src}: {e}");
        }
        for src in [
            format!(":- data {name} = a0 | b0.\nmain :- true.\n"),
            format!(":- data {name}('a) = a0 | b0('a).\nmain :- true.\n"),
        ] {
            let e = kl1(&src).expect_err(&src);
            assert!(e.contains("reserved"), "{src}: {e}");
        }
    }
    assert_eq!(accepted, 11 * (FORMAL_USES.len() + KL1_USES.len()));
}

/// Words that a later form might begin with. None is reserved, now or later.
const WORDS: [&str; 10] =
    ["stream", "select", "try", "within", "monitor", "link", "import", "export", "fair", "complete"];

/// Places where a form could begin with the word `W`, as goals of a clause body whose variable
/// is `x`: every one is refused, so a later form can take it.
const GOALS: [&str; 9] = [
    "W q(x) . 0",
    "q(x) . W q(1) . 0",
    "q(x) . W x q(1) . 0",
    "W 5 q(x) . 0",
    "q(x) . W not q(3) . 0",
    "(∃y:int) W q(y) . q(x) . 0",
    "(x = W{y:int | q(y)}) . 0",
    "(x = W q(1)) . 0",
    "q(x) . (∃y:int) (∃s:set(int)) (s = W all(y : q(y))) . 0",
];
const ACTIONS: [&str; 6] = [
    "(∃x:int) once W p(x) . out⟨x⟩ . 0",
    "(∃x:int) W once p(x) . out⟨x⟩ . 0",
    "(∃x:int) W p(x) . out⟨1⟩ . 0",
    "(∃x:int) W x p(x) . out⟨1⟩ . 0",
    "(∃x:int) if W p(x) then out⟨x⟩ . 0 else 0",
    "(∃x:int) (∃s:set(int)) (s = W all(x : p(x))) . out⟨1⟩ . 0",
];
const KL1_GOALS: [&str; 8] = [
    "W q(X)",
    "q(X), W q(1)",
    "q(X), W X q(1)",
    "W 5 q(X)",
    "q(X), W not q(3)",
    "X = W{Y | q(Y)}",
    "X = W q(1)",
    "q(X), _ = W all(Z : q(Z))",
];
const KL1_ACTIONS: [&str; 6] = [
    "once W p(X), out ! X",
    "W once p(X), out ! X",
    "W p(X), out ! 1",
    "W X p(X), out ! 1",
    "if W p(X) then out ! X else true",
    "_ = W all(Y : p(Y)), out ! 1",
];

fn formal_program(decl: &str, goal: &str, action: &str) -> String {
    format!(
        "Ext: out : ch(int)\n{decl}pred q : −int\nq(1) :- 0\nq(2) :- 0\npred p : −int\np(x) :- {goal}\nmain = {action}\n"
    )
}

fn kl1_program(decl: &str, goal: &str, action: &str) -> String {
    format!(
        ":- ext out : ch(int).\n{decl}:- pred q(-int).\nq(1).\nq(2).\n:- pred p(-int).\np(X) :- {goal}.\nmain :- {action}.\n"
    )
}

const GOAL: &str = "q(x) . 0";
const ACTION: &str = "(∃x:int) once p(x) . out⟨x⟩ . 0";
const KL1_GOAL: &str = "q(X)";
const KL1_ACTION: &str = "once p(X), out ! X";

/// §1.1: a later form begins only where the text is no program today. Here is where: before a
/// name, a number or another form where a goal or an action begins, and after `=`.
#[test]
fn the_places_where_later_forms_can_begin_are_free() {
    let mut refused = 0;
    for w in WORDS {
        // The word is a predicate of the program, or nothing.
        for (decl, kl1_decl) in [
            (String::new(), String::new()),
            (format!("pred {w} : −int\n{w}(7) :- 0\n"), format!(":- pred {w}(-int).\n{w}(7).\n")),
        ] {
            let mut free = |src: String, verdict: Result<Program, String>| {
                assert!(verdict.is_err(), "this is a program, so no later form can begin so:\n{src}");
                refused += 1;
            };
            for g in GOALS {
                let src = formal_program(&decl, &g.replace('W', w), ACTION);
                free(src.clone(), formal(&src));
            }
            for a in ACTIONS {
                let src = formal_program(&decl, GOAL, &a.replace('W', w));
                free(src.clone(), formal(&src));
            }
            for g in KL1_GOALS {
                let src = kl1_program(&kl1_decl, &g.replace('W', w), KL1_ACTION);
                free(src.clone(), kl1(&src));
            }
            for a in KL1_ACTIONS {
                let src = kl1_program(&kl1_decl, KL1_GOAL, &a.replace('W', w));
                free(src.clone(), kl1(&src));
            }
            // The head of a declaration.
            for d in [format!(":- {w} foo.\n"), format!(":- {w}(foo).\n")] {
                let src = kl1_program(&(kl1_decl.clone() + &d), KL1_GOAL, KL1_ACTION);
                free(src.clone(), kl1(&src));
            }
            let src = formal_program(&(decl.clone() + &format!("{w} foo : int\n")), GOAL, ACTION);
            free(src.clone(), formal(&src));
        }
    }
    assert_eq!(refused, 10 * 2 * (9 + 6 + 8 + 6 + 3));
}

/// The controls of the test above: with a form of today in the same places the programs are
/// accepted, so it is the word that is refused; and the words are free as names, also before
/// `(`, where no later form can begin.
#[test]
fn the_words_of_later_forms_are_names_like_any_other() {
    let goals = [GOAL, "q(x) . not q(3) . 0", "(∃y:int) q(y) . q(x) . 0", "(x = count{y:int | q(y)}) . 0"];
    let actions = [
        ACTION,
        "(∃x:int) if p(x) then out⟨x⟩ . 0 else 0",
        "(∃x:int) (∃s:set(int)) (s = all(x : p(x))) . out⟨1⟩ . 0",
        "(∃x:int) (∃s:set(int)) (s = tabled all(x : p(x))) . out⟨1⟩ . 0",
    ];
    for (g, a) in goals.iter().map(|g| (*g, ACTION)).chain(actions.iter().map(|a| (GOAL, *a))) {
        let src = formal_program("", g, a);
        formal(&src).unwrap_or_else(|e| panic!("{e}\n{src}"));
    }
    let goals = [KL1_GOAL, "q(X), not q(3)", "X = count{Y | q(Y)}"];
    let actions = [
        KL1_ACTION,
        "if p(X) then out ! X else true",
        "_ = all(Y : p(Y)), out ! 1",
        "_ = tabled all(Y : p(Y)), out ! 1",
    ];
    for (g, a) in goals.iter().map(|g| (*g, KL1_ACTION)).chain(actions.iter().map(|a| (KL1_GOAL, *a))) {
        let src = kl1_program("", g, a);
        kl1(&src).unwrap_or_else(|e| panic!("{e}\n{src}"));
    }
    for w in WORDS {
        let decl = format!("pred {w} : −int\n{w}(7) :- 0\n");
        let src = formal_program(&decl, &format!("(∃y:int) {w}(y) . q(x) . 0"), ACTION);
        formal(&src).unwrap_or_else(|e| panic!("{e}\n{src}"));
        let decl = format!(":- pred {w}(-int).\n{w}(7).\n");
        let src = kl1_program(&decl, &format!("q(X), {w}(_)"), KL1_ACTION);
        kl1(&src).unwrap_or_else(|e| panic!("{e}\n{src}"));
        // A data type, which is why a later type needs a qualified name.
        let src = kl1_program(&format!(":- data {w} = c0 | c1({w}).\n"), KL1_GOAL, KL1_ACTION);
        kl1(&src).unwrap_or_else(|e| panic!("{e}\n{src}"));
    }
}

/// Two programs with `§` after types, wherever a type can stand: in signatures, in a message
/// type, a type argument, a declaration, before and after the capacity of a channel, at a local
/// name and in an ascription.
const TYPED: &str = "data req = get(snd(int)§) | stop
Ext: out : ch(int)§
pred keep : +snd(int)§ × −snd(int)
keep(x, y) :- (y = x) . 0
proc relay : +rcv(int)§ × +snd(int)§
relay(i, o) :- on i(x) then o⟨x⟩ . relay(i, o) . 0 else 0
proc old : +ch(int)§
old(c) :- 0
proc ans : +rcv(int ; prom(int)§)§ × prom(int)§ × +fut(int)§
ans(i, u, f) :- (u := 1) . on i(x ; w) then (w := x) . 0 else 0
proc many : +list(snd(int)§)§
many(l) :- 0
main = (νc:int§, 1) (νd:int, 1§) (νs:int ; prom(int)§, 1) (νf:int§) (νg:int) (∃y:snd(int)§)
     (y = (d⁺ : snd(int)§)) . spawn relay(c⁻, d⁺) . spawn ans(s⁻, f!, g) . (g! := 0) . c⁺⟨5⟩ . d⁻(z) . out⟨z⟩ . 0
";
const TYPED_KL1: &str = ":- data req = get(snd(int)§) | stop.
:- ext out : ch(int)§.
:- pred keep(+snd(int)§, -snd(int)).
keep(X, Y) :- Y = X.
:- proc relay(+rcv(int)§, +snd(int)§).
relay(I, O) :- on I ? X then O ! X, relay(I, O) else true.
:- proc old(+ch(int)§).
old(_).
:- proc ans(+rcv(int ; prom(int)§)§, prom(int)§, +fut(int)§).
ans(I, U, F) :- U := 1, on I ? (X ; W) then W := X else true.
:- proc many(+list(snd(int)§)§).
many(_).
main :- new C : ch(int§, 1), new D : ch(int, 1)§, new S : ch(int ; prom(int)§, 1), new F : fut(int)§, new G : fut(int),
     exists Y : snd(int)§, Y = (D⁺ : snd(int)§), spawn relay(C⁻, D⁺), spawn ans(S⁻, F!, G), G! := 0, C⁺ ! 5, D⁻ ? Z, out ! Z.
";

/// §1.1 and §6, item 1a: a mark that begins with `@` after a type is no program today, so the
/// annotations of a later check for deadlocks can stand there, whatever they look like.
#[test]
fn the_place_after_a_type_is_free_for_annotations() {
    const MARKS: [&str; 12] =
        ["@2", " @2", "@ 2", "@-1", "@1/2", "@reply", "@Level", "@'a", "@(1, 2)", "@{1}", "@\"x\"", "@gpu"];
    let judge = |src: &str, in_kl1: bool| if in_kl1 { kl1(src) } else { formal(src) };
    for (text, in_kl1) in [(TYPED, false), (TYPED_KL1, true)] {
        let plain = text.replace('§', "");
        judge(&plain, in_kl1).unwrap_or_else(|e| panic!("{e}\n{plain}"));
        let places = text.matches('§').count();
        assert_eq!(places, 18);
        for mark in MARKS {
            for at in 0..places {
                let mut pieces = text.split('§');
                let mut src = pieces.next().unwrap().to_string();
                for (n, piece) in pieces.enumerate() {
                    src.push_str(if n == at { mark } else { "" });
                    src.push_str(piece);
                }
                let verdict = judge(&src, in_kl1);
                assert!(verdict.is_err(), "this is a program, so no annotation can stand there:\n{src}");
            }
        }
    }
}

/// §1.1 keeps the place of a decimal numeral free (§6, item 14): a number, a full stop and a digit without a
/// space are no program in either syntax. With a space, after a name or after a parenthesis the
/// full stop is what it was.
#[test]
fn a_decimal_is_no_program() {
    let formal_with =
        |t: &str, end: &str| format!("pred p : −{t}\np(x) :- (∃x1:{t}) x1 = 1 . x = {end}\nmain = 0\n");
    for (t, end, says) in [
        ("int", "1.0", "write `1 . 0`"),
        ("int", "-1.0", "write `1 . 0`"),
        ("int", "- 1.0", "write `1 . 0`"),
        ("rat", "3/4.0", "write `3/4 . 0`"),
        ("rat", "x1/2.0", "write `2 . 0`"),
        ("rat", "1.5", "such as `3/2`"),
        ("rat", "1.05 . 0", "such as `3/2`"),
        ("rat", "0.5 . 0", "such as `3/2`"),
    ] {
        let src = formal_with(t, end);
        let e = formal(&src).expect_err(&src);
        assert!(e.contains(says) && e.contains("is not a number here"), "{src}: {e}");
    }
    for (t, end) in [
        ("int", "1 . 0"),
        ("int", "1 .0"),
        ("int", "1. 0"),
        ("int", "1.\n0"),
        ("int", "x1.0"),
        ("int", "(1).0"),
        ("int", "1.x1 = x1.0"),
        ("rat", "3/4 .0"),
    ] {
        let src = formal_with(t, end);
        formal(&src).unwrap_or_else(|e| panic!("{e}\n{src}"));
    }
    for (end, ok) in [("1.0", false), ("1.5.", false), ("3/2.0", false), ("1.", true), ("3/2.", true)] {
        let src = format!(":- pred p(-rat).\np(X) :- X = {end}\nmain :- true.\n");
        let got = kl1(&src);
        assert_eq!(got.is_ok(), ok, "{src}: {got:?}");
        if let Err(e) = got {
            assert!(e.contains("such as `3/2`"), "{src}: {e}");
        }
    }
    // In a string and in a comment it is text.
    let src = "% version 1.0\npred p : −string\np(x) :- x = \"1.0\" . 0\nmain = 0\n";
    formal(src).unwrap_or_else(|e| panic!("{e}\n{src}"));
}

/// §1.1 (v0.13.9) keeps the place of a number with a suffix free: a number directly followed by a
/// letter, or by `_`, is no program in either syntax. With a space it is what it was, and a name may
/// have digits anywhere after its first character.
#[test]
fn a_number_with_a_suffix_is_no_program() {
    let formal_with = |body: &str| format!("Ext: out : ch(int)\ntable t : −rat rows (1/2)\nmain = {body}\n");
    for (body, says) in [
        ("if 1 < 1then 0 else 0", "`1 then`"),
        ("if 1 < 2 then 0else 0", "`0 else`"),
        ("if t(1/2then) then 0 else 0", "`1/2 then`"),
        ("out⟨2x⟩ . 0", "`2 x`"),
        ("out⟨1e5⟩ . 0", "`1 e5`"),
        ("out⟨-1e5⟩ . 0", "`1 e5`"),
        ("out⟨0x1F⟩ . 0", "`0 x1F`"),
        ("out⟨1_000⟩ . 0", "`1 _000`"),
        ("out⟨2ν⟩ . 0", "`2 ν`"),
        ("out⟨2π⟩ . 0", "`2 π`"),
        ("out⟨7mod 2⟩ . 0", "`7 mod`"),
    ] {
        let src = formal_with(body);
        let e = formal(&src).expect_err(&src);
        assert!(e.contains(says) && e.contains("neither a number nor a name"), "{src}: {e}");
    }
    for body in [
        "if 1 < 1 then 0 else 0",
        "if 1 < 1\nthen 0\nelse 0",
        "if (1) < (1)then (0)else 0",
        "if t(1/2) then 0 else 0",
        "out⟨7 mod 2⟩ . 0",
        "(∃x1:int) x1 = 1 . if x1 < 1 then 0 else 0",
        "(∃x1then:int) x1then = 1 . out⟨x1then⟩ . 0",
        "0 % 1then",
    ] {
        let src = formal_with(body);
        formal(&src).unwrap_or_else(|e| panic!("{e}\n{src}"));
    }
    for (body, ok) in [
        ("if 1 < 1then true else true", false),
        ("X = 1e5", false),
        ("X = 7mod 2", false),
        ("if 1 < 1 then true else true", true),
        ("X = 7 mod 2", true),
        ("X1 = 1, X1 = 1", true),
    ] {
        let src = format!(":- proc p(+int).\np(_) :- {body}.\nmain :- true.\n");
        let got = kl1(&src);
        assert_eq!(got.is_ok(), ok, "{src}: {got:?}");
        if let Err(e) = got {
            assert!(e.contains("neither a number nor a name"), "{src}: {e}");
        }
    }
    let src = "pred p : −string\np(x) :- x = \"1e5\" . 0\nmain = 0\n";
    formal(src).unwrap_or_else(|e| panic!("{e}\n{src}"));
}

/// The looser forms that the parsers took until 0.4.16, by accident, and that no version promises
/// (decided 2026-12-23): each is refused with what to write, and its neighbours are what they were.
#[test]
fn forms_that_were_read_by_accident_are_refused() {
    let zero = "has a leading zero";
    let rows = "a table without rows is declared without `rows`";
    let greek = "cannot name a data type";
    let receive = "stands without parentheses of its own";
    for (src, says) in [
        ("main = 00", zero),
        ("Ext: out : ch(int)\nmain = out⟨1⟩ . 000", zero),
        ("Ext: out : ch(int)\nmain = out⟨007⟩ . 0", "without, `7`"),
        ("Ext: out : ch(int)\nmain = out⟨-00⟩ . 0", zero),
        ("Ext: out : ch(rat)\nmain = out⟨01/2⟩ . 0", "without, `1/2`"),
        ("Ext: out : ch(rat)\nmain = out⟨1/02⟩ . 0", "without, `1/2`"),
        ("table t : −int rows\nmain = 0", rows),
        ("table t : −int rows (1),\nmain = 0", rows),
        ("table t : −int row (1), (2),\nmain = 0", rows),
        ("data φ = a | b\nmain = 0", greek),
        ("data εx(α) = a(α)\nmain = 0", greek),
        ("Ext: i : ch(int)\nmain = i((x)) . 0", receive),
        ("Ext: i : ch(int)\nmain = i(((x))) . 0", receive),
        ("main = (νc:int, 1) c((x)) . 0", receive),
    ] {
        let e = formal(&format!("{src}\n")).expect_err(src);
        assert!(e.contains(says), "{src}: {e}");
    }
    for src in [
        "main = 0",
        "Ext: out : ch(int)\nmain = out⟨-0⟩ . out⟨10⟩ . out⟨100⟩ . 0",
        "Ext: out : ch(rat)\nmain = out⟨0/7⟩ . out⟨10/20⟩ . 0",
        "Ext: out : ch(int)\nmain = (∃x01:int) x01 = 1 . out⟨x01⟩ . 0",
        "table t : −int\nmain = 0",
        "table t : −int rows (1), (2)\nmain = 0",
        "data geo::φ = a | b\nmain = 0",
        "data tree(α) = leaf | node(tree(α), α, tree(α))\nmain = 0",
        "Ext: i : ch(int)\nmain = i(x) . 0",
        "Ext: i : ch(int)\nproc p : +int\np(x) :- 0\nmain = i(x) . p((x)) . 0",
    ] {
        formal(&format!("{src}\n")).unwrap_or_else(|e| panic!("{e}\n{src}"));
    }
    let aggregate = "of an aggregate must be a variable";
    let kl1_with = |body: &str| {
        format!(":- table t(-int) = {{(1)}}.\n:- pred n(-int).\nn(N) :- {body}.\nmain :- true.\n")
    };
    for (src, says) in [
        (kl1_with("N = count{y | t(y)}"), aggregate),
        (kl1_with("N = sum{y : int | t(y)}"), aggregate),
        (kl1_with("N = 07"), zero),
        (":- data φ = a | b.\nmain :- true.\n".to_string(), greek),
    ] {
        let e = kl1(&src).expect_err(&src);
        assert!(e.contains(says), "{src}: {e}");
    }
    for src in [
        kl1_with("N = count{Y | t(Y)}"),
        kl1_with("N = sum{Y : int | t(Y)}"),
        ":- table t(-int) = {}.\nmain :- true.\n".to_string(),
        ":- table t(-int).\nmain :- true.\n".to_string(),
    ] {
        kl1(&src).unwrap_or_else(|e| panic!("{e}\n{src}"));
    }
}

/// A constructor declared twice, with other arguments or in another type, is told of as such,
/// whatever the clauses over it are. (Until 0.4.19 a clause set over the first of these ended
/// the checker with a panic, and others were told of a type that cannot be inferred or of a value
/// that no clause takes.)
#[test]
fn a_constructor_declared_twice_is_refused_before_its_clauses_are_judged() {
    let says = "`p` is already declared as a constant or constructor";
    for data in ["t = p(int) | p", "t = p | p(int)", "t = p(int) | q.\n:- data u = p | r"] {
        for clauses in ["f(p) :- out ! 1.", "f(p(_)) :- out ! 1.", "f(p) :- out ! 1.\nf(_) :- out ! 2."] {
            let src = format!(
                ":- data {data}.\n:- ext out : ch(int).\n:- proc f(+t).\n{clauses}\nmain :- out ! 3.\n"
            );
            let why = kl1(&src).expect_err(&src);
            assert!(why.contains(says), "{why}\n{src}");
        }
    }
    let src = "data t = p(int) | p\nExt: out : ch(int)\nproc f : +t\nf(p) :- out⟨1⟩ . 0\nmain = f(p) . 0\n";
    let why = formal(src).expect_err(src);
    assert!(why.contains(says), "{why}");
}
