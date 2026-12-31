//! Generators of well-typed StreamLog programs, for testing the theorems of specification
//! §4 on an executable model (§6, item 8) and for the randomized backend tests of §5.1.
//!
//! Programs are generated as source text in the formal syntax. The generators keep track
//! of types, groundness and write capabilities as they go, so that every program they
//! produce is well-typed by construction; a test that loads one and finds it rejected has
//! found a fault in the generator or in the checker.
//!
//! [`sources`] finds the programs that the repository holds, and [`edits`] edits a program at
//! random; what comes out may be refused.

pub mod edits;
pub mod sources;
mod values;

pub use values::values_program;

/// A small deterministic random number generator (SplitMix64).
#[derive(Clone, Debug)]
pub struct Rng(u64);

impl Rng {
    pub fn new(seed: u64) -> Rng {
        Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15).wrapping_add(0x1234_5678_9ABC_DEF1))
    }

    pub fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    /// A number in `0..n`; `n` must be positive.
    pub fn below(&mut self, n: usize) -> usize {
        (self.next_u64() % n as u64) as usize
    }

    /// True with probability `num / den`.
    pub fn chance(&mut self, num: usize, den: usize) -> bool {
        self.below(den) < num
    }

    pub fn pick<'a, T>(&mut self, items: &'a [T]) -> &'a T {
        &items[self.below(items.len())]
    }
}

// ---------------------------------------------------------------------------------------
// Concurrent programs: tasks, channels, futures, capabilities, queries

const PRELUDE: &str = "\
data color = red | green | blue
Ext: out : ch(int), outc : ch(color), outs : ch(set(color)), inp : ch(int), outq : ch(rat),
     outl : ch(list(color))

table hue  : −color            rows (green), (red)
table link : −color × −color   rows (red,green), (green,blue), (red,blue)
table loop : −color × −color   rows (red,green), (green,red)

pred walk : −color × −color
walk(x, y) :- link(x, y) . 0
walk(x, y) :- (∃z:color) link(x, z) . walk(z, y) . 0

pred orbit : −color × −color
orbit(x, y) :- loop(x, y) . 0
orbit(x, y) :- (∃z:color) loop(x, z) . orbit(z, y) . 0

pred pick : +set(color) × −color
pick(s, x) :- member(x, s) . 0

pred len : +list(α) × −int
len(l, n) :- (l = nil) . (n = 0) . 0
len(l, n) :- (∃h:α) (∃t:list(α)) (l = cons(h, t)) . (∃m:int) len(t, m) . int::add(m, 1, n) . 0

proc fill : prom(int) × +int
fill(u, n) :- (u := n) . 0
proc relay : +fut(int) × prom(int)
relay(f, u) :- wait f(x) . (u := x) . 0
proc failing : prom(int)
failing(u) :- (1 = 2) . (u := 0) . 0
proc emit : +int
emit(n) :- out⟨n⟩ . 0
proc produce : +ch(int) × +int
produce(c, n) :- c⟨n⟩ . 0
proc consume : +ch(int)
consume(c) :- c(x) . out⟨x⟩ . 0
proc make : −int
make(y) :- (y = 7) . 0
proc pass : prom(int) × prom(int) × +int
pass(u, w, n) :- spawn fill(w, n) . (u := n) . 0
";

const COLORS: [&str; 3] = ["red", "green", "blue"];

/// Predicates and procedures written with patterns and clause sets, for the programs with
/// notation (`concurrent_pair`). [`CORE_PRELUDE`] says the same in the language of the
/// specification, written out by hand: the elaboration of the front end is not consulted.
const NOTATION_PRELUDE: &str = "\
pred total : +list(int) × −int
total([], 0) :- 0
total([h | t], s) :- (∃r:int) total(t, r) . (s = r + h) . 0

pred second : +list(color) × −color
second([_, x | _], x) :- 0
second([x], x) :- 0

proc paint : +color × +int
paint(red, n) :- out⟨n * 2⟩ . 0
paint(c, n) :- n > 1 | outc⟨c⟩ . 0
paint(_, n) :- out⟨-n⟩ . 0

proc count : +int
count(0) :- outc⟨blue⟩ . 0
count(n) :- out⟨n mod 3⟩ . 0
";

/// [`NOTATION_PRELUDE`] in the language of the specification.
const CORE_PRELUDE: &str = "\
pred total : +list(int) × −int
total(l, s) :- (l = nil) . (s = 0) . 0
total(l, s) :- (∃h:int) (∃t:list(int)) (l = cons(h, t)) . (∃r:int) total(t, r) . int::add(r, h, s) . 0

pred second : +list(color) × −color
second(l, y) :- (∃a:color) (∃x:color) (∃r:list(color)) (l = cons(a, cons(x, r))) . (y = x) . 0
second(l, y) :- (∃x:color) (l = cons(x, nil)) . (y = x) . 0

proc paint : +color × +int
paint(c, n) :- if ord::eq(c, red) then (∃t:int) once int::mul(n, 2, t) . out⟨t⟩ . 0 else if ord::lt(1, n) then outc⟨c⟩ . 0 else (∃t:int) once int::sub(0, n, t) . out⟨t⟩ . 0

proc count : +int
count(n) :- if ord::eq(n, 0) then outc⟨blue⟩ . 0 else (∃t:int) once int::mod(n, 3, t) . out⟨t⟩ . 0
";

/// Procedures over channel ends, capabilities in messages and groups, for the programs of
/// specification v0.13 ([`concurrent_v013`]). They read streams to the end, pass ends on in
/// messages, serve requests that bring a promise, fail in groups and nest groups.
const V013_PRELUDE: &str = "\
Ext: outo : ch(std::outcome)
data end = se(snd(int)) | re(rcv(int))

pred sending : +end × −snd(int)
sending(e, o) :- (e = se(o)) . 0
pred receiving : +end × −rcv(int)
receiving(e, i) :- (e = re(i)) . 0

proc feed : +snd(int) × +int
feed(o, n) :- o⟨n⟩ . 0
proc feeds : +snd(int) × +int
feeds(o, n) :- o⟨n⟩ . o⟨7⟩ . 0
proc spoil : +snd(int) × +int
spoil(o, n) :- o⟨n⟩ . (1 = 2) . o⟨n⟩ . 0
proc drain : +rcv(int)
drain(i) :- on i(x) then out⟨x⟩ . drain(i) . 0 else outc⟨blue⟩ . 0
proc sip : +rcv(int)
sip(i) :- i(x) . out⟨x⟩ . 0
proc link2 : +rcv(int) × +snd(int)
link2(i, o) :- on i(x) then o⟨x⟩ . link2(i, o) . 0 else 0
proc serve : +rcv(int ; prom(int))
serve(i) :- on i(x ; u) then (u := x) . serve(i) . 0 else 0
proc once_served : +rcv(int ; prom(int))
once_served(i) :- i(x ; u) . (u := x) . 0
proc request : +snd(int ; prom(int)) × prom(int) × +int
request(a, u, n) :- a⟨n ; u⟩ . 0
proc open : +rcv(end)
open(j) :- on j(e) then using(e) . open(j) . 0 else 0
proc using : +end
using(e) :- (∃o:snd(int)) if sending(e, o) then o⟨9⟩ . 0 else (∃i:rcv(int)) once receiving(e, i) . sip(i) . 0
proc try : +int
try(n) :- (n = 1) . out⟨n⟩ . 0
proc crew : +snd(int) × +int
crew(o, n) :- spawn feed(o, n) . spawn try(n) . 0
proc nest : +int
nest(n) :- (νw:std::outcome) group w! try(n) . wait w(r) . outo⟨r⟩ . 0
proc nested : prom(int) × +int
nested(u, n) :- (νw:std::outcome) group w! fill(u, n) . (n = 1) . wait w(r) . outo⟨r⟩ . 0
";

/// What a process under construction may use.
#[derive(Clone, Default)]
struct Env {
    /// Variables known to be ground, by type.
    ints: Vec<String>,
    colors: Vec<String>,
    sets: Vec<String>,
    /// Channels of integers and futures of integers in scope.
    chans: Vec<String>,
    futs: Vec<String>,
    /// Ground variables of type `rat` (only programs with notation have them).
    rats: Vec<String>,
    /// The terms of specification v0.13 in scope, by type: `snd(int)` and `rcv(int)`, the
    /// ends of channels whose messages carry a promise, and those of channels of ends.
    sends: Vec<String>,
    recvs: Vec<String>,
    asks: Vec<String>,
    serves: Vec<String>,
    end_sends: Vec<String>,
    end_recvs: Vec<String>,
    /// Futures of the outcomes of groups.
    outcomes: Vec<String>,
}

/// The number in a generated name, which grows in the order of the binders.
fn number(name: &str) -> usize {
    name.chars().filter(char::is_ascii_digit).collect::<String>().parse().unwrap_or(0)
}

/// How the capability `f` is written: a future's as `f!`, a promise variable (`u…`, received
/// in a message) by its name.
fn cap(f: &str) -> String {
    if f.starts_with('u') { f.to_string() } else { format!("{f}!") }
}

/// A process written twice: with notation, and in the language of the specification. The
/// two are one text wherever the generator writes no notation.
type Pair = (String, String);

/// The same text in both forms.
fn same(s: String) -> Pair {
    (s.clone(), s)
}

/// `p` in front of both forms of `rest`.
fn pre(p: &str, rest: Pair) -> Pair {
    (format!("{p}{}", rest.0), format!("{p}{}", rest.1))
}

/// `n` in front of the form with notation, `c` in front of the other.
fn pre2(n: &str, c: &str, rest: Pair) -> Pair {
    (format!("{n}{}", rest.0), format!("{c}{}", rest.1))
}

/// An integer expression of the notation (docs/language/syntax.md, *Arithmetic*).
#[derive(Clone)]
enum Expr {
    Atom(String),
    Neg(Box<Expr>),
    Bin(&'static str, Box<Expr>, Box<Expr>),
}

impl Expr {
    /// As the notation writes it, every operation in parentheses.
    fn written(&self) -> String {
        match self {
            Expr::Atom(a) => a.clone(),
            Expr::Neg(e) => match &**e {
                Expr::Atom(a) => format!("-{a}"),
                e => format!("-({})", e.written()),
            },
            // A rational literal is one token, so `x / 3/4` would read against the left
            // associativity of `/`, and the reader refuses it: it is written `x / (3/4)`.
            Expr::Bin("/", a, b) if matches!(&**b, Expr::Atom(x) if x.contains('/')) => {
                format!("({} / ({}))", a.written(), b.written())
            }
            Expr::Bin(op, a, b) => format!("({} {op} {})", a.written(), b.written()),
        }
    }

    fn vars(&self, out: &mut Vec<String>) {
        match self {
            Expr::Atom(a) if a.starts_with(|c: char| c.is_ascii_alphabetic()) => {
                if !out.contains(a) {
                    out.push(a.clone());
                }
            }
            Expr::Atom(_) => {}
            Expr::Neg(e) => e.vars(out),
            Expr::Bin(_, a, b) => {
                a.vars(out);
                b.vars(out);
            }
        }
    }
}

struct Gen<'r> {
    rng: &'r mut Rng,
    fresh: usize,
    /// Actions still to be generated in the whole program.
    budget: usize,
    /// Whether to write notation: then each production gives both forms.
    notation: bool,
    /// Whether to write the constructs of specification v0.13.
    v013: bool,
    /// The predicates the core form needs for the conditions it spells out.
    extra: Vec<String>,
}

impl Gen<'_> {
    fn fresh(&mut self, stem: &str) -> String {
        self.fresh += 1;
        format!("{stem}{}", self.fresh)
    }

    fn int(&mut self, env: &Env) -> String {
        if !env.ints.is_empty() && self.rng.chance(1, 2) {
            self.rng.pick(&env.ints).clone()
        } else {
            self.rng.below(4).to_string()
        }
    }

    fn color(&mut self, env: &Env) -> String {
        if !env.colors.is_empty() && self.rng.chance(1, 2) {
            self.rng.pick(&env.colors).clone()
        } else {
            self.rng.pick(&COLORS).to_string()
        }
    }

    /// An integer expression over the ground integers of `env`, at most `depth` deep.
    fn expr(&mut self, env: &Env, depth: usize) -> Expr {
        if depth == 0 || self.rng.chance(1, 3) {
            return Expr::Atom(self.int(env));
        }
        if self.rng.chance(1, 6) {
            return Expr::Neg(Box::new(self.expr(env, depth - 1)));
        }
        let op = *self.rng.pick(&["+", "-", "*", "+", "-", "*", "div", "mod"]);
        let a = self.expr(env, depth - 1);
        let b = self.expr(env, depth - 1);
        Expr::Bin(op, Box::new(a), Box::new(b))
    }

    /// An expression with an operator at its top.
    fn operation(&mut self, env: &Env, depth: usize) -> Expr {
        if self.rng.chance(1, 6) {
            return Expr::Neg(Box::new(self.expr(env, depth - 1)));
        }
        let op = *self.rng.pick(&["+", "-", "*", "+", "-", "*", "div", "mod"]);
        let a = self.expr(env, depth - 1);
        let b = self.expr(env, depth - 1);
        Expr::Bin(op, Box::new(a), Box::new(b))
    }

    /// A rational atom: a variable of type `rat`, an integer (of type `rat` here, §1.2) or
    /// a rational literal such as `3/4` or `2/2`.
    fn rat_atom(&mut self, env: &Env) -> String {
        if !env.rats.is_empty() && self.rng.chance(1, 3) {
            self.rng.pick(&env.rats).clone()
        } else if self.rng.chance(1, 3) {
            self.rng.below(4).to_string()
        } else {
            format!("{}/{}", self.rng.below(5), 1 + self.rng.below(4))
        }
    }

    /// A rational expression with an operator at its top: `+`, `-`, `*`, `/` and negation.
    fn rat_operation(&mut self, env: &Env, depth: usize) -> Expr {
        if depth > 1 && self.rng.chance(1, 6) {
            return Expr::Neg(Box::new(self.rat_operation(env, depth - 1)));
        }
        let op = *self.rng.pick(&["+", "-", "*", "/"]);
        let operand = |g: &mut Self| {
            if depth > 1 && g.rng.chance(1, 3) {
                g.rat_operation(env, depth - 1)
            } else {
                Expr::Atom(g.rat_atom(env))
            }
        };
        let a = operand(self);
        let b = operand(self);
        Expr::Bin(op, Box::new(a), Box::new(b))
    }

    /// The calls that compute `e`, innermost first and left to right, each with a fresh
    /// local, in `once`s for a process or as atoms for a pure goal; and the term that holds
    /// its value.
    fn spelled(&mut self, e: &Expr, in_once: bool, calls: &mut String) -> String {
        self.spelled_as(e, in_once, "int", calls)
    }

    /// The same at the type `ty`, `int` or `rat`: the built-ins of that namespace (§1.8).
    fn spelled_as(&mut self, e: &Expr, in_once: bool, ty: &str, calls: &mut String) -> String {
        let call = |g: &mut Self, f: &str, a: String, b: String, calls: &mut String| {
            let t = g.fresh("t");
            let once = if in_once { "once " } else { "" };
            calls.push_str(&format!("(∃{t}:{ty}) {once}{ty}::{f}({a}, {b}, {t}) . "));
            t
        };
        match e {
            Expr::Atom(a) => a.clone(),
            Expr::Neg(x) => {
                let a = self.spelled_as(x, in_once, ty, calls);
                call(self, "sub", "0".into(), a, calls)
            }
            Expr::Bin(op, x, y) => {
                let a = self.spelled_as(x, in_once, ty, calls);
                let b = self.spelled_as(y, in_once, ty, calls);
                let f = match *op {
                    "+" => "add",
                    "-" => "sub",
                    "*" => "mul",
                    "div" | "/" => "div",
                    _ => "mod",
                };
                call(self, f, a, b, calls)
            }
        }
    }

    /// A predicate for the core form: its name, given the parameters (name, mode and type)
    /// and the body of its one clause. A predicate has at least one parameter, so one
    /// without any gets an input it does not use, and is called with `0`.
    fn predicate(&mut self, params: &[(String, &str, &str)], body: &str) -> (String, Vec<String>) {
        let name = self.fresh("g");
        let mut params = params.to_vec();
        let mut args: Vec<String> = params.iter().map(|(x, _, _)| x.clone()).collect();
        if params.is_empty() {
            params.push(("d".into(), "+", "int"));
            args.push("0".into());
        }
        let sig = params.iter().map(|(_, m, t)| format!("{m}{t}")).collect::<Vec<_>>().join(" × ");
        let head = params.iter().map(|(x, _, _)| x.clone()).collect::<Vec<_>>().join(", ");
        self.extra.push(format!("pred {name} : {sig}\n{name}({head}) :- {body}0\n"));
        (name, args)
    }

    /// The type of a ground variable of `env`.
    fn type_of(env: &Env, x: &str) -> &'static str {
        if env.colors.iter().any(|c| c == x) { "color" } else { "int" }
    }

    /// Ends a process: every capability it still owns is bound, then `0`.
    fn finish(&mut self, env: &Env, caps: &[String]) -> String {
        let mut out = String::new();
        for f in caps {
            out.push_str(&format!("({} := {}) . ", cap(f), self.int(env)));
        }
        out.push('0');
        out
    }

    /// A sequential-or-parallel process that uses each capability in `caps` exactly once
    /// on every path, in both forms.
    fn proc(&mut self, mut env: Env, mut caps: Vec<String>, depth: usize) -> Pair {
        if self.budget == 0 || depth == 0 {
            return same(self.finish(&env, &caps));
        }
        self.budget -= 1;
        if self.v013 && self.rng.chance(2, 3) {
            return same(self.v013(env, caps, depth));
        }
        let rest = |g: &mut Self, env: Env, caps: Vec<String>| g.proc(env, caps, depth - 1);
        // With notation, every other action is one of the productions that write it; without,
        // the draws are those the generator made before the notation was added.
        let choice =
            if self.notation && self.rng.chance(1, 2) { 32 + self.rng.below(9) } else { self.rng.below(32) };
        match choice {
            0 | 1 => {
                let f = self.fresh("f");
                env.futs.push(f.clone());
                caps.push(f.clone());
                pre(&format!("(ν{f}:int) "), rest(self, env, caps))
            }
            2 => {
                let c = self.fresh("c");
                let capacity = 1 + self.rng.below(3);
                env.chans.push(c.clone());
                pre(&format!("(ν{c}:int, {capacity}) "), rest(self, env, caps))
            }
            3 => {
                let x = self.fresh("x");
                let value = self.int(&env);
                env.ints.push(x.clone());
                pre(&format!("(∃{x}:int) ({x} = {value}) . "), rest(self, env, caps))
            }
            4 => {
                let v = self.int(&env);
                pre(&format!("out⟨{v}⟩ . "), rest(self, env, caps))
            }
            5 => {
                // An input from the environment.
                let x = self.fresh("x");
                env.ints.push(x.clone());
                pre(&format!("inp({x}) . "), rest(self, env, caps))
            }
            6 if !env.chans.is_empty() => {
                let c = self.rng.pick(&env.chans).clone();
                let v = self.int(&env);
                pre(&format!("{c}⟨{v}⟩ . "), rest(self, env, caps))
            }
            7 if !env.chans.is_empty() => {
                let c = self.rng.pick(&env.chans).clone();
                let x = self.fresh("x");
                env.ints.push(x.clone());
                pre(&format!("{c}({x}) . "), rest(self, env, caps))
            }
            8 | 9 if !env.futs.is_empty() => {
                let f = self.rng.pick(&env.futs).clone();
                let x = self.fresh("x");
                env.ints.push(x.clone());
                pre(&format!("wait {f}({x}) . "), rest(self, env, caps))
            }
            10 if !caps.is_empty() => {
                let f = caps.remove(self.rng.below(caps.len()));
                let v = self.int(&env);
                pre(&format!("({} := {v}) . ", cap(&f)), rest(self, env, caps))
            }
            11 | 12 if !caps.is_empty() => {
                let f = caps.remove(self.rng.below(caps.len()));
                let n = self.int(&env);
                let how = if self.rng.chance(2, 3) { "spawn " } else { "" };
                pre(&format!("{how}fill({}, {n}) . ", cap(&f)), rest(self, env, caps))
            }
            13 if !caps.is_empty() && env.futs.len() >= 2 => {
                let f = caps.remove(self.rng.below(caps.len()));
                let others: Vec<String> = env.futs.iter().filter(|g| **g != f).cloned().collect();
                let g = self.rng.pick(&others).clone();
                pre(&format!("spawn relay({g}, {}) . ", cap(&f)), rest(self, env, caps))
            }
            14 if caps.len() >= 2 => {
                let f = caps.remove(self.rng.below(caps.len()));
                let g = caps.remove(self.rng.below(caps.len()));
                let n = self.int(&env);
                let how = if self.rng.chance(1, 2) { "spawn " } else { "" };
                pre(&format!("{how}pass({}, {}, {n}) . ", cap(&f), cap(&g)), rest(self, env, caps))
            }
            15 if !caps.is_empty() => {
                let f = caps.remove(self.rng.below(caps.len()));
                pre(&format!("spawn failing({}) . ", cap(&f)), rest(self, env, caps))
            }
            16 => {
                let v = self.int(&env);
                pre(&format!("spawn emit({v}) . "), rest(self, env, caps))
            }
            17 if !env.chans.is_empty() => {
                let c = self.rng.pick(&env.chans).clone();
                if self.rng.chance(1, 2) {
                    let v = self.int(&env);
                    pre(&format!("spawn produce({c}, {v}) . "), rest(self, env, caps))
                } else {
                    pre(&format!("spawn consume({c}) . "), rest(self, env, caps))
                }
            }
            18 => {
                let x = self.fresh("x");
                env.ints.push(x.clone());
                pre(&format!("(∃{x}:int) make({x}) . "), rest(self, env, caps))
            }
            19 | 20 => {
                // `|` ends the sequence: the capabilities are split between the two sides.
                let mut left = Vec::new();
                let mut right = Vec::new();
                for f in caps {
                    if self.rng.chance(1, 2) { left.push(f) } else { right.push(f) }
                }
                let p = self.proc(env.clone(), left, depth - 1);
                let q = self.proc(env, right, depth - 1);
                (format!("( {} | {} )", p.0, q.0), format!("( {} | {} )", p.1, q.1))
            }
            21 => {
                // `if` ends the sequence: both branches use the same capabilities, and only
                // the then-branch sees the bindings of the query.
                let x = self.fresh("x");
                let query = match self.rng.below(3) {
                    0 => format!("hue({x})"),
                    1 => format!("link({}, {x})", self.color(&env)),
                    _ => format!("link({x}, red)"),
                };
                let mut then_env = env.clone();
                then_env.colors.push(x.clone());
                let p = self.proc(then_env, caps.clone(), depth - 1);
                let q = self.proc(env, caps, depth - 1);
                let head = format!("(∃{x}:color) if {query} then ");
                (format!("{head}{} else {}", p.0, q.0), format!("{head}{} else {}", p.1, q.1))
            }
            22 => {
                let x = self.fresh("x");
                let query = match self.rng.below(3) {
                    0 => format!("hue({x})"),
                    1 => format!("walk({}, {x})", self.color(&env)),
                    _ => format!("link({x}, {})", self.color(&env)),
                };
                env.colors.push(x.clone());
                pre(&format!("(∃{x}:color) once {query} . outc⟨{x}⟩ . "), rest(self, env, caps))
            }
            23 => {
                let s = self.fresh("s");
                let y = self.fresh("y");
                let from = self.color(&env);
                // Depth-first `all` only where the search is finite; `orbit` runs over a cycle.
                let (op, pred) = match self.rng.below(5) {
                    0 => ("all", "link"),
                    1 => ("all", "walk"),
                    2 => ("tabled all", "walk"),
                    3 => ("@gpu all", "orbit"),
                    _ => ("tabled all", "orbit"),
                };
                env.sets.push(s.clone());
                pre(
                    &format!(
                        "(∃{s}:set(color)) (∃{y}:color) ({s} = {op}({y} : {pred}({from}, {y}))) . outs⟨{s}⟩ . "
                    ),
                    rest(self, env, caps),
                )
            }
            24 if !env.sets.is_empty() => {
                let s = self.rng.pick(&env.sets).clone();
                let x = self.fresh("x");
                env.colors.push(x.clone());
                pre(&format!("(∃{x}:color) once pick({s}, {x}) . outc⟨{x}⟩ . "), rest(self, env, caps))
            }
            25 => match self.rng.below(3) {
                // A failing equation: the task fails and poisons what it owns.
                0 => pre("(1 = 2) . ", rest(self, env, caps)),
                _ => {
                    let c = self.color(&env);
                    pre(&format!("outc⟨{c}⟩ . "), rest(self, env, caps))
                }
            },
            26 => {
                // Arithmetic (§1.8). A division by zero has no completion: the query
                // fails, and with it the task.
                let y = self.fresh("y");
                let (a, b) = (self.int(&env), self.int(&env));
                let f = *self.rng.pick(&["add", "sub", "mul", "div", "mod"]);
                env.ints.push(y.clone());
                pre(&format!("(∃{y}:int) once int::{f}({a}, {b}, {y}) . out⟨{y}⟩ . "), rest(self, env, caps))
            }
            27 => {
                // A test chooses the branch; as with every `if`, both use the capabilities.
                let (a, b) = if self.rng.chance(1, 2) {
                    (self.int(&env), self.int(&env))
                } else {
                    (self.color(&env), self.color(&env))
                };
                let t = *self.rng.pick(&["lt", "le", "eq", "ne"]);
                let p = self.proc(env.clone(), caps.clone(), depth - 1);
                let q = self.proc(env, caps, depth - 1);
                let head = format!("if ord::{t}({a}, {b}) then ");
                (format!("{head}{} else {}", p.0, q.0), format!("{head}{} else {}", p.1, q.1))
            }
            28 if !env.sets.is_empty() => {
                // The set built-ins on a set the program computed: min and max fail on the
                // empty set.
                let s = self.rng.pick(&env.sets).clone();
                match self.rng.below(3) {
                    0 => {
                        let n = self.fresh("n");
                        env.ints.push(n.clone());
                        pre(
                            &format!("(∃{n}:int) once set::card({s}, {n}) . out⟨{n}⟩ . "),
                            rest(self, env, caps),
                        )
                    }
                    1 => {
                        let x = self.fresh("x");
                        let f = *self.rng.pick(&["min", "max"]);
                        env.colors.push(x.clone());
                        pre(
                            &format!("(∃{x}:color) once set::{f}({s}, {x}) . outc⟨{x}⟩ . "),
                            rest(self, env, caps),
                        )
                    }
                    _ => {
                        let t = self.fresh("s");
                        let c = self.color(&env);
                        let f = *self.rng.pick(&["insert", "union", "inter", "diff"]);
                        let other = if f == "insert" { c } else { self.rng.pick(&env.sets).clone() };
                        env.sets.push(t.clone());
                        pre(
                            &format!("(∃{t}:set(color)) once set::{f}({other}, {s}, {t}) . outs⟨{t}⟩ . "),
                            rest(self, env, caps),
                        )
                    }
                }
            }
            29 if !env.sets.is_empty() => {
                // A set as a list in canonical order (§1.8), and a predicate with a type
                // parameter at the instance `color` (§1.9).
                let s = self.rng.pick(&env.sets).clone();
                let (l, n) = (self.fresh("l"), self.fresh("n"));
                env.ints.push(n.clone());
                pre(
                    &format!(
                        "(∃{l}:list(color)) once set::to_list({s}, {l}) . outl⟨{l}⟩ . (∃{n}:int) once len({l}, {n}) . out⟨{n}⟩ . "
                    ),
                    rest(self, env, caps),
                )
            }
            30 => {
                // The same predicate at two instances: `int` and `color`.
                let n = self.fresh("n");
                let list = if self.rng.chance(1, 2) {
                    format!("cons({}, cons({}, nil))", self.int(&env), self.int(&env))
                } else {
                    format!("cons({}, nil)", self.color(&env))
                };
                env.ints.push(n.clone());
                pre(&format!("(∃{n}:int) once len({list}, {n}) . out⟨{n}⟩ . "), rest(self, env, caps))
            }
            31 => {
                // Exact rationals (§1.2, §1.8). A division by zero has no completion.
                let q = self.fresh("q");
                let lits = ["1/2", "-3/4", "2", "0", "4/2", "-1"];
                let (a, b) = (*self.rng.pick(&lits), *self.rng.pick(&lits));
                let call = match self.rng.below(5) {
                    0 => format!("rat::add({a}, {b}, {q})"),
                    1 => format!("rat::sub({a}, {b}, {q})"),
                    2 => format!("rat::mul({a}, {b}, {q})"),
                    3 => format!("rat::div({a}, {b}, {q})"),
                    _ => format!("rat::make({}, {}, {q})", self.int(&env), self.int(&env)),
                };
                pre(&format!("(∃{q}:rat) once {call} . outq⟨{q}⟩ . "), rest(self, env, caps))
            }
            // From here on, only with notation (docs/language/syntax.md, *Operators and lists*,
            // *Patterns and clause sets*): each production writes the construct, and the
            // core form spells out what it means, without the front end's elaboration.
            32 | 33 => {
                // An expression in an action: its calls in `once`s before it, so that a
                // division by zero fails the task.
                let e = self.operation(&env, 2);
                let mut calls = String::new();
                let t = self.spelled(&e, true, &mut calls);
                if self.rng.chance(1, 2) {
                    pre2(
                        &format!("out⟨{}⟩ . ", e.written()),
                        &format!("{calls}out⟨{t}⟩ . "),
                        rest(self, env, caps),
                    )
                } else {
                    let y = self.fresh("y");
                    env.ints.push(y.clone());
                    pre2(
                        &format!("(∃{y}:int) ({y} = {}) . ", e.written()),
                        &format!("(∃{y}:int) {calls}({y} = {t}) . "),
                        rest(self, env, caps),
                    )
                }
            }
            34 => {
                // A comparison of expressions chooses the branch. If it has no answer (a
                // division by zero), the else-branch is taken: the core form puts the test
                // in a predicate of its own, where a failure is a failure of the condition.
                let ints = self.rng.chance(2, 3);
                let (a, b, mut calls, ta, tb, vars) = if ints {
                    let (x, y) = (self.operation(&env, 2), self.expr(&env, 1));
                    let mut calls = String::new();
                    let ta = self.spelled(&x, false, &mut calls);
                    let tb = self.spelled(&y, false, &mut calls);
                    let mut vars = Vec::new();
                    x.vars(&mut vars);
                    y.vars(&mut vars);
                    (x.written(), y.written(), calls, ta, tb, vars)
                } else {
                    let (x, y) = (self.color(&env), self.color(&env));
                    let vars = [&x, &y]
                        .iter()
                        .filter(|v| env.colors.contains(v))
                        .map(|v| (*v).clone())
                        .collect::<Vec<_>>();
                    let mut unique = Vec::new();
                    for v in vars {
                        if !unique.contains(&v) {
                            unique.push(v);
                        }
                    }
                    (x.clone(), y.clone(), String::new(), x, y, unique)
                };
                let (op, test) = *self.rng.pick(&[
                    ("<", ("lt", false)),
                    ("=<", ("le", false)),
                    ("≤", ("le", false)),
                    (">", ("lt", true)),
                    (">=", ("le", true)),
                    ("==", ("eq", false)),
                    ("\\==", ("ne", false)),
                    ("≠", ("ne", false)),
                ]);
                let (f, swap) = test;
                let (l, r) = if swap { (tb, ta) } else { (ta, tb) };
                calls.push_str(&format!("ord::{f}({l}, {r}) . "));
                let params: Vec<(String, &str, &str)> =
                    vars.iter().map(|v| (v.clone(), "+", Self::type_of(&env, v))).collect();
                let (g, args) = self.predicate(&params, &calls);
                let p = self.proc(env.clone(), caps.clone(), depth - 1);
                let q = self.proc(env, caps, depth - 1);
                (
                    format!("if {a} {op} {b} then {} else {}", p.0, q.0),
                    format!("if {g}({}) then {} else {}", args.join(", "), p.1, q.1),
                )
            }
            35 | 36 => {
                // A condition of several atoms, as the condition of `if` or the query of
                // `once`: its binding reaches the then-branch, or what follows.
                let x = self.fresh("x");
                let (c, d) = (self.color(&env), self.color(&env));
                let linked = self.rng.chance(1, 2);
                let first = if linked { format!("link({c}, {x})") } else { format!("hue({x})") };
                let test = *self.rng.pick(&["\\==", "<", ">=", "=="]);
                let ord = match test {
                    "\\==" => format!("ord::ne({x}, {d})"),
                    "<" => format!("ord::lt({x}, {d})"),
                    ">=" => format!("ord::le({d}, {x})"),
                    _ => format!("ord::eq({x}, {d})"),
                };
                // The parameters: `x`, bound by the condition, and the ground variables it uses.
                let mut params: Vec<(String, &str, &str)> = vec![(x.clone(), "−", "color")];
                for (v, used) in [(&c, linked), (&d, true)] {
                    if used && env.colors.contains(v) && !params.iter().any(|(p, _, _)| p == v) {
                        params.push((v.clone(), "+", "color"));
                    }
                }
                let (g, args) = self.predicate(&params, &format!("{first} . {ord} . "));
                let call = format!("{g}({})", args.join(", "));
                let condition = format!("{first} . {x} {test} {d}");
                if self.rng.chance(1, 2) {
                    let mut then_env = env.clone();
                    then_env.colors.push(x.clone());
                    let p = self.proc(then_env, caps.clone(), depth - 1);
                    let q = self.proc(env, caps, depth - 1);
                    (
                        format!("(∃{x}:color) if {condition} then {} else {}", p.0, q.0),
                        format!("(∃{x}:color) if {call} then {} else {}", p.1, q.1),
                    )
                } else {
                    env.colors.push(x.clone());
                    pre2(
                        &format!("(∃{x}:color) once ({condition}) . outc⟨{x}⟩ . "),
                        &format!("(∃{x}:color) once {call} . outc⟨{x}⟩ . "),
                        rest(self, env, caps),
                    )
                }
            }
            37 => {
                // Lists: the notation and `cons`/`nil`.
                let n = self.rng.below(4);
                let items: Vec<String> = (0..n).map(|_| self.color(&env)).collect();
                let cons = items.iter().rev().fold("nil".to_string(), |t, h| format!("cons({h}, {t})"));
                let written = if n >= 2 && self.rng.chance(1, 2) {
                    format!("[{} | [{}]]", items[0], items[1..].join(", "))
                } else {
                    format!("[{}]", items.join(", "))
                };
                pre2(&format!("outl⟨{written}⟩ . "), &format!("outl⟨{cons}⟩ . "), rest(self, env, caps))
            }
            38 => {
                // Predicates with patterns in their heads, called with lists.
                if self.rng.chance(1, 2) {
                    let s = self.fresh("s");
                    let n = self.rng.below(4);
                    let elements: Vec<Expr> = (0..n).map(|_| self.expr(&env, 1)).collect();
                    let mut calls = String::new();
                    let terms: Vec<String> =
                        elements.iter().map(|e| self.spelled(e, true, &mut calls)).collect();
                    let cons = terms.iter().rev().fold("nil".to_string(), |t, h| format!("cons({h}, {t})"));
                    let written =
                        format!("[{}]", elements.iter().map(Expr::written).collect::<Vec<_>>().join(", "));
                    env.ints.push(s.clone());
                    pre2(
                        &format!("(∃{s}:int) once total({written}, {s}) . out⟨{s}⟩ . "),
                        &format!("{calls}(∃{s}:int) once total({cons}, {s}) . out⟨{s}⟩ . "),
                        rest(self, env, caps),
                    )
                } else {
                    let x = self.fresh("x");
                    let n = self.rng.below(4);
                    let items: Vec<String> = (0..n).map(|_| self.color(&env)).collect();
                    let cons = items.iter().rev().fold("nil".to_string(), |t, h| format!("cons({h}, {t})"));
                    env.colors.push(x.clone());
                    pre2(
                        &format!("(∃{x}:color) once second([{}], {x}) . outc⟨{x}⟩ . ", items.join(", ")),
                        &format!("(∃{x}:color) once second({cons}, {x}) . outc⟨{x}⟩ . "),
                        rest(self, env, caps),
                    )
                }
            }
            39 => {
                // Procedures written as clause sets, called or spawned with an expression.
                let e = self.operation(&env, 1);
                let mut calls = String::new();
                let t = self.spelled(&e, true, &mut calls);
                let how = if self.rng.chance(1, 2) { "spawn " } else { "" };
                if self.rng.chance(1, 2) {
                    let c = self.color(&env);
                    pre2(
                        &format!("{how}paint({c}, {}) . ", e.written()),
                        &format!("{calls}{how}paint({c}, {t}) . "),
                        rest(self, env, caps),
                    )
                } else {
                    pre2(
                        &format!("{how}count({}) . ", e.written()),
                        &format!("{calls}{how}count({t}) . "),
                        rest(self, env, caps),
                    )
                }
            }
            40 => {
                // A rational expression (§1.2, *Operators and lists*): exact, with a
                // division by zero failing the task, in both forms.
                let e = self.rat_operation(&env, 3);
                let mut calls = String::new();
                let t = self.spelled_as(&e, true, "rat", &mut calls);
                if self.rng.chance(1, 2) {
                    pre2(
                        &format!("outq⟨{}⟩ . ", e.written()),
                        &format!("{calls}outq⟨{t}⟩ . "),
                        rest(self, env, caps),
                    )
                } else {
                    let r = self.fresh("r");
                    let (written, core) = (
                        format!("(∃{r}:rat) ({r} = {}) . ", e.written()),
                        format!("(∃{r}:rat) {calls}({r} = {t}) . "),
                    );
                    env.rats.push(r);
                    pre2(&written, &core, rest(self, env, caps))
                }
            }
            // The production drawn does not apply here: fall back to an output.
            _ => {
                let v = self.int(&env);
                pre(&format!("out⟨{v}⟩ . "), rest(self, env, caps))
            }
        }
    }
}

impl Gen<'_> {
    /// One of `items`, if there is one.
    fn one(&mut self, items: &[String]) -> Option<String> {
        if items.is_empty() { None } else { Some(self.rng.pick(items).clone()) }
    }

    /// One of `caps`, taken out of it, if there is one.
    fn take(&mut self, caps: &mut Vec<String>) -> Option<String> {
        if caps.is_empty() { None } else { Some(caps.remove(self.rng.below(caps.len()))) }
    }

    /// A call that a group or a `spawn` can start: it moves what it needs out of `caps`.
    fn member(&mut self, env: &Env, caps: &mut Vec<String>) -> String {
        let n = self.int(env);
        let call = match self.rng.below(12) {
            0 | 1 => self.take(caps).map(|f| format!("fill({}, {n})", cap(&f))),
            2 => self.take(caps).map(|f| format!("failing({})", cap(&f))),
            3 => self.take(caps).map(|f| format!("nested({}, {n})", cap(&f))),
            4 => self.one(&env.sends).map(|o| format!("feeds({o}, {n})")),
            5 => self.one(&env.sends).map(|o| format!("spoil({o}, {n})")),
            6 => self.one(&env.sends).map(|o| format!("crew({o}, {n})")),
            7 => self.one(&env.recvs).map(|i| format!("drain({i})")),
            8 => self.one(&env.recvs).map(|i| format!("sip({i})")),
            9 => Some(format!("nest({n})")),
            10 => self
                .one(&env.asks)
                .and_then(|a| self.take(caps).map(|f| format!("request({a}, {}, {n})", cap(&f)))),
            _ => None,
        };
        call.unwrap_or_else(|| format!("try({n})"))
    }

    /// The next action, one of those that specification v0.13 adds, and the process after it.
    /// A production that needs a channel, a capability or an outcome that is not in scope
    /// makes one instead.
    fn v013(&mut self, mut env: Env, mut caps: Vec<String>, depth: usize) -> String {
        let choice = self.rng.below(22);
        let action = match choice {
            // Channels used through their ends: closed and abandoned as the ends go.
            0 | 1 => self.end_channel(&mut env),
            2 | 3 => match self.one(&env.sends) {
                Some(o) => format!("{o}⟨{}⟩ . ", self.int(&env)),
                None => self.end_channel(&mut env),
            },
            4 => match self.one(&env.recvs) {
                Some(i) => {
                    let x = self.fresh("x");
                    env.ints.push(x.clone());
                    format!("{i}({x}) . ")
                }
                None => self.end_channel(&mut env),
            },
            // `on` ends the sequence, and both branches use the same capabilities. A channel
            // under its one name and one of the environment have no end.
            5..=7 => {
                let from = match self.rng.below(6) {
                    0 => self.one(&env.chans),
                    1 => Some("inp".to_string()),
                    _ => self.one(&env.recvs),
                };
                match from {
                    Some(i) => {
                        let x = self.fresh("x");
                        let mut then_env = env.clone();
                        then_env.ints.push(x.clone());
                        let p = self.proc(then_env, caps.clone(), depth - 1).1;
                        let q = self.proc(env, caps, depth - 1).1;
                        return format!("on {i}({x}) then {p} else {q}");
                    }
                    None => self.end_channel(&mut env),
                }
            }
            8 => match (self.one(&env.recvs), self.one(&env.sends)) {
                // Only to a channel made later, so that no message goes round for ever.
                (Some(i), Some(o)) if number(&i) < number(&o) && self.rng.chance(1, 2) => {
                    format!("spawn link2({i}, {o}) . ")
                }
                (Some(i), _) => format!("spawn drain({i}) . "),
                _ => self.end_channel(&mut env),
            },
            // Promises in messages.
            9 => {
                let a = self.fresh("a");
                let capacity = 1 + self.rng.below(2);
                env.asks.push(format!("{a}⁺"));
                env.serves.push(format!("{a}⁻"));
                format!("(ν{a}:int ; prom(int), {capacity}) ")
            }
            10 | 11 if !env.asks.is_empty() => match self.take(&mut caps) {
                Some(f) => {
                    let a = self.rng.pick(&env.asks).clone();
                    format!("{a}⟨{} ; {}⟩ . ", self.int(&env), cap(&f))
                }
                None => {
                    let f = self.fresh("f");
                    env.futs.push(f.clone());
                    caps.push(f.clone());
                    format!("(ν{f}:int) ")
                }
            },
            12 if !env.serves.is_empty() => {
                let i = self.rng.pick(&env.serves).clone();
                let (x, u) = (self.fresh("x"), self.fresh("u"));
                if self.rng.chance(1, 2) {
                    env.ints.push(x.clone());
                    caps.push(u.clone());
                    format!("{i}({x} ; {u}) . ")
                } else {
                    let (mut then_env, mut then_caps) = (env.clone(), caps.clone());
                    then_env.ints.push(x.clone());
                    then_caps.push(u.clone());
                    let p = self.proc(then_env, then_caps, depth - 1).1;
                    let q = self.proc(env, caps, depth - 1).1;
                    return format!("on {i}({x} ; {u}) then {p} else {q}");
                }
            }
            13 if !env.serves.is_empty() => {
                let i = self.rng.pick(&env.serves).clone();
                format!("spawn {}({i}) . ", self.rng.pick(&["serve", "serve", "once_served"]))
            }
            // Ends in messages.
            14 => {
                let b = self.fresh("b");
                env.end_sends.push(format!("{b}⁺"));
                env.end_recvs.push(format!("{b}⁻"));
                format!("(ν{b}:end, 1) ")
            }
            15 if !env.end_sends.is_empty() => {
                let b = self.rng.pick(&env.end_sends).clone();
                let send = self.rng.chance(1, 2);
                match self.one(if send { &env.sends } else { &env.recvs }) {
                    Some(e) => format!("{b}⟨{}({e})⟩ . ", if send { "se" } else { "re" }),
                    None => self.end_channel(&mut env),
                }
            }
            16 if !env.end_recvs.is_empty() => {
                format!("spawn open({}) . ", self.rng.pick(&env.end_recvs))
            }
            // Groups and their outcomes.
            17..=19 => {
                let w = self.fresh("w");
                let call = self.member(&env, &mut caps);
                env.outcomes.push(w.clone());
                format!("(ν{w}:std::outcome) group {w}! {call} . ")
            }
            20 if !env.outcomes.is_empty() => {
                let w = self.rng.pick(&env.outcomes).clone();
                let r = self.fresh("r");
                if self.rng.chance(2, 3) {
                    format!("wait {w}({r}) . outo⟨{r}⟩ . ")
                } else {
                    let p = self.proc(env.clone(), caps.clone(), depth - 1).1;
                    let q = self.proc(env, caps, depth - 1).1;
                    return format!("wait {w}({r}) . if ord::eq({r}, std::done) then {p} else {q}");
                }
            }
            _ => format!("spawn {} . ", self.member(&env, &mut caps)),
        };
        format!("{action}{}", self.proc(env, caps, depth - 1).1)
    }

    /// A new channel of integers used through its ends, and sometimes also by its one name,
    /// which holds both.
    fn end_channel(&mut self, env: &mut Env) -> String {
        let e = self.fresh("e");
        let capacity = 1 + self.rng.below(3);
        env.sends.push(format!("{e}⁺"));
        env.recvs.push(format!("{e}⁻"));
        if self.rng.chance(1, 6) {
            env.chans.push(e.clone());
        }
        format!("(ν{e}:int, {capacity}) ")
    }
}

/// A closed, well-typed program with tasks, channels, futures, moved capabilities, queries
/// of all forms, failing tasks and environment input. `size` bounds the number of actions
/// of the initial process.
pub fn concurrent_program(rng: &mut Rng, size: usize) -> String {
    let mut generator = Gen { rng, fresh: 0, budget: size, notation: false, v013: false, extra: Vec::new() };
    let main = generator.proc(Env::default(), Vec::new(), 12).1;
    format!("{PRELUDE}\nmain = {main}\n")
}

/// A program of [`concurrent_program`]'s kind that also uses what specification v0.13 adds:
/// channels through their ends, which close and are abandoned as the ends go, `on`, ends and
/// promises in messages, and groups, nested ones and failing ones among them.
pub fn concurrent_v013(rng: &mut Rng, size: usize) -> String {
    let mut generator = Gen { rng, fresh: 0, budget: size, notation: false, v013: true, extra: Vec::new() };
    let main = generator.proc(Env::default(), Vec::new(), 12).1;
    format!("{PRELUDE}\n{V013_PRELUDE}\nmain = {main}\n")
}

/// A program of [`concurrent_program`]'s kind written twice: with the notation of the
/// concrete syntax (expressions, comparisons, conditions of several atoms, lists,
/// patterns and clause sets), and in the language of the specification, spelled out by
/// the generator itself. The two must have the same behaviour; the second does not go
/// through the front end's elaboration at all.
pub struct Twin {
    pub notation: String,
    pub core: String,
}

pub fn concurrent_twin(rng: &mut Rng, size: usize) -> Twin {
    let mut generator = Gen { rng, fresh: 0, budget: size, notation: true, v013: false, extra: Vec::new() };
    let (notation, core) = generator.proc(Env::default(), Vec::new(), 12);
    let extra = generator.extra.join("\n");
    Twin {
        notation: format!("{PRELUDE}\n{NOTATION_PRELUDE}\nmain = {notation}\n"),
        core: format!("{PRELUDE}\n{CORE_PRELUDE}\n{extra}\nmain = {core}\n"),
    }
}

// ---------------------------------------------------------------------------------------
// The GPU-eligible fragment: random tables, random function-free clauses, random queries

const NODES: [&str; 4] = ["n0", "n1", "n2", "n3"];

/// A query of a generated eligible program.
#[derive(Clone, Debug)]
pub struct BulkQuery {
    /// The template, e.g. `x`, `n1` or `mk(y, x)`.
    pub template: String,
    /// The call, e.g. `d0(x, n2)`.
    pub call: String,
    /// Whether the template is a constructed term of type `pr` (otherwise it has type `n`).
    pub constructed: bool,
}

/// A generated program of the GPU-eligible fragment, without its initial process.
#[derive(Clone, Debug)]
pub struct Eligible {
    /// Data types, environment channels, tables and derived predicates.
    pub decls: String,
    /// The derived (non-table) predicates.
    pub derived: Vec<String>,
    /// Every predicate with its arity, tables first.
    pub preds: Vec<(String, usize)>,
    pub queries: Vec<BulkQuery>,
}

impl Eligible {
    /// The declarations with an initial process that issues one query with the given
    /// operator (`all`, `tabled all` or `@gpu all`) and reports the collected set.
    pub fn program(&self, q: &BulkQuery, op: &str) -> String {
        let (set_ty, channel) = if q.constructed { ("set(pr)", "rp") } else { ("set(n)", "rn") };
        format!(
            "{}\nmain = (∃x:n) (∃y:n) (∃z:n) (∃s:{set_ty}) (s = {op}({} : {})) . {channel}⟨s⟩ . 0\n",
            self.decls, q.template, q.call
        )
    }

    /// The declarations with an initial process that asks for the first answer of a query:
    /// `once` reports the template of the answer (or fails), `if` reports it or, with no
    /// answer, a constant.
    pub fn program_first(&self, q: &BulkQuery, op: &str) -> String {
        let (channel, otherwise) = if q.constructed { ("op", "mk(n0, n0)") } else { ("on", "n0") };
        let body = match op {
            "once" => format!("once {} . {channel}⟨{}⟩ . 0", q.call, q.template),
            "if" => {
                format!("if {} then {channel}⟨{}⟩ . 0 else {channel}⟨{otherwise}⟩ . 0", q.call, q.template)
            }
            _ => panic!("not an operator for the first answer: {op}"),
        };
        format!("{}\nmain = (∃x:n) (∃y:n) (∃z:n) {body}\n", self.decls)
    }

    /// Two queries in one task, the second into the destination the first has bound: an
    /// already-bound destination that matches or does not match (§5.1, items 5 and 6).
    pub fn program_with_bound_destination(
        &self,
        first: &BulkQuery,
        second: &BulkQuery,
        op: &str,
    ) -> Option<String> {
        if first.constructed != second.constructed {
            return None;
        }
        let (set_ty, channel) = if first.constructed { ("set(pr)", "rp") } else { ("set(n)", "rn") };
        Some(format!(
            "{}\nmain = (∃x:n) (∃y:n) (∃z:n) (∃s:{set_ty}) (s = {op}({} : {})) . (s = {op}({} : {})) . {channel}⟨s⟩ . 0\n",
            self.decls, first.template, first.call, second.template, second.call
        ))
    }
}

fn rows(rng: &mut Rng, arity: usize) -> String {
    let count = rng.below(7);
    let rows: Vec<String> = (0..count)
        .map(|_| {
            let cells: Vec<&str> = (0..arity).map(|_| *rng.pick(&NODES)).collect();
            format!("({})", cells.join(","))
        })
        .collect();
    if rows.is_empty() { String::new() } else { format!(" rows {}", rows.join(", ")) }
}

/// One function-free clause of an all-output predicate. Every head variable and every
/// local variable is grounded by a call or by an equation with a constant, which is what
/// the mode discipline of §2.4 requires; a test reads only what is ground before it.
///
/// With `lower` not empty (specification v0.12), a step may also be a negated call, or
/// with `aggregates` an aggregate, whose atom calls one of `lower`: the tables and the
/// derived predicates of lower strata, so that the program stays stratified (§1.6). Only a
/// predicate outside recursion may aggregate, since an aggregate creates a value (§3.6).
/// Without `lower` the clause is drawn exactly as before v0.12, so a seed gives the same
/// program as it always did.
fn clause(
    rng: &mut Rng,
    head: &str,
    arity: usize,
    callable: &[(String, usize)],
    lower: &[(String, usize)],
    aggregates: bool,
) -> String {
    let head_vars: Vec<String> = (0..arity).map(|i| format!("h{i}")).collect();
    let locals: Vec<String> = (0..rng.below(3)).map(|i| format!("l{i}")).collect();
    let all: Vec<String> = head_vars.iter().chain(&locals).cloned().collect();
    let mut grounded: Vec<String> = Vec::new();
    let mut body = String::new();
    // The integer locals that `count` binds, and the tuple variables named so far.
    let (mut counts, mut tuple_vars) = (Vec::new(), 0);
    for _ in 0..1 + rng.below(3) {
        if !lower.is_empty() && rng.chance(1, 3) {
            let mut written =
                Written { grounded: &mut grounded, counts: &mut counts, tuple_vars: &mut tuple_vars };
            body.push_str(&negation_or_aggregate(rng, lower, aggregates, &all, &mut written));
        } else if !grounded.is_empty() && rng.chance(1, 5) {
            // A test on what is ground so far, or on a constant (§3.6): it selects by the
            // canonical order and binds nothing.
            let mut operand =
                || if rng.chance(1, 4) { rng.pick(&NODES).to_string() } else { rng.pick(&grounded).clone() };
            let (a, b) = (operand(), operand());
            body.push_str(&format!("ord::{}({a}, {b}) . ", rng.pick(&["lt", "le", "eq", "ne"])));
        } else if rng.chance(1, 6) {
            // An equation between a variable and a constant.
            let v = rng.pick(&all).clone();
            body.push_str(&format!("({v} = {}) . ", rng.pick(&NODES)));
            grounded.push(v);
        } else {
            let (p, n) = rng.pick(callable).clone();
            let args: Vec<String> = (0..n)
                .map(|_| if rng.chance(1, 5) { rng.pick(&NODES).to_string() } else { rng.pick(&all).clone() })
                .collect();
            body.push_str(&format!("{p}({}) . ", args.join(", ")));
            grounded.extend(args.into_iter().filter(|a| all.contains(a)));
        }
    }
    for v in &all {
        if !grounded.contains(v) {
            body.push_str(&format!("({v} = {}) . ", rng.pick(&NODES)));
        }
    }
    let binders: String = locals
        .iter()
        .map(|l| format!("(∃{l}:n) "))
        .chain(counts.iter().map(|c| format!("(∃{c}:int) ")))
        .collect();
    format!("{head}({}) :- {binders}{body}0\n", head_vars.join(", "))
}

/// A variable ground so far or, sometimes and always when there is none, a constant.
fn operand(rng: &mut Rng, grounded: &[String]) -> String {
    if grounded.is_empty() || rng.chance(1, 3) {
        rng.pick(&NODES).to_string()
    } else {
        rng.pick(grounded).clone()
    }
}

/// What a clause has written so far: the variables ground, the integer locals that
/// `count` binds, and how many tuple variables were named.
struct Written<'a> {
    grounded: &'a mut Vec<String>,
    counts: &'a mut Vec<String>,
    tuple_vars: &'a mut usize,
}

/// A negated call or, if `aggregates`, sometimes an aggregate (specification v0.12, §1.4)
/// over one of `lower`. The arguments of a negated call, and those of an aggregate's atom
/// that are not its tuple variables (its group), are constants and variables ground before
/// it. Each tuple variable stands at an output position of the atom at least once, so every
/// answer gives it a value. `count` binds a new integer local, which a comparison may then
/// test; `min` and `max` bind or test a variable of the clause.
fn negation_or_aggregate(
    rng: &mut Rng,
    lower: &[(String, usize)],
    aggregates: bool,
    all: &[String],
    written: &mut Written<'_>,
) -> String {
    let (grounded, counts, tuple_vars) =
        (&mut *written.grounded, &mut *written.counts, &mut *written.tuple_vars);
    let (p, arity) = rng.pick(lower).clone();
    if !aggregates || rng.chance(1, 3) {
        let args: Vec<String> = (0..arity).map(|_| operand(rng, grounded)).collect();
        return format!("¬{p}({}) . ", args.join(", "));
    }
    let kind = *rng.pick(&["count", "count", "min", "max", "sum"]);
    if kind == "sum" {
        // `sum` adds the first tuple variable's values, the weights of the table `w`: for one
        // node, or over all rows, where the node in the tuple keeps equal weights apart.
        let c = format!("c{}", counts.len());
        counts.push(c.clone());
        let (v, y) = (format!("a{}", *tuple_vars), format!("a{}", *tuple_vars + 1));
        *tuple_vars += 2;
        let aggregate = if rng.chance(1, 2) {
            format!("sum{{{v}:int, {y}:n | w({y}, {v})}}")
        } else {
            format!("sum{{{v}:int | w({}, {v})}}", operand(rng, grounded))
        };
        let test = if rng.chance(1, 2) {
            format!("ord::{}({c}, {}) . ", rng.pick(&["lt", "le", "eq", "ne"]), rng.below(8))
        } else {
            String::new()
        };
        return format!("({c} = {aggregate}) . {test}");
    }
    // `count` may have no tuple variable (it then gives 1 or 0); `min` and `max` take the
    // values of the first.
    let least = usize::from(kind != "count");
    let k = least + rng.below(arity.min(2) + 1 - least);
    let tuple: Vec<String> = (0..k).map(|i| format!("a{}", *tuple_vars + i)).collect();
    *tuple_vars += k;
    let mut positions: Vec<usize> = (0..arity).collect();
    for i in 0..k {
        let j = i + rng.below(arity - i);
        positions.swap(i, j);
    }
    let mut args = vec![String::new(); arity];
    for (i, &position) in positions.iter().enumerate() {
        args[position] = if i < k {
            tuple[i].clone()
        } else if k > 0 && rng.chance(1, 4) {
            rng.pick(&tuple).clone()
        } else {
            operand(rng, grounded)
        };
    }
    let vars: String = tuple.iter().map(|a| format!("{a}:n, ")).collect();
    let vars = vars.strip_suffix(", ").map(|v| format!("{v} ")).unwrap_or_default();
    let aggregate = format!("{kind}{{{vars}| {p}({})}}", args.join(", "));
    if kind == "count" {
        let c = format!("c{}", counts.len());
        counts.push(c.clone());
        let test = if rng.chance(1, 2) {
            format!("ord::{}({c}, {}) . ", rng.pick(&["lt", "le", "eq", "ne"]), rng.below(4))
        } else {
            String::new()
        };
        format!("({c} = {aggregate}) . {test}")
    } else {
        let dest = rng.pick(all).clone();
        if !grounded.contains(&dest) {
            grounded.push(dest.clone());
        }
        format!("({dest} = {aggregate}) . ")
    }
}

/// A random program of the GPU-eligible fragment: tables over a four-element data type,
/// derived all-output predicates with function-free clauses (recursion included), and
/// queries whose arguments mix constants, distinct variables and repeated variables, with
/// variable, constant and constructed templates.
pub fn eligible(rng: &mut Rng) -> Eligible {
    fragment(rng, false)
}

/// A random program of the fragment that specification v0.12 makes GPU-eligible beyond
/// that of `eligible`: its clauses also hold negated calls and aggregates (`count`, `min`,
/// `max`), stratified. The derived predicates `d0`, `d1`, … form the strata in this order:
/// a clause of `dᵢ` negates or aggregates over the tables and `d0` … `dᵢ₋₁` only. About
/// half of them may call themselves and then do not aggregate (only a predicate outside
/// recursion creates values, §3.6); the others call the tables and lower strata only.
pub fn eligible_v012(rng: &mut Rng) -> Eligible {
    fragment(rng, true)
}

fn fragment(rng: &mut Rng, v012: bool) -> Eligible {
    let mut decls = String::from(
        "data n = n0 | n1 | n2 | n3\ndata pr = mk(n, n)\nExt: rn : ch(set(n)), rp : ch(set(pr)), on : ch(n), op : ch(pr)\n\n",
    );
    let mut preds: Vec<(String, usize)> = Vec::new();
    for i in 0..2 + rng.below(2) {
        let arity = 1 + rng.below(2);
        let signature = vec!["−n"; arity].join(" × ");
        decls.push_str(&format!("table t{i} : {signature}{}\n", rows(rng, arity)));
        preds.push((format!("t{i}"), arity));
    }
    if v012 {
        // Weights for `sum`, read by aggregates only: its second column is an integer.
        let weights: Vec<String> =
            (0..rng.below(6)).map(|_| format!("({},{})", rng.pick(&NODES), rng.below(4))).collect();
        let rows = if weights.is_empty() { String::new() } else { format!(" rows {}", weights.join(", ")) };
        decls.push_str(&format!("table w : −n × −int{rows}\n"));
    }
    let mut derived = Vec::new();
    let count = 1 + rng.below(3);
    // Derived predicates may call one another and themselves: declare all, then define.
    let signatures: Vec<(String, usize)> = (0..count).map(|i| (format!("d{i}"), 1 + rng.below(2))).collect();
    let mut callable = preds.clone();
    callable.extend(signatures.iter().cloned());
    for (i, (name, arity)) in signatures.iter().enumerate() {
        let signature = vec!["−n"; *arity].join(" × ");
        decls.push_str(&format!("pred {name} : {signature}\n"));
        // Before v0.12 every predicate may call every other; with it, the strata.
        let (callable, lower, aggregates) = if v012 {
            let recursive = rng.chance(1, 2);
            let lower = &callable[..preds.len() + i];
            (if recursive { &callable[..preds.len() + i + 1] } else { lower }, lower, !recursive)
        } else {
            (&callable[..], &[][..], false)
        };
        for _ in 0..rng.below(4) {
            decls.push_str(&clause(rng, name, *arity, callable, lower, aggregates));
        }
        derived.push(name.clone());
    }
    preds.extend(signatures);

    let vars = ["x", "y", "z"];
    let mut queries = Vec::new();
    for _ in 0..6 {
        let (p, arity) = rng.pick(&preds).clone();
        let args: Vec<String> = (0..arity)
            .map(
                |_| if rng.chance(1, 3) { rng.pick(&NODES).to_string() } else { rng.pick(&vars).to_string() },
            )
            .collect();
        let used: Vec<String> = args.iter().filter(|a| vars.contains(&a.as_str())).cloned().collect();
        // The template must be ground after the query: its variables occur in the call.
        let (template, constructed) = if used.is_empty() || rng.chance(1, 5) {
            (rng.pick(&NODES).to_string(), false)
        } else if rng.chance(1, 3) {
            let a = rng.pick(&used).clone();
            let b = if rng.chance(1, 4) { rng.pick(&NODES).to_string() } else { rng.pick(&used).clone() };
            (format!("mk({a}, {b})"), true)
        } else {
            (rng.pick(&used).clone(), false)
        };
        queries.push(BulkQuery { template, call: format!("{p}({})", args.join(", ")), constructed });
    }
    if v012 {
        let tables: Vec<(String, usize)> =
            preds.iter().filter(|(p, _)| p.starts_with('t')).cloned().collect();
        relation_argument(rng, &tables, &mut decls, &mut queries);
    }
    Eligible { decls, derived, preds, queries }
}

/// A predicate with a relation position (specification v0.12), `r0 : +set(n) × −n`: its
/// clauses read the set with `member`, join it with a table, pass it on through recursion
/// and negate `member` of it (§5.1, item 16); and two queries of it at set values, the
/// empty set among them. It is not in `preds`: its extension depends on the set a query
/// passes, and no other predicate can call it (a relation argument is a relation
/// parameter of the calling clause).
fn relation_argument(
    rng: &mut Rng,
    tables: &[(String, usize)],
    decls: &mut String,
    queries: &mut Vec<BulkQuery>,
) {
    decls.push_str("pred r0 : +set(n) × −n\nr0(s, h) :- member(h, s) . 0\n");
    let unary: Vec<&String> = tables.iter().filter(|(_, a)| *a == 1).map(|(t, _)| t).collect();
    let binary: Vec<&String> = tables.iter().filter(|(_, a)| *a == 2).map(|(t, _)| t).collect();
    if !binary.is_empty() && rng.chance(1, 2) {
        let t = rng.pick(&binary);
        decls.push_str(&format!("r0(s, h) :- (∃l:n) member(l, s) . {t}(l, h) . 0\n"));
    }
    if !binary.is_empty() && rng.chance(1, 2) {
        let t = rng.pick(&binary);
        decls.push_str(&format!("r0(s, h) :- (∃l:n) r0(s, l) . {t}(l, h) . 0\n"));
    }
    if rng.chance(1, 2) {
        if !unary.is_empty() && (binary.is_empty() || rng.chance(1, 2)) {
            let u = rng.pick(&unary);
            decls.push_str(&format!("r0(s, h) :- {u}(h) . ¬member(h, s) . 0\n"));
        } else if !binary.is_empty() {
            let b = rng.pick(&binary);
            decls.push_str(&format!("r0(s, h) :- (∃l:n) {b}(h, l) . ¬member(h, s) . 0\n"));
        }
    }
    for _ in 0..2 {
        let members: Vec<&str> = NODES.iter().copied().filter(|_| rng.chance(1, 2)).collect();
        let set = format!("{{{}}}", members.join(", "));
        let (template, call) = if rng.chance(1, 4) {
            let c = rng.pick(&NODES);
            ("n0".to_string(), format!("r0({set}, {c})"))
        } else {
            ("x".to_string(), format!("r0({set}, x)"))
        };
        queries.push(BulkQuery { template, call, constructed: false });
    }
}
