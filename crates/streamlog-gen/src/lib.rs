//! Generators of well-typed StreamLog programs, for testing the theorems of specification
//! §4 on an executable model (§6, item 8) and for the randomized backend tests of §5.1.
//!
//! Programs are generated as source text in the formal syntax. The generators keep track
//! of types, groundness and write capabilities as they go, so that every program they
//! produce is well-typed by construction; a test that loads one and finds it rejected has
//! found a fault in the generator or in the checker.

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
}

struct Gen<'r> {
    rng: &'r mut Rng,
    fresh: usize,
    /// Actions still to be generated in the whole program.
    budget: usize,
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

    /// Ends a process: every capability it still owns is bound, then `0`.
    fn finish(&mut self, env: &Env, caps: &[String]) -> String {
        let mut out = String::new();
        for f in caps {
            out.push_str(&format!("({f}! := {}) . ", self.int(env)));
        }
        out.push('0');
        out
    }

    /// A sequential-or-parallel process that uses each capability in `caps` exactly once
    /// on every path.
    fn proc(&mut self, mut env: Env, mut caps: Vec<String>, depth: usize) -> String {
        if self.budget == 0 || depth == 0 {
            return self.finish(&env, &caps);
        }
        self.budget -= 1;
        let rest = |g: &mut Self, env: Env, caps: Vec<String>| g.proc(env, caps, depth - 1);
        match self.rng.below(32) {
            0 | 1 => {
                let f = self.fresh("f");
                env.futs.push(f.clone());
                caps.push(f.clone());
                format!("(ν{f}:int) {}", rest(self, env, caps))
            }
            2 => {
                let c = self.fresh("c");
                let capacity = 1 + self.rng.below(3);
                env.chans.push(c.clone());
                format!("(ν{c}:int, {capacity}) {}", rest(self, env, caps))
            }
            3 => {
                let x = self.fresh("x");
                let value = self.int(&env);
                env.ints.push(x.clone());
                format!("(∃{x}:int) ({x} = {value}) . {}", rest(self, env, caps))
            }
            4 => format!("out⟨{}⟩ . {}", self.int(&env), rest(self, env, caps)),
            5 => {
                // An input from the environment.
                let x = self.fresh("x");
                env.ints.push(x.clone());
                format!("inp({x}) . {}", rest(self, env, caps))
            }
            6 if !env.chans.is_empty() => {
                let c = self.rng.pick(&env.chans).clone();
                format!("{c}⟨{}⟩ . {}", self.int(&env), rest(self, env, caps))
            }
            7 if !env.chans.is_empty() => {
                let c = self.rng.pick(&env.chans).clone();
                let x = self.fresh("x");
                env.ints.push(x.clone());
                format!("{c}({x}) . {}", rest(self, env, caps))
            }
            8 | 9 if !env.futs.is_empty() => {
                let f = self.rng.pick(&env.futs).clone();
                let x = self.fresh("x");
                env.ints.push(x.clone());
                format!("wait {f}({x}) . {}", rest(self, env, caps))
            }
            10 if !caps.is_empty() => {
                let f = caps.remove(self.rng.below(caps.len()));
                format!("({f}! := {}) . {}", self.int(&env), rest(self, env, caps))
            }
            11 | 12 if !caps.is_empty() => {
                let f = caps.remove(self.rng.below(caps.len()));
                let n = self.int(&env);
                let how = if self.rng.chance(2, 3) { "spawn " } else { "" };
                format!("{how}fill({f}!, {n}) . {}", rest(self, env, caps))
            }
            13 if !caps.is_empty() && env.futs.len() >= 2 => {
                let f = caps.remove(self.rng.below(caps.len()));
                let others: Vec<String> = env.futs.iter().filter(|g| **g != f).cloned().collect();
                let g = self.rng.pick(&others).clone();
                format!("spawn relay({g}, {f}!) . {}", rest(self, env, caps))
            }
            14 if caps.len() >= 2 => {
                let f = caps.remove(self.rng.below(caps.len()));
                let g = caps.remove(self.rng.below(caps.len()));
                let n = self.int(&env);
                let how = if self.rng.chance(1, 2) { "spawn " } else { "" };
                format!("{how}pass({f}!, {g}!, {n}) . {}", rest(self, env, caps))
            }
            15 if !caps.is_empty() => {
                let f = caps.remove(self.rng.below(caps.len()));
                format!("spawn failing({f}!) . {}", rest(self, env, caps))
            }
            16 => format!("spawn emit({}) . {}", self.int(&env), rest(self, env, caps)),
            17 if !env.chans.is_empty() => {
                let c = self.rng.pick(&env.chans).clone();
                if self.rng.chance(1, 2) {
                    format!("spawn produce({c}, {}) . {}", self.int(&env), rest(self, env, caps))
                } else {
                    format!("spawn consume({c}) . {}", rest(self, env, caps))
                }
            }
            18 => {
                let x = self.fresh("x");
                env.ints.push(x.clone());
                format!("(∃{x}:int) make({x}) . {}", rest(self, env, caps))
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
                format!("( {p} | {q} )")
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
                format!("(∃{x}:color) if {query} then {p} else {q}")
            }
            22 => {
                let x = self.fresh("x");
                let query = match self.rng.below(3) {
                    0 => format!("hue({x})"),
                    1 => format!("walk({}, {x})", self.color(&env)),
                    _ => format!("link({x}, {})", self.color(&env)),
                };
                env.colors.push(x.clone());
                format!("(∃{x}:color) once {query} . outc⟨{x}⟩ . {}", rest(self, env, caps))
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
                format!(
                    "(∃{s}:set(color)) (∃{y}:color) ({s} = {op}({y} : {pred}({from}, {y}))) . outs⟨{s}⟩ . {}",
                    rest(self, env, caps)
                )
            }
            24 if !env.sets.is_empty() => {
                let s = self.rng.pick(&env.sets).clone();
                let x = self.fresh("x");
                env.colors.push(x.clone());
                format!("(∃{x}:color) once pick({s}, {x}) . outc⟨{x}⟩ . {}", rest(self, env, caps))
            }
            25 => match self.rng.below(3) {
                // A failing equation: the task fails and poisons what it owns.
                0 => format!("(1 = 2) . {}", rest(self, env, caps)),
                _ => format!("outc⟨{}⟩ . {}", self.color(&env), rest(self, env, caps)),
            },
            26 => {
                // Arithmetic (§1.8). A division by zero has no completion: the query
                // fails, and with it the task.
                let y = self.fresh("y");
                let (a, b) = (self.int(&env), self.int(&env));
                let f = *self.rng.pick(&["add", "sub", "mul", "div", "mod"]);
                env.ints.push(y.clone());
                format!("(∃{y}:int) once int::{f}({a}, {b}, {y}) . out⟨{y}⟩ . {}", rest(self, env, caps))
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
                format!("if ord::{t}({a}, {b}) then {p} else {q}")
            }
            28 if !env.sets.is_empty() => {
                // The set built-ins on a set the program computed: min and max fail on the
                // empty set.
                let s = self.rng.pick(&env.sets).clone();
                match self.rng.below(3) {
                    0 => {
                        let n = self.fresh("n");
                        env.ints.push(n.clone());
                        format!("(∃{n}:int) once set::card({s}, {n}) . out⟨{n}⟩ . {}", rest(self, env, caps))
                    }
                    1 => {
                        let x = self.fresh("x");
                        let f = *self.rng.pick(&["min", "max"]);
                        env.colors.push(x.clone());
                        format!(
                            "(∃{x}:color) once set::{f}({s}, {x}) . outc⟨{x}⟩ . {}",
                            rest(self, env, caps)
                        )
                    }
                    _ => {
                        let t = self.fresh("s");
                        let c = self.color(&env);
                        let f = *self.rng.pick(&["insert", "union", "inter", "diff"]);
                        let other = if f == "insert" { c } else { self.rng.pick(&env.sets).clone() };
                        env.sets.push(t.clone());
                        format!(
                            "(∃{t}:set(color)) once set::{f}({other}, {s}, {t}) . outs⟨{t}⟩ . {}",
                            rest(self, env, caps)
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
                format!(
                    "(∃{l}:list(color)) once set::to_list({s}, {l}) . outl⟨{l}⟩ . (∃{n}:int) once len({l}, {n}) . out⟨{n}⟩ . {}",
                    rest(self, env, caps)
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
                format!("(∃{n}:int) once len({list}, {n}) . out⟨{n}⟩ . {}", rest(self, env, caps))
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
                format!("(∃{q}:rat) once {call} . outq⟨{q}⟩ . {}", rest(self, env, caps))
            }
            // The production drawn does not apply here: fall back to an output.
            _ => format!("out⟨{}⟩ . {}", self.int(&env), rest(self, env, caps)),
        }
    }
}

/// A closed, well-typed program with tasks, channels, futures, moved capabilities, queries
/// of all forms, failing tasks and environment input. `size` bounds the number of actions
/// of the initial process.
pub fn concurrent_program(rng: &mut Rng, size: usize) -> String {
    let mut generator = Gen { rng, fresh: 0, budget: size };
    let main = generator.proc(Env::default(), Vec::new(), 12);
    format!("{PRELUDE}\nmain = {main}\n")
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
fn clause(rng: &mut Rng, head: &str, arity: usize, callable: &[(String, usize)]) -> String {
    let head_vars: Vec<String> = (0..arity).map(|i| format!("h{i}")).collect();
    let locals: Vec<String> = (0..rng.below(3)).map(|i| format!("l{i}")).collect();
    let all: Vec<String> = head_vars.iter().chain(&locals).cloned().collect();
    let mut grounded: Vec<String> = Vec::new();
    let mut body = String::new();
    for _ in 0..1 + rng.below(3) {
        if !grounded.is_empty() && rng.chance(1, 5) {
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
    let binders: String = locals.iter().map(|l| format!("(∃{l}:n) ")).collect();
    format!("{head}({}) :- {binders}{body}0\n", head_vars.join(", "))
}

/// A random program of the GPU-eligible fragment: tables over a four-element data type,
/// derived all-output predicates with function-free clauses (recursion included), and
/// queries whose arguments mix constants, distinct variables and repeated variables, with
/// variable, constant and constructed templates.
pub fn eligible(rng: &mut Rng) -> Eligible {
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
    let mut derived = Vec::new();
    let count = 1 + rng.below(3);
    // Derived predicates may call one another and themselves: declare all, then define.
    let signatures: Vec<(String, usize)> = (0..count).map(|i| (format!("d{i}"), 1 + rng.below(2))).collect();
    let mut callable = preds.clone();
    callable.extend(signatures.iter().cloned());
    for (name, arity) in &signatures {
        let signature = vec!["−n"; *arity].join(" × ");
        decls.push_str(&format!("pred {name} : {signature}\n"));
        for _ in 0..rng.below(4) {
            decls.push_str(&clause(rng, name, *arity, &callable));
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
    Eligible { decls, derived, preds, queries }
}
