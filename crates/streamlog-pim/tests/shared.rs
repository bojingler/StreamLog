//! Terms that hold one part many times: small in memory, and as trees larger than anyone can
//! visit (`streamlog_core`'s `Parts` and `Pairs`, `streamlog_pim`'s store).
//!
//! `node(t, t)` made two hundred times over has two hundred nodes and more leaves than there are
//! atoms. Everything that looks at all of a term must go into a part that occurs again once, or
//! it never ends. And going into it once must not change an answer, which the random terms below
//! compare with the same terms written out, and random equations with an oracle of their own.

use std::collections::HashMap;
use std::hash::{BuildHasher, BuildHasherDefault, DefaultHasher};
use std::sync::Arc;
use std::time::{Duration, Instant};
use streamlog_check::elaborate;
use streamlog_core::{Ctor, Label, Outcome, Program, Symbol, Term, Var, canon_cmp, mgu};
use streamlog_gen::Rng;
use streamlog_pim::{Config, Event, Machine};
use streamlog_psi::{End, Fired, Machine as Psi, Schedule, Silent, State, run, validate};
use streamlog_syntax::load_kl1;

/// How a term is made: the leaves `x₀ … x₃` and, from there on, nodes of two earlier parts.
#[derive(Clone, Debug)]
struct Recipe(Vec<(usize, usize)>);

const LEAVES: usize = 4;

impl Recipe {
    /// A recipe whose term has at most `limit` leaves, and as a rule nearly so many.
    fn random(rng: &mut Rng, nodes: usize, limit: f64) -> Recipe {
        let mut size = vec![1.0; LEAVES];
        let mut made = Vec::new();
        while made.len() < nodes {
            let near = |rng: &mut Rng| size.len() - 1 - rng.below(size.len().min(3));
            let (a, b) = (near(rng), if rng.chance(1, 8) { rng.below(LEAVES) } else { near(rng) });
            if size[a] + size[b] > limit {
                break;
            }
            size.push(size[a] + size[b]);
            made.push((a, b));
        }
        Recipe(made)
    }

    /// The same with one part of one node replaced by another of the parts made before it.
    fn changed(&self, rng: &mut Rng) -> Recipe {
        let mut made = self.0.clone();
        let i = rng.below(made.len());
        let part = rng.below(LEAVES + i);
        if rng.chance(1, 2) {
            made[i].0 = part
        } else {
            made[i].1 = part
        }
        Recipe(made)
    }

    /// The term over these leaves, its parts shared.
    fn shared(&self, leaves: &[Term]) -> Term {
        let mut parts = leaves.to_vec();
        for (a, b) in &self.0 {
            parts.push(node(parts[*a].clone(), parts[*b].clone()));
        }
        parts.pop().expect("a part")
    }

    /// The same term written out: nothing in it is shared.
    fn written_out(&self, leaves: &[Term]) -> Term {
        fn part(recipe: &Recipe, leaves: &[Term], i: usize) -> Term {
            match i.checked_sub(LEAVES) {
                None => leaves[i].clone(),
                Some(k) => {
                    let (a, b) = recipe.0[k];
                    node(part(recipe, leaves, a), part(recipe, leaves, b))
                }
            }
        }
        part(self, leaves, LEAVES + self.0.len() - 1)
    }

    /// A number for the term over these leaves: equal terms, and only they, have the same.
    fn number(&self, leaves: &[usize], known: &mut HashMap<(usize, usize), usize>) -> usize {
        let mut parts = leaves.to_vec();
        for (a, b) in &self.0 {
            let next = 100 + known.len();
            parts.push(*known.entry((parts[*a], parts[*b])).or_insert(next));
        }
        parts.pop().expect("a part")
    }
}

fn node(a: Term, b: Term) -> Term {
    Term::Ctor(Ctor { name: Symbol::new("node"), idx: 1 }, vec![a, b].into())
}

fn hash(t: &Term) -> u64 {
    BuildHasherDefault::<DefaultHasher>::default().hash_one(t)
}

/// Comparing, ordering, hashing, looking for variables, replacing them and unifying give for a
/// term with shared parts what they give for the term written out.
#[test]
fn shared_parts_change_no_answer() {
    let mut rng = Rng::new(1);
    let vars: Vec<Term> = ["x", "y", "z"].iter().map(|x| Term::Var(Var::new(x, 0))).collect();
    let (mut equal, mut unified) = (0, 0);
    for _ in 0..150 {
        let one = Recipe::random(&mut rng, 40, 20_000.0);
        let two = if rng.chance(1, 3) { one.clone() } else { one.changed(&mut rng) };
        let ground = |rng: &mut Rng| Term::int(rng.below(2) as i64);
        let leaves: Vec<Term> = (0..LEAVES).map(|_| ground(&mut rng)).collect();
        let (t, u) = (one.shared(&leaves), two.shared(&leaves));
        let (long_t, long_u) = (one.written_out(&leaves), two.written_out(&leaves));
        assert!(t == long_t && long_u == u);
        assert_eq!(hash(&t), hash(&long_t));
        assert_eq!(t == u, long_t == long_u);
        assert_eq!(canon_cmp(&t, &u), canon_cmp(&long_t, &long_u));
        assert_eq!(t.cmp(&u), long_t.cmp(&long_u));
        equal += usize::from(t == u);

        let open = |rng: &mut Rng| -> Vec<Term> {
            (0..LEAVES)
                .map(|_| if rng.chance(2, 3) { rng.pick(&vars).clone() } else { ground(rng) })
                .collect()
        };
        let (left, right) = (open(&mut rng), open(&mut rng));
        let (t, u) = (one.shared(&left), two.shared(&right));
        let (long_t, long_u) = (one.written_out(&left), two.written_out(&right));
        assert_eq!(t.vars(), long_t.vars());
        assert_eq!(t.is_name_free_value(), long_t.is_name_free_value());
        let (eta, long_eta) = (mgu(&t, &u), mgu(&long_t, &long_u));
        assert_eq!(eta, long_eta);
        if let Some(eta) = eta {
            assert!(eta.apply(&t) == eta.apply(&u) && eta.apply(&t) == eta.apply(&long_t));
            unified += 1;
        }
    }
    assert!((20..=140).contains(&equal) && unified >= 20, "{equal} equal, {unified} unified");
}

fn load(src: &str) -> Program {
    let mut prog = load_kl1(src).unwrap_or_else(|ds| panic!("{ds:?}\n{src}"));
    elaborate(&mut prog).unwrap_or_else(|es| panic!("{es:?}\n{src}"));
    prog
}

/// What the program sends, on the parallel runtime.
fn on_pim(prog: &Program) -> Vec<Term> {
    let code = streamlog_pim::load(prog).unwrap_or_else(|e| panic!("{e}"));
    let machine = Machine::start(Arc::clone(&code), Config { workers: 2, ..Config::default() });
    let mut sent = Vec::new();
    loop {
        match machine.next_event(Duration::from_secs(60)) {
            Some(Event::Label(Label::Out(_, v))) => sent.push(v),
            Some(Event::Halt(Outcome::Completed)) => return sent,
            other => panic!("{other:?}"),
        }
    }
}

/// What it sends on the reference machine, with every state validated or none.
fn on_psi(prog: &Program, validated: bool) -> Vec<Term> {
    let machine = Psi::new(prog).unwrap_or_else(|e| panic!("{e}"));
    let mut state = machine.initial();
    let mut check = |s: &State, _: &Fired| if validated { validate(&machine, s) } else { Ok(()) };
    let (labels, end) = run(&machine, &mut state, &Schedule::RoundRobin, &mut Silent, 1_000_000, &mut check)
        .unwrap_or_else(|e| panic!("{e}"));
    assert_eq!(end, End::Halted(Outcome::Completed));
    labels.into_iter().filter_map(|l| if let Label::Out(_, v) = l { Some(v) } else { None }).collect()
}

/// Two random terms over the variables `A`, `B`, `C` and `D` are made in the store and unified
/// there, and the assignments of the variables that this allows are collected: those under which
/// the terms are equal by the oracle.
#[test]
fn equations_between_shared_terms_have_the_solutions_of_the_written_out() {
    let mut rng = Rng::new(2);
    let (mut some, mut none) = (0, 0);
    for round in 0..60 {
        // The reference machine substitutes into the whole goal at every step: smaller terms.
        let on_both = round % 4 == 0;
        let one = Recipe::random(&mut rng, if on_both { 14 } else { 60 }, 1e15);
        let two = if rng.chance(1, 2) { one.clone() } else { one.changed(&mut rng) };
        let order: Vec<usize> =
            (0..LEAVES).map(|i| if rng.chance(1, 2) { i } else { rng.below(LEAVES) }).collect();
        let names = ["A", "B", "C", "D"];
        let mut goals = Vec::new();
        for (recipe, side, leaf) in [(&one, "T", [0, 1, 2, 3].to_vec()), (&two, "U", order.clone())] {
            let mut parts: Vec<String> = leaf.iter().map(|i| format!("leaf({})", names[*i])).collect();
            for (k, (a, b)) in recipe.0.iter().enumerate() {
                goals.push(format!("{side}{k} = node({}, {})", parts[*a], parts[*b]));
                parts.push(format!("{side}{k}"));
            }
        }
        goals.push(format!("T{} = U{}", one.0.len() - 1, two.0.len() - 1));
        let made = goals.clone();
        // Now and then the terms are made after the equation, from the root down.
        if rng.chance(1, 3) {
            goals.reverse();
        }
        goals.extend(names.iter().map(|x| format!("bit({x})")));
        // Said again when the leaves are known, the equations show the checker that every local
        // is ground, as the equation that repeats an output pattern does.
        goals.extend(made);
        let prog = load(&format!(
            ":- data bit = a | b.
:- data tree = leaf(bit) | node(tree, tree).
:- data quad = quad(bit, bit, bit, bit).
:- ext out : ch(set(quad)).
:- pred bit(-bit).
bit(a).
bit(b).
:- pred both(-bit, -bit, -bit, -bit).
both(A, B, C, D) :- {}.
main :- S = all(quad(A, B, C, D) : both(A, B, C, D)), out ! S.
",
            goals.join(", ")
        ));
        let quad = Ctor { name: Symbol::new("quad"), idx: 0 };
        let mut solutions = Vec::new();
        for n in 0..16_usize {
            let bits: Vec<usize> = (0..LEAVES).map(|i| n >> i & 1).collect();
            let mut known = HashMap::new();
            let other: Vec<usize> = order.iter().map(|i| bits[*i]).collect();
            if one.number(&bits, &mut known) == two.number(&other, &mut known) {
                let args: Vec<Term> =
                    bits.iter().map(|b| Term::constant(["a", "b"][*b], *b as u32)).collect();
                solutions.push(Term::Ctor(quad.clone(), args.into()));
            }
        }
        if solutions.is_empty() {
            none += 1
        } else {
            some += 1
        }
        let expected = vec![Term::set(solutions)];
        assert_eq!(on_pim(&prog), expected, "round {round}, parallel runtime");
        // Unvalidated: the validator compares the whole stack of a search after every step.
        if on_both {
            assert_eq!(on_psi(&prog, false), expected, "round {round}, reference machine");
        }
    }
    assert!(some >= 10 && none >= 10, "{some} with solutions, {none} without");
}

/// The programs a value made of doubled parts may meet: made by a query, step by step by a
/// task, sent, awaited, compared with another, unified, collected, put in a set, taken apart,
/// and with the end of a channel in every leaf. Each is over at once. Until
/// 0.4.9 most ran out of memory from some twenty-four levels on, and the comparison of two
/// values never ended.
#[test]
fn values_of_doubled_parts_cost_what_they_weigh() {
    let trees = ":- data tree = leaf | node(tree, tree).
:- ext out : ch(int).
:- pred dag(+int, -tree).
dag(N, T) :- N < 1, T = leaf.
dag(N, T) :- 0 < N, dag(N - 1, S), T = node(S, S).
% One leaf differs from those of `dag`, the last of all.
:- pred other(+int, -tree).
other(N, T) :- N < 1, T = node(leaf, leaf).
other(N, T) :- 0 < N, dag(N - 1, S), other(N - 1, U), T = node(S, U).
:- pred same(+tree, +tree).
same(X, X).
:- pred depth(+tree, -int).
depth(leaf, N) :- N = 0.
depth(node(A, _), N) :- depth(A, M), N = M + 1.
:- pred two(+set(tree), +tree, +tree, -set(tree)).
two(E, T, U, S) :- set::insert(T, E, A), set::insert(U, A, S).
:- proc grow(+int, +tree, +tree).
grow(N, T, U) :-
    if N < 1 then if ord::eq(T, U) then out ! 1 else out ! 0
    else grow(N - 1, node(T, T), node(U, U)).
";
    let ends = ":- data tree = leaf(snd(int)) | node(tree, tree).
:- ext out : ch(int).
:- pred first(+tree, -snd(int)).
first(leaf(C), D) :- D = C.
first(node(A, _), D) :- first(A, D).
:- proc grow(+int, +tree).
grow(N, T) :-
    if N < 1 then new B : ch(tree, 1), B ! T, B ? U, once first(U, C), C ! 7
    else grow(N - 1, node(T, T)).
";
    // The body of `main` for `LEVELS` levels, and what it sends; `None` is the number of levels.
    let programs = [
        (trees, "once dag(LEVELS, T), once depth(T, N), out ! N", None),
        (trees, "new C : ch(tree, 1), once dag(LEVELS, T), C ! T, C ? U, once depth(U, N), out ! N", None),
        (
            trees,
            "new F : fut(tree), once dag(LEVELS, T), F! := T, wait(F, U), once depth(U, N), out ! N",
            None,
        ),
        (
            trees,
            "once dag(LEVELS, T), once dag(LEVELS, U), if ord::eq(T, U) then out ! 1 else out ! 0",
            Some(1),
        ),
        (
            trees,
            "once dag(LEVELS, T), once other(LEVELS, U), if ord::eq(T, U) then out ! 1 else out ! 0",
            Some(0),
        ),
        (
            trees,
            "once dag(LEVELS, T), once other(LEVELS, U), if ord::lt(T, U) then out ! 1 else out ! 0",
            Some(1),
        ),
        (trees, "if dag(LEVELS, T), dag(LEVELS, U), same(T, U) then out ! 1 else out ! 0", Some(1)),
        (trees, "if dag(LEVELS, T), other(LEVELS, U), same(T, U) then out ! 1 else out ! 0", Some(0)),
        (trees, "S = all(T : dag(LEVELS, T)), once set::card(S, N), out ! N", Some(1)),
        (
            trees,
            "once dag(LEVELS, T), once dag(LEVELS, U), once two({}, T, U, S), once set::card(S, N), out ! N",
            Some(1),
        ),
        (
            trees,
            "once dag(LEVELS, T), once other(LEVELS, U), once two({}, T, U, S), once set::card(S, N), out ! N",
            Some(2),
        ),
        (trees, "grow(LEVELS, leaf, leaf)", Some(1)),
        (ends, "new C : ch(int, 1), grow(LEVELS, leaf(C⁺)), on C⁻ ? M then out ! M else out ! 0", Some(7)),
    ];
    for (declarations, main, sent) in programs {
        let at = |levels: usize| {
            let main = main.replace("LEVELS", &levels.to_string());
            let sent = vec![Term::int(sent.unwrap_or(levels as i64))];
            (load(&format!("{declarations}main :- {main}.\n")), sent)
        };
        let began = Instant::now();
        let (prog, sent) = at(200);
        assert_eq!(on_pim(&prog), sent, "parallel runtime: {main}");
        // The reference machine writes every substitution into the whole state and types all of
        // it after every step, so a run of n steps takes the square and more. Written out, the
        // values here have a billion leaves; `other` makes a value of its own at every level.
        let (prog, sent) = at(if main.contains("other") { 12 } else { 30 });
        assert_eq!(on_psi(&prog, true), sent, "reference machine: {main}");
        assert!(began.elapsed() < Duration::from_secs(60), "{:?}: {main}", began.elapsed());
    }
}

/// A predicate that takes a set of lists or of trees is no relation over flat rows (§3.6): the
/// elements of such a set have constructors within constructors. It runs like any other
/// predicate, and only `@gpu all` and `tabled all` refuse it. Until 0.4.9 the question whether it
/// was one looked into the type of the elements for ever, and `run` overflowed the stack on every
/// program with such a predicate, used or not.
#[test]
fn a_set_of_a_recursive_type_is_no_relation() {
    let cases = [
        ("list(int)", "{[1], [1, 2]}", 2),
        ("tree", "{leaf, node(leaf, leaf), node(node(leaf, leaf), leaf)}", 3),
        ("even", "{zero, more(odd(zero))}", 2),
        ("box(list(string))", "{box([\"a\"])}", 1),
    ];
    for (element, set, size) in cases {
        let prog = load(&format!(
            ":- data tree = leaf | node(tree, tree).
:- data even = zero | more(odd).
:- data odd = odd(even).
:- data box(''a) = box(''a).
:- ext out : ch(int).
:- pred size(+set({element}), -int).
size(S, N) :- set::card(S, N).
:- pred pick(+set({element}), -{element}).
pick(S, X) :- member(X, S).
main :- once size({set}, N), out ! N, L = all(X : pick({set}, X)), once size(L, M), out ! M.
"
        ));
        let sent = vec![Term::int(size), Term::int(size)];
        assert_eq!(on_pim(&prog), sent, "parallel runtime: {element}");
        assert_eq!(on_psi(&prog, true), sent, "reference machine: {element}");
        let refused = streamlog_check::gpu_eligible(&prog, &Symbol::new("pick"));
        assert!(refused.is_err(), "{element}");
    }
    // Flat rows are relations as before: records of numbers, strings and enumerations.
    let prog = load(
        ":- data colour = red | green.
:- data entry = entry(int, colour, string) | gap.
:- ext out : ch(int).
:- pred pick(+set(entry), -int).
pick(S, N) :- member(entry(N, _, _), S).
main :- L = all(N : pick({entry(4, red, \"x\"), gap}, N)), once set::card(L, C), out ! C.
",
    );
    assert_eq!(streamlog_check::gpu_eligible(&prog, &Symbol::new("pick")), Ok(()));
    assert_eq!(on_pim(&prog), vec![Term::int(1)]);
}

/// The occurs check (§1.7) remembers of a part it meets again whether a variable was unbound in
/// it. Here `X` is in every part, and the check of `Y` meets the parts of `N` again below `M`. If
/// it took them for ground, `X = node(M…, leaf)` would make a term that holds itself, and `fill`
/// would walk down it for ever; the equation must fail.
#[test]
fn a_part_met_again_is_still_open() {
    let mut made = vec!["N1 = node(X, X)".to_string()];
    made.extend((2..=40).map(|i| format!("N{i} = node(N{0}, N{0})", i - 1)));
    made.extend(["M1 = node(N5, N5)", "M2 = node(M1, M1)", "Y = node(N40, M2)"].map(String::from));
    let made = made.join(", ");
    for (equation, sent) in [("X = node(M2, leaf)", 0), ("X = node(Z, leaf), fill(Z)", 1)] {
        let prog = load(&format!(
            ":- data tree = leaf | node(tree, tree).
:- ext out : ch(int).
:- pred fill(-tree).
fill(T) :- T = leaf.
fill(T) :- T = node(A, B), fill(A), fill(B), T = node(A, B).
:- pred made(-tree).
made(X) :- {made}, {equation}, fill(X), {made}.
main :- if made(_) then out ! 1 else out ! 0.
"
        ));
        assert_eq!(on_pim(&prog), vec![Term::int(sent)], "{equation}");
    }
}
