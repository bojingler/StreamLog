//! Concrete syntax of StreamLog. The specification defines abstract syntax only; this crate
//! defines how programs are written (docs/syntax.md) and lowers them to `streamlog-core`.
//!
//! Two front-ends share one surface tree and one lowering:
//! the *formal* syntax, which mirrors the specification's notation, and the *KL1-flavoured*
//! syntax, which is sugar over it.

mod ast;
mod kl1;
mod kl1_print;
mod lexer;
mod lower;
mod parser;

pub use ast::{SProgram, STerm};
pub use kl1::parse_kl1;
pub use kl1_print::{expansion_to_kl1, program_to_kl1};
pub use lexer::{Diag, Pos};
pub use lower::{lower, lower_value};
pub use parser::{MAX_NESTING, parse_formal, parse_term};

use streamlog_core::{Program, Term};

/// The two concrete syntaxes.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Syntax {
    /// The notation of the specification (`.sl`).
    Formal,
    /// The KL1-flavoured syntax (`.kl1`).
    Kl1,
}

impl Syntax {
    /// The syntax a file is written in, by its extension: `.kl1` is KL1-flavoured, and
    /// everything else is formal.
    pub fn of_path(path: &str) -> Syntax {
        if path.ends_with(".kl1") { Syntax::Kl1 } else { Syntax::Formal }
    }
}

/// Parses and lowers a program written in the formal syntax. Runs on a stack that holds
/// the deepest program the parser accepts ([`MAX_NESTING`], `streamlog_core::deep`), as do
/// [`load_kl1`] and [`parse_value`].
pub fn load_formal(src: &str) -> Result<Program, Vec<Diag>> {
    streamlog_core::deep(|| {
        let surface = parse_formal(src).map_err(|d| vec![d])?;
        lower(&surface)
    })
}

/// Parses and lowers a program written in the KL1-flavoured syntax.
pub fn load_kl1(src: &str) -> Result<Program, Vec<Diag>> {
    streamlog_core::deep(|| {
        let surface = parse_kl1(src).map_err(|d| vec![d])?;
        lower(&surface)
    })
}

/// Parses and lowers a program in the given syntax.
pub fn load(src: &str, syntax: Syntax) -> Result<Program, Vec<Diag>> {
    match syntax {
        Syntax::Formal => load_formal(src),
        Syntax::Kl1 => load_kl1(src),
    }
}

/// Parses a name-free value of `prog`, such as `{b,c,d}`, `pair(42,done)` or `-1/2`.
pub fn parse_value(prog: &Program, src: &str) -> Result<Term, Diag> {
    parse_written_value(prog, src).map(|v| v.strip())
}

/// Parses a value as written, for reading it at a type (§1.2): a rational literal whose value
/// is an integer, such as `4/2`, comes back ascribed `rat`, so that a check at `int` refuses
/// it. Strip the result ([`Term::strip`]) before it runs.
pub fn parse_written_value(prog: &Program, src: &str) -> Result<Term, Diag> {
    streamlog_core::deep(|| lower_value(prog, &parse_term(src)?))
}

#[cfg(test)]
mod tests {
    use super::*;
    use streamlog_core::{Style, program_to_string};

    const EX1: &str = r#"
        data atom = done
        Ext: out : ch(pair(int, atom))

        P₀ = (νφ:int)(νc:atom, 2)( (φ! := 42) . c⟨done⟩ . 0
                                  | wait φ(x) . c(y) . out⟨pair(x, y)⟩ . 0 )
    "#;

    const EX2: &str = r#"
        data node = a | b | c | d
        Ext: report : ch(set(node))

        table edge : −node × −node          rows (a,b), (b,c), (c,d)
        pred  path : −node × −node
        path(x, y) :- edge(x, y) . 0
        path(x, y) :- (∃z:node) edge(x, z) . path(z, y) . 0

        P₀ = (∃s:set(node)) (∃y:node) (s = @gpu all(y : path(a, y))) . report⟨s⟩ . 0
    "#;

    const EX3: &str = r#"
        data req = get(ch(int))
        Ext: out : ch(int)

        proc handle : +req × +int
        handle(m, n) :- (∃r:ch(int)) (m = get(r)) . r⟨n⟩ . 0

        proc server : +ch(req) × +int
        server(inbox, n) :- inbox(m) . spawn handle(m, n) . server(inbox, n) . 0

        proc client : +ch(req)
        client(inbox) :- (νreply:int, 1) inbox⟨get(reply)⟩ . reply(v) . out⟨v⟩ . 0

        P₀ = (νinbox:req, 4) spawn server(inbox, 7) . spawn client(inbox) . spawn client(inbox) . 0
    "#;

    fn roundtrip(src: &str) {
        let prog = load_formal(src).unwrap_or_else(|d| panic!("{d:?}"));
        for style in [Style::Unicode, Style::Ascii] {
            let printed = program_to_string(&prog, style);
            let again = load_formal(&printed).unwrap_or_else(|d| panic!("{d:?}\n{printed}"));
            assert_eq!(prog, again, "round trip through {style:?}:\n{printed}");
        }
    }

    #[test]
    fn the_three_examples_of_the_specification_parse_and_round_trip() {
        roundtrip(EX1);
        roundtrip(EX2);
        roundtrip(EX3);
    }

    #[test]
    fn shadowing_becomes_alpha_renaming() {
        let prog = load_formal(
            "ext out : ch(int)\nmain = (exists x:int) (x = 1) . (exists x:int) (x = 2) . out<x> . 0",
        )
        .unwrap();
        let printed = program_to_string(&prog, Style::Ascii);
        assert!(printed.contains("out<x_1>"), "{printed}");
    }

    #[test]
    fn head_must_be_linear_and_tables_have_no_clauses() {
        // N4
        let d = load_formal("proc d : prom(int) * +int\nd(u, u) :- (u := 0) . 0\nmain = 0").unwrap_err();
        assert!(d[0].msg.contains("linear"), "{d:?}");
        // N11
        let d = load_formal("table t : -int rows (1)\nt(x) :- (x = 2) . 0\nmain = 0").unwrap_err();
        assert!(d[0].msg.contains("table"), "{d:?}");
    }

    // -- the KL1-flavoured front-end ---------------------------------------------------

    const EX2_KL1: &str = r#"
        :- data node = a | b | c | d.
        :- ext report : ch(set(node)).

        :- table edge(-node, -node) = {(a,b), (b,c), (c,d)}.
        :- pred path(-node, -node).
        path(X, Y) :- edge(X, Y).
        path(X, Y) :- edge(X, Z), path(Z, Y).

        main :- S = @gpu all(Y : path(a, Y)), report ! S.
    "#;

    const EX3_KL1: &str = r#"
        :- data req = get(ch(int)).
        :- ext out : ch(int).

        :- proc handle(+req, +int).
        handle(M, N) :- M = get(R), R ! N.

        :- proc server(+ch(req), +int).
        server(Inbox, N) :- Inbox ? M, spawn handle(M, N), server(Inbox, N).

        :- proc client(+ch(req)).
        client(Inbox) :- new Reply : ch(int, 1), Inbox ! get(Reply), Reply ? V, out ! V.

        main :- new Inbox : ch(req, 4), spawn server(Inbox, 7), spawn client(Inbox), spawn client(Inbox).
    "#;

    /// The formal rendering with the case of letters ignored: the KL1-flavoured syntax
    /// capitalises variables, and nothing else may differ.
    fn folded(prog: &Program) -> String {
        program_to_string(prog, Style::Ascii).to_lowercase()
    }

    #[test]
    fn kl1_programs_desugar_to_the_programs_of_the_specification() {
        // Implicit variables are bound by ∃ at the front of the clause, in the order in
        // which they are written, at the types the declarations give them.
        for (kl1, formal) in [(EX2_KL1, EX2), (EX3_KL1, EX3)] {
            let sugared = load_kl1(kl1).unwrap_or_else(|d| panic!("{d:?}"));
            let plain = load_formal(formal).unwrap();
            assert_eq!(folded(&sugared), folded(&plain));
        }
    }

    #[test]
    fn every_program_prints_in_kl1_and_reads_back() {
        for src in [EX1, EX2, EX3] {
            let prog = load_formal(src).unwrap();
            let printed = program_to_kl1(&prog).unwrap();
            let again = load_kl1(&printed).unwrap_or_else(|d| panic!("{d:?}\n{printed}"));
            assert_eq!(program_to_kl1(&again).unwrap(), printed);
            assert_eq!(folded(&again), folded(&prog), "{printed}");
        }
    }

    #[test]
    fn kl1_diagnostics() {
        // A type that the declarations do not determine.
        let d = load_kl1(":- ext out : ch(int).\nmain :- X = Y, out ! 1.").unwrap_err();
        assert!(d[0].msg.contains("cannot be inferred"), "{d:?}");
        // The explicit binder settles it.
        load_kl1(":- ext out : ch(int).\nmain :- exists X : int, exists Y : int, X = Y, out ! 1.").unwrap();
        // Variables are capitalised, symbols are not.
        let d = load_kl1(":- ext out : ch(int).\nmain :- new c : ch(int, 1), c ! 1.").unwrap_err();
        assert!(d[0].msg.contains("must be a variable"), "{d:?}");
        let d = load_kl1(":- data Node = a.\nmain :- true.").unwrap_err();
        assert!(d[0].msg.contains("variables"), "{d:?}");
        // `if` and `|` end the sequence they are in.
        let d = load_kl1(":- ext out : ch(int).\nmain :- ( out ! 1 | out ! 2 ), out ! 3.").unwrap_err();
        assert!(d[0].msg.contains("nothing can follow"), "{d:?}");
        // The rules of the language are those of the formal syntax: N4.
        let d = load_kl1(":- proc d(prom(int), +int).\nd(U, U) :- U := 0.\nmain :- true.").unwrap_err();
        assert!(d[0].msg.contains("linear"), "{d:?}");
    }

    #[test]
    fn values_parse_in_canonical_form() {
        let prog = load_formal(EX2).unwrap();
        let v = parse_value(&prog, "{d, b, c, b}").unwrap();
        assert_eq!(v.to_string(), "{b,c,d}");
    }
}
