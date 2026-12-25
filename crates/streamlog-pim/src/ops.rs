//! The clauses of the pure predicates as operations of a small machine with registers, which the
//! search runs (`engine`).
//!
//! **Chunks.** The body of a clause is a sequence of goals. A *chunk* goes up to a call and includes it:
//! what a call does is unknown, so nothing outlives it but what is in the store. Within a chunk a
//! value can stay in a register.
//!
//! **Registers and slots.** The arguments of a call are in the first registers when a clause is
//! entered. A variable has a *slot* in the frame of the clause if something may refer to it or read
//! it later: a term of the clause in which it occurs, another chunk, or a call that is to
//! bind it. Every other variable lives in a register, and is not in the store at all. So the frame of `app([H | T], M, [H | U])
//! :- app(T, M, U)` has two cells, for `H` and `U`, which the term `[H | U]` names.
//!
//! **What the modes say.** The checker has proved that the `+` arguments of a call are ground when it is made
//! and its `−` arguments when it has an answer (§2.4). An equation between a variable that is known to be ground and a
//! constructor therefore only takes a term apart ([`Op::Take`]): it builds nothing, so the variables in it need no
//! slot. Where the variable may still be unbound, the equation may have to build the term ([`Op::Match`]);
//! and if all variables in it are ground or occur for the first time, no occurs check is needed (§1.7): the
//! variable that is bound is neither.
//!
//! **Which clause.** The guard of a clause is an equation at its beginning between a parameter and
//! a constructor. For the parameter that most guards look at, a table gives the clauses that
//! may match by the constructor of the argument ([`Entry`]).

use crate::code::{Compiler, PredIx, Slots, TermId, closed};
use crate::store::Cell;
use std::collections::{HashMap, HashSet};
use streamlog_core::{
    AggKind, Aggregate, Builtin, Ctor, Goal, IntOp, Kind, Mode, PureClause, Query, Term, Ty, Var, builtin,
    is_builtin_symbol,
};

/// The place of an operation in the code.
pub type At = u32;

/// No clause, or the end of a list of them.
pub const NONE: u32 = u32::MAX;

/// Where an operation finds a term.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Arg {
    /// In this register.
    Reg(u32),
    /// In the cell of this slot of the frame.
    Slot(u32),
    /// The variable of this slot, which nothing has bound yet.
    Fresh(u32),
    /// A term of the code without a variable: the number of its cell in `Code::consts`.
    Const(u32),
    /// A term of the code that is read in the frame.
    Term(TermId),
    /// The same, if all its variables are ground.
    Ground(TermId),
}

/// Where an operation puts what it finds.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Dst {
    Reg(u32),
    /// Into the unbound cell of this slot, to which nothing refers yet.
    Slot(u32),
    /// Nobody reads it.
    Nowhere,
}

/// An argument of the constructor of an equation.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Part {
    /// A variable that occurs here for the first time: it takes what stands there.
    First(Dst),
    /// Anything else, to be unified with what stands there.
    Same(Arg),
}

/// What a call calls.
#[derive(Clone, Copy, Debug)]
pub enum Callee {
    Pred(PredIx),
    Builtin(&'static Builtin),
}

/// A call: its arguments, and which of the first 64 are `+`, so ground, a bit for each.
#[derive(Clone, Debug)]
pub struct CallCode {
    pub callee: Callee,
    /// The place of its [`Entry`]; nothing for a functional built-in.
    pub entry: u32,
    pub args: Box<[Arg]>,
    pub ground: u64,
}

/// An aggregate `(t = agg{z̄:τ̄ | p(ū)})` (v0.12, §1.4).
#[derive(Debug)]
pub struct AggCode {
    pub kind: AggKind,
    /// The type of the first component of the tuple, which decides the addition of `sum`.
    pub ty: Option<Ty>,
    /// The destination `t`, no register.
    pub dest: Arg,
    /// The slots of the tuple `z̄`.
    pub tuple: Box<[u32]>,
    pub atom: CallCode,
}

// The tag in a place of its own: the search looks at it before every operation.
#[derive(Debug)]
#[repr(u8)]
pub enum Op {
    /// A parameter that has a slot goes there.
    Keep(u32, u32),
    /// A variable that occurs for the first time, in an equation with something known.
    Move(Dst, Arg),
    /// `x = c(…)` for a ground `x`: whether it has this constructor, and its parts.
    Take {
        from: Arg,
        ctor: u32,
        parts: Box<[Part]>,
    },
    /// `x = c(…)` for an `x` that may be unbound. `check`: the occurs check has to look; `ground`: every
    /// variable of the term is ground.
    Match {
        of: Arg,
        term: TermId,
        ctor: u32,
        parts: Box<[Part]>,
        check: bool,
        ground: bool,
    },
    Unify(Arg, Arg),
    /// `x = c(…)` ahead of the last call, after which it stands in the clause ([`early`]): if `x` is unbound and
    /// no variable of the call. Then the next operation is the call, as the last one; otherwise it is left out.
    Early {
        of: Arg,
        term: TermId,
        /// The arguments that the call may bind, but for those that occur for the first time.
        open: Box<[Arg]>,
    },
    /// A functional built-in or a test. The value goes to the destination, if there is one; else the last
    /// argument is unified with it.
    Builtin(&'static Builtin, Box<[Arg]>, Option<Dst>),
    /// A comparison, and a sum, a difference or a product whose value goes to the destination: the
    /// same as [`Op::Builtin`], in a few instructions if both are small integers.
    Compare(IntOp, [Arg; 2], &'static Builtin),
    Compute(IntOp, [Arg; 2], Dst, &'static Builtin),
    /// A call, and what follows it.
    Call(CallCode),
    /// A call that nothing follows.
    Last(CallCode),
    /// `¬p(ū)` (v0.12).
    Not(CallCode),
    Agg(AggCode),
    /// The end of a body.
    Done,
    /// The end of the search of a negated call or of an aggregate's atom: an answer of it.
    Answered,
}

/// A clause: where its operations begin, and how many slots its frame has.
#[derive(Debug)]
pub struct ClauseCode {
    pub at: At,
    pub slots: u32,
    /// When the body begins with an equation between a parameter and a term with a
    /// constructor: the position of the parameter and the constructor. A call whose
    /// argument there has another constructor would fail at that equation, so the engine
    /// does not try the clause.
    pub guard: Option<(u32, u32)>,
    /// A comparison before its first call: a call for which it fails would fail there, so that
    /// where another clause may match as well, this one is not tried.
    pub test: Option<Test>,
}

/// A comparison of a parameter with another one or with a constant.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Test {
    pub op: IntOp,
    pub sides: [Side; 2],
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Side {
    Param(u32),
    Const(Cell),
}

/// How a predicate is entered, or `member`, whose entry comes after those of the predicates: all that a
/// call needs, side by side. The clauses are lists in `Code::lists`: the numbers of clauses in textual
/// order, and [`NONE`] at the end of each.
#[derive(Clone, Copy, Debug)]
pub struct Entry {
    /// The operation that makes the call with the cells of a frame as its arguments.
    pub enter: At,
    pub arity: u32,
    /// The parameter that most guards look at; [`NONE`] if there is no guard, and [`ROWS`] if it is no
    /// predicate with clauses.
    pub switch: u32,
    /// The list for each of the first `ctors` constructors of that parameter: from this place on in
    /// `Code::by`. For any other it is `rest`.
    pub by: u32,
    pub ctors: u32,
    pub rest: u32,
    /// All clauses, for an argument that is unbound.
    pub all: u32,
    /// Whether a guard looks at another parameter, or a clause has a test: then both are still to be tried,
    /// if the list has more than one clause.
    pub more: bool,
}

/// See [`Entry::switch`].
pub const ROWS: u32 = u32::MAX - 1;

/// What a term of the code with a constructor consists of, side by side for the search.
#[derive(Clone, Copy, Debug)]
pub struct Head {
    /// The number of the constructor; [`NO_CTOR`](crate::code::NO_CTOR) for any other term.
    pub ctor: u32,
    /// Its arguments, in `Code::parts`.
    pub from: u32,
    pub to: u32,
}

/// A variable of a clause, by its number: the parameters come first.
type V = usize;

/// A term of a clause, its variables resolved.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
enum Tree {
    Var(V),
    Closed(Term),
    Ctor(Ctor, Vec<Tree>),
}

/// An operand while registers and slots are not given out yet.
#[derive(Clone, Debug)]
enum Operand {
    Var(V),
    /// A variable that nothing has bound yet.
    New(V),
    /// A term, and whether all its variables are ground.
    Tree(Tree, bool),
}

#[derive(Clone, Debug)]
enum Piece {
    First(V),
    Same(Operand),
}

#[derive(Debug)]
struct Asked {
    callee: Callee,
    args: Vec<Operand>,
    ground: u64,
}

#[derive(Debug)]
enum Step {
    Move(V, Operand),
    Take(Operand, u32, Vec<Piece>),
    Match { of: Operand, term: Tree, ctor: u32, parts: Vec<Piece>, check: bool, ground: bool },
    Unify(Operand, Operand),
    Builtin(&'static Builtin, Vec<Operand>, Option<V>),
    Call(Asked),
    Not(Asked),
    Agg { kind: AggKind, ty: Option<Ty>, dest: Operand, tuple: Vec<V>, atom: Asked },
}

/// What is known of the variables of a clause after the goals read so far.
struct Reading<'c, 'p> {
    c: &'c Compiler<'p>,
    names: HashMap<Var, V>,
    /// Whether the variable has occurred.
    known: Vec<bool>,
    /// Whether it is ground, as the modes say.
    ground: Vec<bool>,
    steps: Vec<Step>,
    /// The equations so far. One that has held holds for good, since backtracking takes its bindings back only
    /// together with what follows it. So the second of two equal ones does nothing: every output pattern makes two
    /// (`docs/syntax.md`, *Patterns and clause sets*), one of them after the last call of its body.
    held: HashSet<(Tree, Tree)>,
}

impl Tree {
    fn each(&self, f: &mut impl FnMut(V)) {
        match self {
            Tree::Var(v) => f(*v),
            Tree::Closed(_) => {}
            Tree::Ctor(_, args) => args.iter().for_each(|a| a.each(f)),
        }
    }
}

impl Reading<'_, '_> {
    fn new_var(&mut self) -> V {
        self.known.push(false);
        self.ground.push(false);
        self.known.len() - 1
    }

    fn bind(&mut self, x: &Var) -> V {
        let v = self.new_var();
        self.names.insert(x.clone(), v);
        v
    }

    fn tree(&self, t: &Term) -> Result<Tree, String> {
        if closed(t) {
            return Ok(Tree::Closed(t.clone()));
        }
        match t {
            Term::Var(x) => match self.names.get(x) {
                Some(v) => Ok(Tree::Var(*v)),
                None => Err(format!("the variable `{x:?}` is not bound")),
            },
            Term::Ctor(c, args) => {
                Ok(Tree::Ctor(c.clone(), args.iter().map(|a| self.tree(a)).collect::<Result<_, _>>()?))
            }
            other => Err(format!("the term `{other:?}` cannot occur in a pure clause")),
        }
    }

    /// Whether every variable of the term is ground.
    fn is_ground(&self, t: &Tree) -> bool {
        let mut all = true;
        t.each(&mut |v| all &= self.ground[v]);
        all
    }

    fn all_ground(&mut self, t: &Tree) {
        t.each(&mut |v| self.ground[v] = true);
    }

    /// An operand for the term. All its variables occur here.
    fn from(&mut self, t: Tree) -> Operand {
        match t {
            Tree::Var(v) if std::mem::replace(&mut self.known[v], true) => Operand::Var(v),
            Tree::Var(v) => Operand::New(v),
            t => {
                let ground = self.is_ground(&t);
                t.each(&mut |v| self.known[v] = true);
                Operand::Tree(t, ground)
            }
        }
    }

    /// `x = t` for a variable that is known to be ground.
    fn take(&mut self, x: V, t: Tree) {
        let mut todo = std::collections::VecDeque::from([(x, t)]);
        while let Some((x, t)) = todo.pop_front() {
            let (c, args) = match t {
                Tree::Ctor(c, args) => (c, args),
                Tree::Closed(Term::Ctor(ref c, ref args)) if args.is_empty() => (c.clone(), Vec::new()),
                t => {
                    self.all_ground(&t);
                    let t = self.from(t);
                    self.steps.push(Step::Unify(Operand::Var(x), t));
                    continue;
                }
            };
            let mut parts = Vec::with_capacity(args.len());
            for a in args {
                parts.push(match a {
                    Tree::Var(v) => {
                        self.ground[v] = true;
                        if std::mem::replace(&mut self.known[v], true) {
                            Piece::Same(Operand::Var(v))
                        } else {
                            Piece::First(v)
                        }
                    }
                    Tree::Ctor(..) => {
                        let v = self.new_var();
                        (self.known[v], self.ground[v]) = (true, true);
                        todo.push_back((v, a));
                        Piece::First(v)
                    }
                    Tree::Closed(_) => Piece::Same(Operand::Tree(a, true)),
                });
            }
            self.steps.push(Step::Take(Operand::Var(x), c.idx, parts));
        }
    }

    fn unify(&mut self, a: Tree, b: Tree) {
        if !self.held.insert((a.clone(), b.clone())) {
            // What it says of the variables is new if the others have become ground since.
            if self.is_ground(&a) || self.is_ground(&b) {
                self.all_ground(&a);
                self.all_ground(&b);
            }
            return;
        }
        let (x, t) = match (a, b) {
            (Tree::Var(x), Tree::Var(y)) if x == y => return,
            // The variable that occurs for the first time takes the other.
            (Tree::Var(x), Tree::Var(y)) if self.known[x] && !self.known[y] => (y, Tree::Var(x)),
            (Tree::Var(x), t) | (t, Tree::Var(x)) => (x, t),
            (a, b) => {
                let ground = self.is_ground(&a) || self.is_ground(&b);
                let (x, y) = (self.from(a.clone()), self.from(b.clone()));
                self.steps.push(Step::Unify(x, y));
                if ground {
                    self.all_ground(&a);
                    self.all_ground(&b);
                }
                return;
            }
        };
        let mut occurs = false;
        t.each(&mut |v| occurs |= v == x);
        if !self.known[x] && !occurs {
            if let Tree::Var(y) = t {
                if !self.known[y] {
                    let (x, y) = (self.from(Tree::Var(x)), self.from(Tree::Var(y)));
                    self.steps.push(Step::Unify(x, y));
                    return;
                }
            }
            self.ground[x] = self.is_ground(&t);
            let t = self.from(t);
            self.known[x] = true;
            self.steps.push(Step::Move(x, t));
            return;
        }
        if self.known[x] && self.ground[x] {
            self.take(x, t);
            return;
        }
        let ground = self.is_ground(&t);
        let of = self.from(Tree::Var(x));
        match &t {
            Tree::Ctor(c, _) | Tree::Closed(Term::Ctor(c, _)) => {
                let ctor = c.idx;
                let args = match &t {
                    Tree::Ctor(_, args) => args.clone(),
                    Tree::Closed(Term::Ctor(_, args)) => {
                        args.iter().map(|a| Tree::Closed(a.clone())).collect()
                    }
                    _ => Vec::new(),
                };
                // The check looks at variables that have occurred and may be unbound.
                let mut check = occurs;
                t.each(&mut |v| check |= self.known[v] && !self.ground[v]);
                let parts = args
                    .into_iter()
                    .map(|a| match a {
                        Tree::Var(v) if !std::mem::replace(&mut self.known[v], true) => Piece::First(v),
                        a => Piece::Same(self.from(a)),
                    })
                    .collect();
                self.steps.push(Step::Match { of, term: t, ctor, parts, check, ground });
            }
            _ => {
                let t = self.from(t);
                self.steps.push(Step::Unify(of, t));
            }
        }
        if ground {
            self.ground[x] = true;
        }
    }

    /// The call of `q`, after which its `−` arguments are ground.
    fn call(&mut self, q: &Query) -> Result<Asked, String> {
        let (callee, modes) = self.c.callee(q)?;
        let trees = q.args.iter().map(|t| self.tree(t)).collect::<Result<Vec<_>, _>>()?;
        let args = trees.iter().map(|t| self.from(t.clone())).collect();
        trees.iter().for_each(|t| self.all_ground(t));
        Ok(Asked { callee, args, ground: in_mask(&modes) })
    }

    fn goal(&mut self, mut g: &Goal) -> Result<(), String> {
        loop {
            g = match g {
                Goal::True => return Ok(()),
                Goal::Exists(x, _, rest) => {
                    self.bind(x);
                    rest
                }
                Goal::Unify(a, b, rest) => {
                    let (a, b) = (self.tree(a)?, self.tree(b)?);
                    self.unify(a, b);
                    rest
                }
                Goal::Call(q, rest) => {
                    // The value of a built-in may go to a variable that occurs for the first time.
                    let out = q.args.last().map(|t| self.tree(t)).transpose()?;
                    let asked = match (out, builtin(q.pred.as_str())) {
                        (Some(Tree::Var(v)), Some(b)) if b.kind == Kind::Functional && !self.known[v] => {
                            let mut again = false;
                            for t in &q.args[..q.args.len() - 1] {
                                self.tree(t)?.each(&mut |w| again |= w == v);
                            }
                            (self.call(q)?, (!again).then_some(v))
                        }
                        _ => (self.call(q)?, None),
                    };
                    self.steps.push(match asked {
                        (Asked { callee: Callee::Builtin(b), mut args, .. }, out)
                            if b.kind != Kind::Several =>
                        {
                            if out.is_some() {
                                args.pop();
                            }
                            Step::Builtin(b, args, out)
                        }
                        (asked, _) => Step::Call(asked),
                    });
                    rest
                }
                Goal::Not(q, rest) => {
                    let asked = self.call(q)?;
                    self.steps.push(Step::Not(asked));
                    rest
                }
                Goal::Agg(a, rest) => {
                    self.aggregate(a)?;
                    rest
                }
            };
        }
    }

    fn aggregate(&mut self, a: &Aggregate) -> Result<(), String> {
        let dest = self.tree(&a.dest)?;
        let from = self.from(dest.clone());
        // The tuple is bound in the atom only; its variables are slots of the frame.
        let tuple: Vec<V> = a.tuple.iter().map(|(z, _)| self.bind(z)).collect();
        tuple.iter().for_each(|v| self.known[*v] = true);
        let ty = a.tuple.first().map(|(_, ty)| ty.clone());
        let atom = self.call(&a.atom)?;
        self.all_ground(&dest);
        self.steps.push(Step::Agg { kind: a.kind, ty, dest: from, tuple, atom });
        Ok(())
    }
}

/// The `+` positions among the first 64, a bit for each.
pub fn in_mask(modes: &[Mode]) -> u64 {
    modes.iter().take(64).enumerate().filter(|(_, m)| **m == Mode::In).fold(0, |all, (i, _)| all | 1 << i)
}

/// How an operation uses a variable.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Use {
    /// It puts something there that was unknown before.
    Put,
    Read,
    /// It names its cell: in a term that is read in the frame, or to have it bound.
    Named,
}

/// Every variable that the step uses.
fn each_operand(step: &Step, f: &mut impl FnMut(V, Use)) {
    fn operand(o: &Operand, f: &mut impl FnMut(V, Use)) {
        match o {
            Operand::Var(v) => f(*v, Use::Read),
            Operand::New(v) => f(*v, Use::Named),
            Operand::Tree(t, _) => t.each(&mut |v| f(v, Use::Named)),
        }
    }
    fn pieces(parts: &[Piece], f: &mut impl FnMut(V, Use)) {
        for part in parts {
            match part {
                Piece::First(v) => f(*v, Use::Put),
                Piece::Same(o) => operand(o, f),
            }
        }
    }
    match step {
        Step::Move(v, from) => {
            operand(from, f);
            f(*v, Use::Put);
        }
        Step::Take(from, _, parts) => {
            operand(from, f);
            pieces(parts, f);
        }
        Step::Match { of, term, parts, .. } => {
            operand(of, f);
            pieces(parts, f);
            // The term may have to be built, so it names its variables.
            term.each(&mut |v| f(v, Use::Named));
        }
        Step::Unify(a, b) => {
            operand(a, f);
            operand(b, f);
        }
        Step::Builtin(_, args, out) => {
            args.iter().for_each(|o| operand(o, f));
            out.iter().for_each(|v| f(*v, Use::Put));
        }
        Step::Call(asked) | Step::Not(asked) => asked.args.iter().for_each(|o| operand(o, f)),
        Step::Agg { dest, tuple, atom, .. } => {
            // It is unified with the value when the search of the atom has ended.
            operand(dest, f);
            if let Operand::Var(v) = dest {
                f(*v, Use::Named);
            }
            tuple.iter().for_each(|v| f(*v, Use::Named));
            atom.args.iter().for_each(|o| operand(o, f));
        }
    }
}

/// Where each variable of a clause lives.
struct Homes {
    /// The slot, for those that have one.
    slot: Vec<Option<u32>>,
    /// The register, for the others.
    reg: Vec<u32>,
    /// Whether anything reads it.
    read: Vec<bool>,
    slots: u32,
    regs: u32,
}

impl Homes {
    /// `params`: how many of the `vars` variables are parameters.
    fn new(steps: &[Step], params: usize, vars: usize) -> Homes {
        let mut in_frame = vec![false; vars];
        let mut read = vec![false; vars];
        // The chunk in which each variable has occurred.
        let mut chunk: Vec<Option<u32>> = (0..vars).map(|v| (v < params).then_some(0)).collect();
        let mut now = 0;
        for step in steps {
            each_operand(step, &mut |v, use_| {
                read[v] |= use_ != Use::Put;
                in_frame[v] |= use_ == Use::Named || chunk[v].is_some_and(|c| c != now);
                chunk[v] = Some(now);
            });
            if matches!(step, Step::Call(_) | Step::Not(_) | Step::Agg { .. }) {
                now += 1;
            }
        }
        let mut slots = 0;
        let slot = in_frame
            .iter()
            .map(|in_frame| {
                in_frame.then(|| {
                    slots += 1;
                    slots - 1
                })
            })
            .collect::<Vec<_>>();
        // The parameters are where the call has put them. After a call every register is free again.
        let mut next = vec![0; now as usize + 1];
        next[0] = params as u32;
        let mut reg = vec![0; vars];
        for v in 0..vars {
            if v < params {
                reg[v] = v as u32;
            } else if let (None, Some(c)) = (slot[v], chunk[v]) {
                reg[v] = next[c as usize];
                next[c as usize] += 1;
            }
        }
        let regs = next.into_iter().max().unwrap_or(0);
        Homes { slot, reg, read, slots, regs }
    }

    fn arg(&self, v: V) -> Arg {
        self.slot[v].map_or(Arg::Reg(self.reg[v]), Arg::Slot)
    }

    fn dst(&self, v: V) -> Dst {
        match self.slot[v] {
            Some(slot) => Dst::Slot(slot),
            None if self.read[v] => Dst::Reg(self.reg[v]),
            None => Dst::Nowhere,
        }
    }
}

/// Puts the operations of a clause into the code.
struct Writing<'c, 'p> {
    c: &'c mut Compiler<'p>,
    homes: Homes,
    /// The terms with arguments so far. An output pattern stands in two equations of its clause
    /// (`docs/syntax.md`, *Patterns and clause sets*): as one term of the code, it is found to be the
    /// same at one look.
    built: HashMap<Tree, TermId>,
}

impl Writing<'_, '_> {
    /// A term as a term of the code, which is read in the frame.
    fn term(&mut self, t: &Tree) -> TermId {
        if let Some(id) = self.built.get(t) {
            return *id;
        }
        let id = self.node(t);
        if matches!(t, Tree::Ctor(..) | Tree::Closed(Term::Ctor(..))) {
            self.built.insert(t.clone(), id);
        }
        id
    }

    fn node(&mut self, t: &Tree) -> TermId {
        match t {
            Tree::Var(v) => {
                let slot = self.homes.slot[*v].expect("a variable of a term has a slot");
                self.c.slot_term(slot)
            }
            Tree::Closed(t) => self.c.closed_term(t),
            Tree::Ctor(c, args) => {
                let args = args.iter().map(|a| self.node(a)).collect();
                self.c.ctor_term(c.clone(), args)
            }
        }
    }

    /// The operand for a term of the code, whose variables are all ground or not.
    fn whole(&mut self, id: TermId, t: &Tree, ground: bool) -> Arg {
        match t {
            Tree::Closed(_) => self.c.constant(id),
            _ if ground => Arg::Ground(id),
            _ => Arg::Term(id),
        }
    }

    fn from(&mut self, f: &Operand) -> Arg {
        match f {
            Operand::Var(v) => self.homes.arg(*v),
            Operand::New(v) => Arg::Fresh(self.homes.slot[*v].expect("a variable to be bound has a slot")),
            Operand::Tree(t, ground) => {
                let id = self.term(t);
                self.whole(id, t, *ground)
            }
        }
    }

    /// The parts of an equation. `ids`: the arguments of its term, if that is a term of the code.
    fn parts(&mut self, parts: &[Piece], ids: &[TermId]) -> Box<[Part]> {
        parts
            .iter()
            .enumerate()
            .map(|(i, p)| match p {
                Piece::First(v) => Part::First(self.homes.dst(*v)),
                Piece::Same(Operand::Tree(t, ground)) => {
                    let id = ids.get(i).copied().unwrap_or_else(|| self.term(t));
                    Part::Same(self.whole(id, t, *ground))
                }
                Piece::Same(f) => Part::Same(self.from(f)),
            })
            .collect()
    }

    fn call(&mut self, asked: &Asked) -> CallCode {
        CallCode {
            callee: asked.callee,
            entry: self.c.entry_of(asked.callee),
            args: asked.args.iter().map(|f| self.from(f)).collect(),
            ground: asked.ground,
        }
    }

    fn step(&mut self, step: &Step, last: bool) -> Option<Op> {
        Some(match step {
            Step::Move(v, f) => match self.homes.dst(*v) {
                Dst::Nowhere => return None,
                to => Op::Move(to, self.from(f)),
            },
            Step::Take(f, ctor, parts) => {
                Op::Take { from: self.from(f), ctor: *ctor, parts: self.parts(parts, &[]) }
            }
            Step::Match { of, term, ctor, parts, check, ground } => {
                let term = self.term(term);
                let ids = self.c.args_of(term);
                Op::Match {
                    of: self.from(of),
                    term,
                    ctor: *ctor,
                    parts: self.parts(parts, &ids),
                    check: *check,
                    ground: *ground,
                }
            }
            Step::Unify(a, b) => Op::Unify(self.from(a), self.from(b)),
            Step::Builtin(b, args, out) => {
                let args: Box<[Arg]> = args.iter().map(|f| self.from(f)).collect();
                let out = out.map(|v| self.homes.dst(v));
                match (b.int_op(), &*args, out) {
                    (Some(op), [x, y], None) if b.kind == Kind::Test => Op::Compare(op, [*x, *y], b),
                    (Some(op), [x, y], Some(to)) => Op::Compute(op, [*x, *y], to, b),
                    _ => Op::Builtin(b, args, out),
                }
            }
            Step::Call(asked) if last => Op::Last(self.call(asked)),
            Step::Call(asked) => Op::Call(self.call(asked)),
            Step::Not(asked) => Op::Not(self.call(asked)),
            Step::Agg { kind, ty, dest, tuple, atom } => Op::Agg(AggCode {
                kind: *kind,
                ty: ty.clone(),
                dest: self.from(dest),
                tuple: tuple.iter().filter_map(|v| self.homes.slot[*v]).collect(),
                atom: self.call(atom),
            }),
        })
    }
}

/// Compiles the clause, and says how many registers it uses.
pub fn clause(c: &mut Compiler, clause: &PureClause, modes: &[Mode]) -> Result<(ClauseCode, u32), String> {
    let mut reading = Reading {
        c,
        names: HashMap::new(),
        known: Vec::new(),
        ground: Vec::new(),
        steps: Vec::new(),
        held: HashSet::new(),
    };
    for (y, mode) in clause.params.iter().zip(modes) {
        let v = reading.bind(y);
        (reading.known[v], reading.ground[v]) = (true, *mode == Mode::In);
    }
    let params = clause.params.len();
    let guard = guard(&reading, &clause.body)?;
    reading.goal(&clause.body)?;
    let (steps, vars) = (reading.steps, reading.known.len());
    let test = test(c, &steps, params);
    let homes = Homes::new(&steps, params, vars);
    let (slots, regs) = (homes.slots, homes.regs);
    let kept: Vec<Op> =
        (0..params).filter_map(|v| Some(Op::Keep(v as u32, homes.slot[v]?))).filter(|_| slots > 0).collect();
    let mut writing = Writing { c, homes, built: HashMap::new() };
    let mut ops = kept;
    for (i, step) in steps.iter().enumerate() {
        ops.extend(writing.step(step, i + 1 == steps.len()));
    }
    if !matches!(ops.last(), Some(Op::Last(_))) {
        ops.push(Op::Done);
    }
    early(c, &mut ops);
    let at = c.push_ops(ops);
    Ok((ClauseCode { at, slots, guard, test }, regs))
}

/// A clause that ends with a call and then an equation `x = c(…)`, as `app(xs, ys, zs) :- xs = cons(x, t) . app(t, ys, r) .
/// zs = cons(x, r)`, keeps a continuation for each call only to build a term when it comes back. If `x` is unbound and the
/// call cannot see it, the equation holds whenever the call has an answer, and may as well be made before: `x` occurs
/// neither in the `+` arguments, which are ground, nor among the variables that the call may bind, nor in the
/// term, whose variables are ground after the call. So the answers, their order and whether the search ends are the same.
/// The clause gets both forms, and [`Op::Early`] decides at each call.
fn early(c: &Compiler, ops: &mut Vec<Op>) {
    let [.., Op::Call(call), Op::Match { of, term, check: false, ground: true, .. }, Op::Done] =
        ops.as_slice()
    else {
        return;
    };
    // Which arguments are ground is known of the first 64.
    if call.args.len() > 64 {
        return;
    }
    let open = call
        .args
        .iter()
        .enumerate()
        .filter(|(i, a)| call.ground >> i & 1 == 0 && !matches!(a, Arg::Fresh(_)));
    let open = open.map(|(_, a)| *a).collect();
    let (mut of, term, last) = (*of, *term, Op::Last(call.clone()));
    let mut before = ops.len() - 3;
    // If only the equation reads the slot of a parameter, it is needed only where the equation comes last.
    if let Arg::Slot(slot) = of {
        let keeps = ops.iter().position(|op| matches!(op, Op::Keep(_, s) if *s == slot));
        let others =
            |(i, op): (usize, &Op)| i + 2 != ops.len() && !matches!(op, Op::Keep(..)) && c.reads(op, slot);
        let first_chunk = !ops[..before]
            .iter()
            .any(|op| matches!(op, Op::Call(_) | Op::Not(_) | Op::Agg(_) | Op::Early { .. }));
        if let (Some(at), true, false) = (keeps, first_chunk, ops.iter().enumerate().any(others)) {
            let keep = ops.remove(at);
            before -= 1;
            if let Op::Keep(reg, _) = keep {
                of = Arg::Reg(reg);
            }
            ops.insert(before, keep);
        }
    }
    ops.splice(before..before, [Op::Early { of, term, open }, last]);
}

/// See [`ClauseCode::test`]. The parameters are the first variables.
fn test(c: &mut Compiler, steps: &[Step], params: usize) -> Option<Test> {
    // A parameter, or a constant that is no constructor: those are for the guard.
    let side = |o: &Operand| match o {
        Operand::Var(v) => *v < params,
        Operand::Tree(Tree::Closed(t), _) => !matches!(t, Term::Ctor(..) | Term::Tup(_)),
        _ => false,
    };
    let is_var = |o: &Operand| matches!(o, Operand::Var(_));
    let before = |step: &&Step| !matches!(step, Step::Call(_) | Step::Not(_) | Step::Agg { .. });
    let (op, a, b) = steps.iter().take_while(before).find_map(|step| match step {
        Step::Builtin(b, args, None) if b.kind == Kind::Test => match args.as_slice() {
            [x, y] if side(x) && side(y) && (is_var(x) || is_var(y)) => Some((b.int_op()?, x, y)),
            _ => None,
        },
        // Of two parameters one may be unbound.
        Step::Unify(x, y) if side(x) && side(y) && is_var(x) != is_var(y) => Some((IntOp::Eq, x, y)),
        _ => None,
    })?;
    let mut read = |o: &Operand| match o {
        Operand::Var(v) => Side::Param(*v as u32),
        Operand::Tree(Tree::Closed(t), _) => {
            let id = c.closed_term(t);
            Side::Const(constant_cell(id, Some(t)))
        }
        _ => unreachable!("a side is a parameter or a constant"),
    };
    Some(Test { op, sides: [read(a), read(b)] })
}

/// See [`ClauseCode::guard`]. The parameters are the first variables.
fn guard(reading: &Reading, body: &Goal) -> Result<Option<(u32, u32)>, String> {
    let mut names = HashMap::new();
    let mut body = body;
    while let Goal::Exists(x, _, rest) = body {
        // It hides a parameter of the same name.
        names.insert(x, ());
        body = rest;
    }
    let Goal::Unify(a, b, _) = body else { return Ok(None) };
    let param = |t: &Term| match t {
        Term::Var(x) if !names.contains_key(x) => reading.names.get(x).map(|v| *v as u32),
        _ => None,
    };
    let ctor = |t: &Term| match t {
        Term::Ctor(c, _) => Some(c.idx),
        _ => None,
    };
    Ok(param(a).zip(ctor(b)).or_else(|| param(b).zip(ctor(a))))
}

/// The entry of a predicate with the clauses `from..to`, as lists by the constructor of an argument.
pub fn entry(c: &mut Compiler, from: u32, to: u32) -> Entry {
    let guards: Vec<Option<(u32, u32)>> = c.clauses(from, to).iter().map(|clause| clause.guard).collect();
    let mut most: Option<(usize, u32)> = None;
    for (at, _) in guards.iter().flatten() {
        let n = guards.iter().flatten().filter(|(other, _)| other == at).count();
        if most.is_none_or(|(m, _)| n > m) {
            most = Some((n, *at));
        }
    }
    let all = c.push_list(from..to);
    let tests = c.clauses(from, to).iter().any(|clause| clause.test.is_some());
    let none = Entry { enter: 0, arity: 0, switch: NONE, by: 0, ctors: 0, rest: all, all, more: tests };
    let Some((_, at)) = most else { return none };
    let ctors = guards.iter().flatten().filter(|(other, _)| *other == at).map(|(_, ctor)| ctor + 1).max();
    let ctors = ctors.unwrap_or(0);
    let mut list = |ctor: Option<u32>| {
        let fits = |i: &u32| match guards[(*i - from) as usize] {
            Some((other, wants)) if other == at => Some(wants) == ctor,
            _ => true,
        };
        c.push_list((from..to).filter(fits))
    };
    let rest = list(None);
    let by = (0..ctors).map(|ctor| list(Some(ctor))).collect();
    let by = c.push_by(by);
    let more = tests || guards.iter().flatten().any(|(other, _)| *other != at);
    Entry { switch: at, by, ctors, rest, more, ..none }
}

/// The entry of a table, or of `member`.
pub fn rows() -> Entry {
    Entry { enter: 0, arity: 0, switch: ROWS, by: 0, ctors: 0, rest: 0, all: 0, more: false }
}

impl Compiler<'_> {
    /// What the query calls, and the modes of its positions.
    pub fn callee(&self, q: &Query) -> Result<(Callee, Vec<Mode>), String> {
        let (callee, modes): (_, Vec<Mode>) = if is_builtin_symbol(q.pred.as_str()) {
            let Some(b) = builtin(q.pred.as_str()) else {
                return Err(format!("`{}` is not in the table of built-ins (§1.8)", q.pred));
            };
            (Callee::Builtin(b), b.params.iter().map(|(m, _)| *m).collect())
        } else {
            let Some(p) = self.pred(&q.pred) else { return Err(format!("`{}` is not a predicate", q.pred)) };
            (Callee::Pred(p.0), p.1.iter().map(|(m, _)| *m).collect())
        };
        if modes.len() != q.args.len() {
            return Err(format!("`{}` is called with the wrong number of arguments", q.pred));
        }
        Ok((callee, modes))
    }
}

/// The call of a predicate or of `member` whose arguments are the cells of a frame made for them: how a
/// choice point and a search that pauses at a call keep them.
pub fn enter(callee: Callee, entry: u32, modes: &[Mode]) -> Op {
    let args = (0..modes.len() as u32).map(Arg::Slot).collect();
    Op::Last(CallCode { callee, entry, args, ground: in_mask(modes) })
}

/// What an operation names in the frame of its clause.
#[derive(Clone, Copy)]
pub enum Named {
    Slot(u32),
    Term(TermId),
}

/// Everything that an operation names in the frame, what it puts something into included.
pub fn each_name(op: &Op, f: &mut impl FnMut(Named)) {
    fn arg(a: Arg, f: &mut impl FnMut(Named)) {
        match a {
            Arg::Slot(s) | Arg::Fresh(s) => f(Named::Slot(s)),
            Arg::Term(t) | Arg::Ground(t) => f(Named::Term(t)),
            Arg::Reg(_) | Arg::Const(_) => {}
        }
    }
    fn dst(d: Dst, f: &mut impl FnMut(Named)) {
        if let Dst::Slot(s) = d {
            f(Named::Slot(s));
        }
    }
    match op {
        Op::Keep(_, s) => f(Named::Slot(*s)),
        Op::Move(to, from) => {
            arg(*from, f);
            dst(*to, f);
        }
        Op::Take { from: of, parts, .. } | Op::Match { of, parts, .. } => {
            arg(*of, f);
            for part in parts {
                match part {
                    Part::First(to) => dst(*to, f),
                    Part::Same(a) => arg(*a, f),
                }
            }
            if let Op::Match { term, .. } = op {
                f(Named::Term(*term));
            }
        }
        Op::Unify(a, b) => {
            arg(*a, f);
            arg(*b, f);
        }
        Op::Early { of, term, open } => {
            arg(*of, f);
            f(Named::Term(*term));
            open.iter().for_each(|a| arg(*a, f));
        }
        Op::Compare(_, sides, _) => sides.iter().for_each(|a| arg(*a, f)),
        Op::Compute(_, sides, to, _) => {
            sides.iter().for_each(|a| arg(*a, f));
            dst(*to, f);
        }
        Op::Builtin(_, args, out) => {
            args.iter().for_each(|a| arg(*a, f));
            out.iter().for_each(|to| dst(*to, f));
        }
        Op::Call(call) | Op::Last(call) | Op::Not(call) => call.args.iter().for_each(|a| arg(*a, f)),
        Op::Agg(agg) => {
            arg(agg.dest, f);
            agg.tuple.iter().for_each(|s| f(Named::Slot(*s)));
            agg.atom.args.iter().for_each(|a| arg(*a, f));
        }
        Op::Done | Op::Answered => {}
    }
}

/// Whether nothing follows the operation in its body.
pub fn ends(op: &Op) -> bool {
    matches!(op, Op::Done | Op::Last(_) | Op::Answered)
}

/// For every operation, the slots that it and those after it in its body name: the least and the greatest.
/// `terms` has them for the terms.
pub fn slots_from(ops: &[Op], terms: &[Slots]) -> Vec<Slots> {
    let mut out = vec![Slots::NONE; ops.len()];
    let mut all = Slots::NONE;
    for (i, op) in ops.iter().enumerate().rev() {
        if ends(op) {
            all = Slots::NONE;
        }
        each_name(op, &mut |name| {
            all = all.and(match name {
                Named::Slot(s) => Slots { first: s, last: s },
                Named::Term(t) => terms[t as usize],
            });
        });
        out[i] = all;
    }
    out
}

/// The cell of a term of the code without a variable.
pub fn constant_cell(id: TermId, t: Option<&Term>) -> Cell {
    match t {
        Some(Term::Int(n)) => n.small().and_then(Cell::int).unwrap_or(Cell::ground(id, 0)),
        _ => Cell::ground(id, 0),
    }
}
