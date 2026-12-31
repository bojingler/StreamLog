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
//! There is one set of registers. A variable that is an argument of the next call goes to the register of its place there at
//! once, unless the parameter in it is still to be read; so a call has only to move what is not in its place yet ([`CallCode::puts`]).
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

/// A call.
#[derive(Clone, Debug)]
pub struct CallCode {
    pub callee: Callee,
    /// The place of its [`Entry`]; nothing for a functional built-in.
    pub entry: u32,
    pub args: Box<[Arg]>,
    /// How they get into the registers: what is not there already, in an order that overwrites nothing which is still to
    /// be read.
    pub puts: Box<[Put]>,
}

/// What a call puts into a register before the predicate is entered: the argument of that position, marked as ground if the modes
/// say that it is.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Put {
    pub from: Arg,
    pub to: u32,
    pub ground: bool,
}

impl CallCode {
    /// `settled`: the positions whose argument, if it is in its register already, is there as a call would
    /// put it. `free`: the first register that holds nothing. Also gives the first register after those used.
    fn new(
        callee: Callee,
        entry: u32,
        args: Box<[Arg]>,
        ground: u64,
        settled: impl Fn(usize) -> bool,
        mut free: u32,
    ) -> (CallCode, u32) {
        let mut left: Vec<Put> = Vec::new();
        for (i, from) in args.iter().enumerate() {
            if *from != Arg::Reg(i as u32) || !settled(i) {
                left.push(Put { from: *from, to: i as u32, ground: i < 64 && ground >> i & 1 == 1 });
            }
        }
        // One after the other, each when no other one reads its register any more. In a ring each waits for the next:
        // then one register is read into a free one first.
        let mut puts = Vec::with_capacity(left.len());
        while !left.is_empty() {
            let read = |k: usize| {
                let to = Arg::Reg(left[k].to);
                left.iter().enumerate().any(|(other, put)| other != k && put.from == to)
            };
            if let Some(k) = (0..left.len()).find(|k| !read(*k)) {
                puts.push(left.remove(k));
            } else {
                let from = Arg::Reg(left[0].to);
                puts.push(Put { from, to: free, ground: false });
                left.iter_mut().filter(|put| put.from == from).for_each(|put| put.from = Arg::Reg(free));
                free += 1;
            }
        }
        (CallCode { callee, entry, args, puts: puts.into() }, free)
    }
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
    /// The same for one that changes a set. Last the arguments of which nothing reads the value any more, a bit for each:
    /// the new set may take their elements (`sole`). An operation of its own, so that all others do not ask.
    Change(&'static Builtin, Box<[Arg]>, Option<Dst>, u8),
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
    Agg(Box<AggCode>),
    /// The end of a body.
    Done,
    /// The end of the search of a negated call or of an aggregate's atom: an answer of it.
    Answered,
}

/// A clause: where its operations begin, and how many slots its frame has.
#[derive(Clone, Debug)]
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
    /// The constructors for which one clause alone may match, a few of them, and that clause. The search *compares* them with
    /// the constructor of the argument and does not look them up: the branch is predicted, so the operations of the
    /// clause do not wait for the argument, which on a list is the end of a chain of loads.
    pub alone: [Alone; 3],
}

/// See [`Entry::alone`].
#[derive(Clone, Copy, Debug)]
pub struct Alone {
    /// [`NO_ONE`] if this one is not used.
    pub ctor: u32,
    pub at: At,
    pub slots: u32,
}

/// No constructor, and not that of a term without one ([`crate::code::NO_CTOR`]).
pub const NO_ONE: u32 = u32::MAX - 1;
const NOBODY: [Alone; 3] = [Alone { ctor: NO_ONE, at: 0, slots: 0 }; 3];

/// See [`Entry::switch`].
pub const ROWS: u32 = u32::MAX - 1;

/// What a term of the code with a constructor consists of, side by side for the search.
#[derive(Clone, Copy, Debug)]
pub struct Head {
    /// The number of the constructor; [`NO_CTOR`](crate::code::NO_CTOR) for any other term.
    pub ctor: u32,
    /// Its arguments, in `Code::parts`.
    from: u32,
    to: u32,
    /// The same where there are only a few, as in a list: looked at with the constructor, and one load less in the chain of loads
    /// from one element of a list to the next.
    few: [Arg; 2],
}

impl Head {
    /// `parts`: all of `Code::parts` so far, which ends with the arguments of this term, from `from` on.
    pub fn new(ctor: u32, parts: &[Arg], from: usize) -> Head {
        let mut few = [Arg::Reg(0); 2];
        few.iter_mut().zip(&parts[from..]).for_each(|(to, a)| *to = *a);
        Head { ctor, from: from as u32, to: parts.len() as u32, few }
    }

    #[inline(always)]
    pub fn args<'c>(&'c self, parts: &'c [Arg]) -> &'c [Arg] {
        let n = (self.to - self.from) as usize;
        if n <= self.few.len() { &self.few[..n] } else { &parts[self.from as usize..self.to as usize] }
    }
}

/// A variable of a clause, by its number: the parameters come first.
type V = usize;

/// A term of a clause, its variables resolved.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum Tree {
    Var(V),
    Closed(Term),
    Ctor(Ctor, Vec<Tree>),
}

/// An operand while registers and slots are not given out yet.
#[derive(Clone, Debug)]
pub enum Operand {
    Var(V),
    /// A variable that nothing has bound yet.
    New(V),
    /// A term, and whether all its variables are ground.
    Tree(Tree, bool),
}

#[derive(Clone, Debug)]
pub enum Piece {
    First(V),
    Same(Operand),
}

#[derive(Debug)]
pub struct Asked {
    pub callee: Callee,
    pub args: Vec<Operand>,
    ground: u64,
}

#[derive(Debug)]
pub enum Step {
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
    /// (`docs/language/syntax.md`, *Patterns and clause sets*), one of them after the last call of its body.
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
pub enum Use {
    /// It puts something there that was unknown before.
    Put,
    Read,
    /// It names its cell: in a term that is read in the frame, or to have it bound.
    Named,
}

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

/// Every variable that the step uses.
pub fn each_operand(step: &Step, f: &mut impl FnMut(V, Use)) {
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
    /// Whether it is in its register as a call would put it there, for a `+` and for a `−` position: ground and marked so,
    /// or not bound since the predicate was entered.
    settled: Vec<[bool; 2]>,
    slots: u32,
    /// The first register that holds nothing at the end of each chunk.
    free: Vec<u32>,
}

/// The call at the end of a chunk.
fn asked(step: &Step) -> Option<&Asked> {
    match step {
        Step::Call(asked) | Step::Not(asked) | Step::Agg { atom: asked, .. } => Some(asked),
        _ => None,
    }
}

/// Whether the step binds nothing that was there before it.
fn is_quiet(step: &Step) -> bool {
    match step {
        Step::Take(_, _, parts) => parts.iter().all(|p| matches!(p, Piece::First(_))),
        Step::Move(..) => true,
        Step::Builtin(b, _, out) => b.kind == Kind::Test || out.is_some(),
        _ => false,
    }
}

impl Homes {
    /// `ins`: for each parameter whether it is `+`. They are the first of the `vars` variables.
    fn new(steps: &[Step], ins: &[bool], vars: usize) -> Homes {
        let params = ins.len();
        let mut in_frame = vec![false; vars];
        let mut read = vec![false; vars];
        // The chunk in which each variable has occurred.
        let mut chunk: Vec<Option<u32>> = (0..vars).map(|v| (v < params).then_some(0)).collect();
        let mut now = 0;
        // When a variable gets its value, and when a register with a parameter is read last. A step reads
        // at an even time what it reads before it puts anything down, and does the rest at the odd one.
        let mut put = vec![0; vars];
        let mut last = vec![0; params];
        let mut clean: Vec<bool> = (0..vars).map(|v| v < params && ins[v]).collect();
        for (i, step) in steps.iter().enumerate() {
            let time = 2 * i + 2;
            each_operand(step, &mut |v, use_| {
                read[v] |= use_ != Use::Put;
                in_frame[v] |= use_ == Use::Named || chunk[v].is_some_and(|c| c != now);
                chunk[v] = Some(now);
                if use_ == Use::Put {
                    put[v] = time + 1;
                }
            });
            let mut reads = |v: V, time: usize| {
                if v < params {
                    last[v] = last[v].max(time);
                }
            };
            match step {
                Step::Take(from, _, parts) => {
                    operand(from, &mut |v, _| reads(v, time));
                    pieces(parts, &mut |v, _| reads(v, time + 1));
                    parts.iter().for_each(|p| {
                        if let Piece::First(v) = p {
                            clean[*v] = true
                        }
                    });
                }
                Step::Move(v, from) => {
                    operand(from, &mut |v, _| reads(v, time));
                    clean[*v] = match from {
                        Operand::Var(w) => clean[*w],
                        Operand::Tree(_, ground) => *ground,
                        Operand::New(_) => false,
                    };
                }
                Step::Builtin(_, args, out) => {
                    args.iter().for_each(|a| operand(a, &mut |v, _| reads(v, time)));
                    out.iter().for_each(|v| clean[*v] = true);
                }
                _ => each_operand(step, &mut |v, _| reads(v, time + 1)),
            }
            now += u32::from(asked(step).is_some());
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
        // The parameters are where the call has put them. After a call every register is free again. A variable that is an
        // argument of the next call goes to its place at once, if the parameter there is not read any more
        // (one with a slot is copied to it first of all). Any other gets a register of its own.
        let calls: Vec<&Asked> = steps.iter().filter_map(asked).collect();
        let mut free: Vec<u32> = (0..=calls.len())
            .map(|c| calls.get(c).map_or(0, |a| a.args.len()).max(if c == 0 { params } else { 0 }) as u32)
            .collect();
        let mut reg = vec![0; vars];
        for v in 0..vars {
            if v < params {
                reg[v] = v as u32;
            } else if let (None, Some(c)) = (slot[v], chunk[v]) {
                let c = c as usize;
                let place = calls
                    .get(c)
                    .and_then(|call| call.args.iter().position(|a| matches!(a, Operand::Var(w) if *w == v)));
                let is_free = |p: &usize| c > 0 || *p >= params || slot[*p].is_some() || last[*p] < put[v];
                reg[v] = place.filter(is_free).map_or_else(
                    || {
                        free[c] += 1;
                        free[c] - 1
                    },
                    |p| p as u32,
                );
            }
        }
        let quiet = steps.iter().take_while(|step| asked(step).is_none()).all(is_quiet);
        let settled = (0..vars).map(|v| [clean[v] || quiet && v < params, clean[v]]).collect();
        Homes { slot, reg, read, settled, slots, free }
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
    /// The number of the chunk, and how many registers the clause uses.
    chunk: usize,
    regs: u32,
    /// The terms with arguments so far. An output pattern stands in two equations of its clause
    /// (`docs/language/syntax.md`, *Patterns and clause sets*): as one term of the code, it is found to be the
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
        let args = asked.args.iter().map(|f| self.from(f)).collect();
        let entry = self.c.entry_of(asked.callee);
        let settled = |i: usize| match asked.args[i] {
            Operand::Var(v) => self.homes.settled[v][usize::from(i < 64 && asked.ground >> i & 1 == 1)],
            _ => false,
        };
        let free = self.homes.free[self.chunk];
        let (call, regs) = CallCode::new(asked.callee, entry, args, asked.ground, settled, free);
        self.chunk += 1;
        self.regs = self.regs.max(regs);
        call
    }

    fn step(&mut self, step: &Step, spent: u8, last: bool) -> Option<Op> {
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
                    _ if spent != 0 => Op::Change(b, args, out, spent),
                    _ => Op::Builtin(b, args, out),
                }
            }
            Step::Call(asked) if last => Op::Last(self.call(asked)),
            Step::Call(asked) => Op::Call(self.call(asked)),
            Step::Not(asked) => Op::Not(self.call(asked)),
            Step::Agg { kind, ty, dest, tuple, atom } => Op::Agg(Box::new(AggCode {
                kind: *kind,
                ty: ty.clone(),
                dest: self.from(dest),
                tuple: tuple.iter().filter_map(|v| self.homes.slot[*v]).collect(),
                atom: self.call(atom),
            })),
        })
    }
}

/// A clause whose variables are numbered and whose equations are sorted out, and which is no code yet.
#[derive(Debug)]
pub struct Read {
    pub steps: Vec<Step>,
    /// How many variables it has, the parameters first.
    pub vars: usize,
    guard: Option<(u32, u32)>,
}

/// Reads the clause.
pub fn read(c: &Compiler, clause: &PureClause, modes: &[Mode]) -> Result<Read, String> {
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
    let guard = guard(&reading, &clause.body)?;
    reading.goal(&clause.body)?;
    Ok(Read { steps: reading.steps, vars: reading.known.len(), guard })
}

/// Compiles the clause, and says how many registers it uses. `ins`: for each parameter whether it is `+`; `spent`: for each
/// step the arguments whose values it may take.
pub fn clause(c: &mut Compiler, read: &Read, ins: &[bool], spent: &[u8]) -> (ClauseCode, u32) {
    let Read { steps, vars, guard } = read;
    let params = ins.len();
    let test = test(c, steps, params);
    let homes = Homes::new(steps, ins, *vars);
    let slots = homes.slots;
    let regs = homes.free.iter().copied().max().unwrap_or(0);
    let kept: Vec<Op> =
        (0..params).filter_map(|v| Some(Op::Keep(v as u32, homes.slot[v]?))).filter(|_| slots > 0).collect();
    let mut writing = Writing { c, homes, chunk: 0, regs, built: HashMap::new() };
    let mut ops = kept;
    for (i, (step, spent)) in steps.iter().zip(spent).enumerate() {
        ops.extend(writing.step(step, *spent, i + 1 == steps.len()));
    }
    let regs = writing.regs;
    if !matches!(ops.last(), Some(Op::Last(_))) {
        ops.push(Op::Done);
    }
    let ground = steps.iter().rev().find_map(asked).map_or(0, |call| call.ground);
    early(c, &mut ops, ground);
    let at = c.push_ops(ops);
    (ClauseCode { at, slots, guard: *guard, test }, regs)
}

/// A clause that ends with a call and then an equation `x = c(…)`, as `app(xs, ys, zs) :- xs = cons(x, t) . app(t, ys, r) .
/// zs = cons(x, r)`, keeps a continuation for each call only to build a term when it comes back. If `x` is unbound and the
/// call cannot see it, the equation holds whenever the call has an answer, and may as well be made before: `x` occurs
/// neither in the `+` arguments, which are ground, nor among the variables that the call may bind, nor in the
/// term, whose variables are ground after the call. So the answers, their order and whether the search ends are the same.
/// The clause gets both forms, and [`Op::Early`] decides at each call. `ground`: which arguments of the last call are `+`.
fn early(c: &Compiler, ops: &mut Vec<Op>, ground: u64) {
    let [.., Op::Call(call), Op::Match { of, term, check: false, ground: true, .. }, Op::Done] =
        ops.as_slice()
    else {
        return;
    };
    // Which arguments are ground is known of the first 64.
    if call.args.len() > 64 {
        return;
    }
    let open =
        call.args.iter().enumerate().filter(|(i, a)| ground >> i & 1 == 0 && !matches!(a, Arg::Fresh(_)));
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
        // Its register may have been given to another variable, once it is in the slot.
        let given = |at: usize| {
            let Op::Keep(reg, _) = ops[at] else { return true };
            ops[at..before].iter().any(|op| puts_into(op, reg))
        };
        let keeps = keeps.filter(|at| !given(*at));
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

/// Whether the operation, which is no call, puts something into the register.
fn puts_into(op: &Op, reg: u32) -> bool {
    let to = Dst::Reg(reg);
    match op {
        Op::Move(dst, _) | Op::Compute(_, _, dst, _) | Op::Builtin(_, _, Some(dst)) => *dst == to,
        Op::Change(_, _, Some(dst), _) => *dst == to,
        Op::Take { parts, .. } | Op::Match { parts, .. } => parts.contains(&Part::First(to)),
        _ => false,
    }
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
    let clauses: Vec<ClauseCode> = c.clauses(from, to).to_vec();
    let all = c.push_list(from..to);
    let tests = c.clauses(from, to).iter().any(|clause| clause.test.is_some());
    let none = Entry {
        enter: 0,
        arity: 0,
        switch: NONE,
        by: 0,
        ctors: 0,
        rest: all,
        all,
        more: tests,
        alone: NOBODY,
    };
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
    // The clauses with a call come first: they are the ones that recur.
    let mut alone: Vec<(bool, Alone)> = Vec::new();
    for ctor in 0..ctors {
        let mut fits = (from..to).filter(|i| match guards[(*i - from) as usize] {
            Some((other, wants)) if other == at => wants == ctor,
            _ => true,
        });
        if let (Some(one), None) = (fits.next(), fits.next()) {
            let ClauseCode { at, slots, .. } = clauses[(one - from) as usize];
            alone.push((slots == 0, Alone { ctor, at, slots }));
        }
    }
    alone.sort_by_key(|(last, _)| *last);
    let mut few = NOBODY;
    few.iter_mut().zip(alone).for_each(|(to, (_, one))| *to = one);
    let rest = list(None);
    let by = (0..ctors).map(|ctor| list(Some(ctor))).collect();
    let by = c.push_by(by);
    let more = tests || guards.iter().flatten().any(|(other, _)| *other != at);
    Entry { switch: at, by, ctors, rest, more, alone: few, ..none }
}

/// The entry of a table, or of `member`.
pub fn rows() -> Entry {
    Entry { enter: 0, arity: 0, switch: ROWS, by: 0, ctors: 0, rest: 0, all: 0, more: false, alone: NOBODY }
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

/// The call at the beginning of a search: nothing is in a register.
pub fn query(callee: Callee, entry: u32, args: Box<[Arg]>, modes: &[Mode]) -> CallCode {
    let free = args.len() as u32;
    CallCode::new(callee, entry, args, in_mask(modes), |_| false, free).0
}

/// The call of a predicate or of `member` whose arguments are the cells of a frame made for them: how a
/// choice point and a search that pauses at a call keep them.
pub fn enter(callee: Callee, entry: u32, modes: &[Mode]) -> Op {
    let args = (0..modes.len() as u32).map(Arg::Slot).collect();
    Op::Last(query(callee, entry, args, modes))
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
        Op::Builtin(_, args, out) | Op::Change(_, args, out, _) => {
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

#[cfg(test)]
mod tests {
    use super::*;
    /// The search looks at an operation in every step: it fits a line of the cache.
    #[test]
    fn an_operation_is_small() {
        assert!(size_of::<Op>() <= 64, "{}", size_of::<Op>());
    }
}
