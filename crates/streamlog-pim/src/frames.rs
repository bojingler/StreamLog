//! Giving back the cells of a search while it runs.
//!
//! A clause that a search enters gets a frame of cells, and only backtracking gave frames back:
//! a search that never backtracks kept every frame until it ended, 800 MB for the reversal of
//! 4,000 elements, which needs less than one of them at any time. So a search whose store has
//! grown past a limit looks for the cells it can still reach, moves them together and gives the
//! others back ([`Search::run`](crate::engine::Search::run), `collect` in `engine.rs`). The limit
//! grows with what was reached, so the work stays in proportion to the cells allocated, and a
//! search that never passes it pays one comparison per turn.
//!
//! **What is reached.** The search reads its goal, its continuations and its choice points
//! ([`Reached::goal`]), each in its frame, and there only the slots that the rest of the goal
//! still reads: in `app([H | T], M, [H | U]) :- app(T, M, U)` the frame lives on for `H` and `U`,
//! which the result refers to, but its first parameter does not keep the list that was taken
//! apart. From these slots on, what the cells refer to. The bindings are followed as they are
//! now: backtracking only takes bindings back, so a choice point reaches no more after it than
//! before. The cells that existed when the search began (`floor`) are the task's: they stay
//! where they are, and those that the search has bound, which the trail names, are starting
//! points too (the answer hangs on them).
//!
//! **Where the cells go.** A term of the code is read in a frame, at the base plus its slots, so
//! the cells of one term must keep their distances, and those of one goal as well: from the
//! least slot to the greatest, every cell is *kept*, read or not. The kept cells move down, in
//! their order, until no gap is left; a new base is where the first slot went, less that slot.
//! It can lie below zero, or in another frame, and only the sum of base and slot means a cell:
//! a base is a number modulo 2³². (Two slots of a frame that no term and no goal reads together
//! may part, and nothing is left that could tell.)
//!
//! Since the order of the cells stays, a younger variable still points to an older one, a choice
//! point still parts the cells before it from those after it, and what is on the trail below
//! `trail_limit` stays below it.

use crate::code::{CGoal, CTerm, Code, GoalId, Slots, TermId};
use crate::store::{Cell, Met};

/// The cells a search can still reach, and where each of them goes.
pub struct Reached<'a> {
    code: &'a Code,
    cells: &'a [Cell],
    /// The size of the store when the search began: the cells below stay where they are.
    floor: u32,
    /// The cells from `floor` on that something reads, a bit for each.
    read: Vec<u64>,
    /// Those and the cells between them that keep their distances.
    kept: Vec<u64>,
    /// How many cells are kept before those of each word of `kept`.
    before: Vec<u32>,
    /// The cells that are read and whose content has not been followed yet.
    todo: Vec<u32>,
    /// The work stack of [`Reached::slots`], empty between calls.
    terms: Vec<TermId>,
    /// The goals and the terms looked at: many cells may refer to one term, in the same frame.
    goals: Met<(GoalId, u32)>,
    met: Met<(TermId, u32)>,
}

/// Where the cells of a search go: what is left of [`Reached`] when all is followed.
pub struct Places {
    floor: u32,
    read: Vec<u64>,
    kept: Vec<u64>,
    before: Vec<u32>,
}

impl<'a> Reached<'a> {
    pub fn new(code: &'a Code, cells: &'a [Cell], floor: u32) -> Reached<'a> {
        // One word more than the cells need, for the place of the end.
        let words = (cells.len() - floor as usize) / 64 + 1;
        let free = 1024 + 8 * cells.len();
        Reached {
            code,
            cells,
            floor,
            read: vec![0; words],
            kept: vec![0; words],
            before: Vec::new(),
            todo: Vec::new(),
            terms: Vec::new(),
            goals: Met::new(free),
            met: Met::new(free),
        }
    }

    /// Something reads this cell.
    #[inline]
    fn cell(&mut self, cell: u32) {
        let Some(i) = cell.checked_sub(self.floor) else { return };
        let (word, bit) = (i as usize / 64, 1 << (i % 64));
        if self.read[word] & bit == 0 {
            self.read[word] |= bit;
            self.kept[word] |= bit;
            if matches!(self.cells[cell as usize], Cell::Ref(_) | Cell::Code(..) | Cell::Ground(..)) {
                self.todo.push(cell);
            }
        }
    }

    /// The cells of these slots keep their distances.
    #[inline]
    fn keep(&mut self, slots: Slots, base: u32) {
        let Some(first) = base.wrapping_add(slots.first).checked_sub(self.floor) else { return };
        let last = first + (slots.last - slots.first);
        let (from, to) = (first as usize / 64, last as usize / 64);
        // From the first on, and up to the last.
        let (lower, upper) = (u64::MAX << (first % 64), u64::MAX >> (63 - last % 64));
        if from == to {
            self.kept[from] |= lower & upper;
        } else {
            self.kept[from] |= lower;
            self.kept[from + 1..to].fill(u64::MAX);
            self.kept[to] |= upper;
        }
    }

    /// Something reads this term of the code in the frame at `base`.
    fn term(&mut self, id: TermId, base: u32) {
        let slots = self.code.term_slots[id as usize];
        if !slots.is_empty() {
            self.keep(slots, base);
            self.slots(id, base);
        }
    }

    /// The slots of the term, whose cells keep their distances already.
    fn slots(&mut self, id: TermId, base: u32) {
        let code = self.code;
        let mut next = Some(id);
        while let Some(id) = next.take().or_else(|| self.terms.pop()) {
            match code.term(id) {
                CTerm::Slot(slot) => self.cell(base.wrapping_add(*slot)),
                CTerm::Ctor(_, args) => {
                    if self.met.again(|| (id, base)) {
                        continue;
                    }
                    for a in args {
                        match code.term(*a) {
                            CTerm::Slot(slot) => self.cell(base.wrapping_add(*slot)),
                            CTerm::Ctor(..) => self.terms.push(*a),
                            CTerm::Ground(_) | CTerm::Closed(..) => {}
                        }
                    }
                }
                CTerm::Ground(_) | CTerm::Closed(..) => {}
            }
        }
    }

    /// Something reads the goal, and what follows it in its body, in the frame at `base`.
    pub fn goal(&mut self, mut goal: GoalId, base: u32) {
        let code = self.code;
        let slots = code.goal_slots[goal as usize];
        if slots.is_empty() {
            return;
        }
        // Every term of the goal lies within its slots.
        self.keep(slots, base);
        loop {
            let g = code.goal(goal);
            if matches!(g, CGoal::True | CGoal::Answered) || self.goals.again(|| (goal, base)) {
                return;
            }
            goal = match g {
                CGoal::True | CGoal::Answered => return,
                CGoal::Unify(a, b, next, _) => {
                    self.slots(*a, base);
                    self.slots(*b, base);
                    *next
                }
                CGoal::Call(_, args, next) | CGoal::Builtin(_, args, next) => {
                    args.iter().for_each(|a| self.slots(*a, base));
                    *next
                }
                // The atom is one call, which nothing follows.
                CGoal::Not(atom, next) => {
                    self.goal(*atom, base);
                    *next
                }
                // The tuple is read at every answer. (Its slots stand in the atom as well.)
                CGoal::Agg(ix, next) => {
                    let agg = &code.aggs[*ix as usize];
                    self.slots(agg.dest, base);
                    agg.tuple.iter().for_each(|slot| self.cell(base.wrapping_add(*slot)));
                    self.goal(agg.atom, base);
                    *next
                }
            };
        }
    }

    /// The content of this cell is read, wherever the cell lies.
    pub fn content(&mut self, cell: u32) {
        match self.cells[cell as usize] {
            Cell::Ref(to) => self.cell(to),
            Cell::Code(id, base) | Cell::Ground(id, base) => self.term(id, base),
            Cell::Unbound | Cell::Int(_) | Cell::Val(_) | Cell::Cap(_) => {}
        }
    }

    /// Follows what has been reached to its end, and gives every kept cell its place.
    pub fn places(mut self) -> Places {
        while let Some(cell) = self.todo.pop() {
            self.content(cell);
        }
        let mut kept = 0;
        self.before.reserve_exact(self.kept.len());
        for word in &self.kept {
            self.before.push(kept);
            kept += word.count_ones();
        }
        Places { floor: self.floor, read: self.read, kept: self.kept, before: self.before }
    }
}

impl Places {
    /// Where this cell goes. For a cell that is given back, and for the end of the store: where
    /// the first kept cell after it goes.
    pub fn of(&self, cell: u32) -> u32 {
        let Some(i) = cell.checked_sub(self.floor) else { return cell };
        let (word, below) = (i as usize / 64, (1 << (i % 64)) - 1);
        self.floor + self.before[word] + (self.kept[word] & below).count_ones()
    }

    /// Whether something reads this cell, or it is the task's.
    pub fn is_read(&self, cell: u32) -> bool {
        match cell.checked_sub(self.floor) {
            Some(i) => self.read[i as usize / 64] >> (i % 64) & 1 == 1,
            None => true,
        }
    }

    /// The base of a frame whose slots `slots` are read at `base`.
    pub fn base(&self, slots: Slots, base: u32) -> u32 {
        // Without a slot the base means nothing.
        if slots.is_empty() { 0 } else { self.of(base.wrapping_add(slots.first)).wrapping_sub(slots.first) }
    }

    /// The content of a cell, with the cells it refers to where they go.
    pub fn moved(&self, code: &Code, content: Cell) -> Cell {
        let base = |id: TermId, base| self.base(code.term_slots[id as usize], base);
        match content {
            Cell::Ref(to) => Cell::Ref(self.of(to)),
            Cell::Code(id, b) => Cell::Code(id, base(id, b)),
            Cell::Ground(id, b) => Cell::Ground(id, base(id, b)),
            Cell::Unbound | Cell::Int(_) | Cell::Val(_) | Cell::Cap(_) => content,
        }
    }

    /// Moves the kept cells to their places and gives the others back.
    pub fn slide(&self, code: &Code, cells: &mut Vec<Cell>) {
        let mut to = self.floor as usize;
        for (word, (kept, read)) in self.kept.iter().zip(&self.read).enumerate() {
            let mut kept = *kept;
            while kept != 0 {
                let bit = kept.trailing_zeros();
                kept &= kept - 1;
                let from = self.floor as usize + 64 * word + bit as usize;
                let content = std::mem::replace(&mut cells[from], Cell::Unbound);
                // What nothing reads lets go of what it holds.
                cells[to] = if read >> bit & 1 == 1 { self.moved(code, content) } else { Cell::Unbound };
                to += 1;
            }
        }
        cells.truncate(to);
    }
}
