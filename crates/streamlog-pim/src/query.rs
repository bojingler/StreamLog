//! The answers of a query asked of a program, one at a time (`streamlog query`;
//! docs/reference/queries.md, *Queries*).
//!
//! The program comes from `streamlog_syntax::load_query`: its initial process is
//! `(∃x₁:τ₁) … (∃xₙ:τₙ) once q(x₁, …, xₙ) . 0`. The query `q(x₁, …, xₙ)` is searched by the
//! pure engine in one store, as a task searches the query of `once`, but each answer is read
//! out and the search goes on to the next one instead of committing. The answers come in the
//! order of the reference traversal (Lemma 6), and the search diverges where it diverges.

use crate::code::{CProc, Code, GoalId};
use crate::engine::{Found, Search};
use crate::store::{Cell, Store};
use std::sync::Arc;
use streamlog_core::Term;

/// What [`Answers::next`] found.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Next {
    /// The values of the variables of the query in the next answer, in their order.
    Answer(Vec<Term>),
    /// There is no further answer.
    Exhausted,
    /// The steps given ran out before an answer was found; call again to go on.
    Paused,
}

/// A query in progress.
pub struct Answers {
    code: Arc<Code>,
    store: Store,
    search: Option<Search>,
    vars: u32,
    steps: u64,
}

impl Answers {
    /// The search of the query that the initial process of `code` asks. `Err` if the
    /// initial process is not of the form that `load_query` gives.
    pub fn new(code: Arc<Code>) -> Result<Answers, String> {
        Answers::collecting(code, crate::Config::default().collect)
    }

    /// The same, giving back what the search cannot reach as [`Config::collect`](crate::Config::collect)
    /// says.
    pub fn collecting(code: Arc<Code>, collect: Option<usize>) -> Result<Answers, String> {
        let mut node = code.main;
        let mut vars = 0;
        let goal: GoalId = loop {
            match code.node(node) {
                CProc::Exists(next) => {
                    vars += 1;
                    node = *next;
                }
                CProc::Once(goal, _) => break *goal,
                _ => {
                    return Err(
                        "the initial process does not ask a query (streamlog_syntax::load_query)".into()
                    );
                }
            }
        };
        let mut store = Store::default();
        // The variables of the query are the first slots of the initial process.
        store.alloc(code.main_slots);
        let search = Search::start(&code, &mut store, goal, 0, collect);
        Ok(Answers { code, store, search: Some(search), vars, steps: 0 })
    }

    /// Searches for the next answer for at most `steps` steps of the engine.
    pub fn next(&mut self, steps: u32) -> Next {
        let Some(search) = self.search.as_mut() else { return Next::Exhausted };
        let mut budget = steps;
        let found = search.run(&self.code, &mut self.store, &mut budget);
        self.steps += u64::from(steps - budget);
        match found {
            Found::Answer => Next::Answer(
                (0..self.vars)
                    .map(|cell| {
                        // An answer of a well-moded query is ground (§2.4).
                        self.store.resolve(&self.code, Cell::to(cell)).expect("a ground answer")
                    })
                    .collect(),
            ),
            Found::Exhausted => {
                if let Some(search) = self.search.take() {
                    search.finish(&mut self.store);
                }
                Next::Exhausted
            }
            Found::Paused => Next::Paused,
        }
    }

    /// Whether the search may have a further answer: after an answer, `false` if no choice
    /// point is left, so that the next call would find the search exhausted.
    pub fn more(&self) -> bool {
        self.search.as_ref().is_some_and(Search::has_alternatives)
    }

    /// How much the search holds now: its cells, trail entries, continuations and choice points.
    pub fn size(&self) -> usize {
        self.search.as_ref().map_or(0, |search| search.size(&self.store))
    }

    /// The steps of the engine taken so far.
    pub fn steps(&self) -> u64 {
        self.steps
    }
}
