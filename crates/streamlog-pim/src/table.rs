//! The table of futures and channels, by number.
//!
//! Every task makes and looks up resources all the time, so there is no lock for the table as a
//! whole: each slot has its own, and the slots lie in segments, each twice as long as the one
//! before, that are made when a number first falls into them and never move. A slot is empty once
//! its resource is collected (`crate::collect`), and its number is given to a later one. A worker
//! takes free numbers, or new ones if there are none, for a block of neighbouring slots at a
//! time. So workers seldom write to one cache line, be it a slot's or a count's, and yet a
//! number is never above the largest live count by more than a block for each worker: the table
//! does not grow over a long run.

use crate::lanes;
use crate::rt::{Resource, lock};
use crate::sync::{Apart, AtomicU64, Latch, Ordering, RwLock};
use std::sync::{OnceLock, PoisonError};

/// The binary logarithm of the length of the first segment.
const FIRST: u32 = if cfg!(loom) { 2 } else { 8 };

/// The most numbers a worker takes at a time. (One under loom.)
const BLOCK: usize = if cfg!(loom) { 1 } else { 64 };

type Segment = Box<[RwLock<Option<Resource>>]>;

pub struct Table {
    segments: [OnceLock<Segment>; (32 - FIRST) as usize],
    /// How many numbers a worker takes at a time: fewer if collections are to be frequent, since
    /// it is with a block that a worker sees that one is due.
    block: usize,
    /// The numbers each worker has taken and not used yet, the next one last.
    stock: Vec<Apart<Latch<Vec<u32>>>>,
    /// The numbers given to the workers so far, those of empty slots included.
    given: Apart<AtomicU64>,
    /// The numbers of the slots that a collection emptied, the smallest last.
    free: Apart<Latch<Vec<u32>>>,
    /// How many there are: written under the lock, read without it.
    spare: AtomicU64,
    /// When so many numbers are taken and not free, a collection is wanted.
    collect_at: AtomicU64,
    /// The collections made, the resources they freed, and the collections given up
    /// because a task was between two places.
    collections: AtomicU64,
    freed: AtomicU64,
    aborted: AtomicU64,
}

/// The segment and the place in it of the slot `id`.
fn place(id: u32) -> (usize, usize) {
    let n = u64::from(id) + (1 << FIRST);
    let k = n.ilog2();
    ((k - FIRST) as usize, (n - (1 << k)) as usize)
}

impl Table {
    /// For so many workers. The numbers come one by one if they are to be `in_order`.
    pub fn new(workers: usize, collect_at: usize, in_order: bool) -> Table {
        Table {
            segments: std::array::from_fn(|_| OnceLock::new()),
            block: if in_order { 1 } else { (collect_at / 1024).clamp(1, BLOCK) },
            stock: (0..workers.max(1)).map(|_| Apart(Latch::new(Vec::new()))).collect(),
            given: Apart(AtomicU64::new(0)),
            free: Apart(Latch::new(Vec::new())),
            spare: AtomicU64::new(0),
            collect_at: AtomicU64::new(collect_at as u64),
            collections: AtomicU64::new(0),
            freed: AtomicU64::new(0),
            aborted: AtomicU64::new(0),
        }
    }

    fn slot(&self, id: u32) -> Option<&RwLock<Option<Resource>>> {
        let (segment, at) = place(id);
        self.segments.get(segment)?.get()?.get(at)
    }

    /// A number for a new resource, and whether it is time for a collection.
    fn number(&self) -> (u32, bool) {
        // The threads that are no workers (the one that starts the run, for example) share the
        // first worker's.
        let mut stock = lock(&self.stock[lanes::mine().unwrap_or(0)]);
        if let Some(id) = stock.pop() {
            return (id, false);
        }
        if self.spare.load(Ordering::SeqCst) > 0 {
            let mut free = lock(&self.free);
            let rest = free.len().saturating_sub(self.block);
            stock.extend(free.drain(rest..));
            self.spare.store(free.len() as u64, Ordering::SeqCst);
        }
        if stock.is_empty() {
            let first = self.given.fetch_add(self.block as u64, Ordering::SeqCst);
            // The last segment ends with the number 2^32 - 1 - 2^FIRST.
            let ids = (first..first + self.block as u64).rev().map(|id| {
                let id = u32::try_from(id).ok().filter(|&id| place(id).0 < self.segments.len());
                id.expect("fewer than 2^32 futures and channels are live at one time")
            });
            stock.extend(ids);
        }
        let id = stock.pop().expect("a block has at least one number");
        (id, self.taken() >= self.collect_at.load(Ordering::SeqCst))
    }

    /// The numbers that the workers have taken and no collection has freed since.
    fn taken(&self) -> u64 {
        self.given.load(Ordering::SeqCst).saturating_sub(self.spare.load(Ordering::SeqCst))
    }

    /// Enters the resource that `make` makes of its number. The number, and whether it is time for
    /// a collection.
    pub fn enter(&self, make: impl FnOnce(u32) -> Resource) -> (u32, bool) {
        let (id, due) = self.number();
        let (segment, at) = place(id);
        let slots = self.segments[segment]
            .get_or_init(|| (0..1usize << (segment as u32 + FIRST)).map(|_| RwLock::new(None)).collect());
        *slots[at].write().unwrap_or_else(PoisonError::into_inner) = Some(make(id));
        (id, due)
    }

    pub fn get(&self, id: u32) -> Option<Resource> {
        self.slot(id)?.read().unwrap_or_else(PoisonError::into_inner).clone()
    }

    /// The number of slots.
    pub fn len(&self) -> usize {
        self.given.load(Ordering::SeqCst) as usize
    }

    /// The resources in the order of their numbers.
    pub fn iter(&self) -> impl Iterator<Item = Resource> {
        (0..self.len() as u32).filter_map(|id| self.get(id))
    }

    /// The live resources, the number of slots, the collections made and the resources they
    /// freed.
    pub fn counts(&self) -> [u64; 4] {
        let stock: usize = self.stock.iter().map(|stock| lock(stock).len()).sum();
        let [given, collections, freed] =
            [&*self.given, &self.collections, &self.freed].map(|n| n.load(Ordering::SeqCst));
        [self.taken().saturating_sub(stock as u64), given, collections, freed]
    }

    /// Empties the slots for which `keep` is false, and returns their numbers. While no worker is
    /// in a turn.
    pub fn sweep(&self, keep: impl Fn(u32) -> bool, next: impl Fn(u64) -> u64) -> Vec<u32> {
        let mut freed = Vec::new();
        for id in (0..self.len() as u32).filter(|&id| !keep(id)) {
            let Some(slot) = self.slot(id) else { continue };
            if slot.write().unwrap_or_else(PoisonError::into_inner).take().is_some() {
                freed.push(id);
            }
        }
        {
            let mut free = lock(&self.free);
            free.extend(freed.iter().rev());
            self.spare.store(free.len() as u64, Ordering::SeqCst);
        }
        self.collections.fetch_add(1, Ordering::SeqCst);
        self.freed.fetch_add(freed.len() as u64, Ordering::SeqCst);
        self.collect_at.store(next(self.taken()), Ordering::SeqCst);
        freed
    }

    /// A collection was given up: the next one after `more` new resources.
    pub fn put_off(&self, more: usize) {
        self.collect_at.store(self.taken().saturating_add(more as u64), Ordering::SeqCst);
        self.aborted.fetch_add(1, Ordering::SeqCst);
    }
}

#[cfg(all(test, not(loom)))]
mod tests {
    use super::*;
    use crate::rt::{Fut, FutInner};
    use std::sync::Arc;
    use streamlog_core::{FutState, Symbol};

    #[test]
    fn every_number_has_a_place_of_its_own() {
        let mut last = (0, 0);
        for id in 1..100_000 {
            let (segment, at) = place(id);
            let next = if last.1 + 1 == 1 << (last.0 as u32 + FIRST) {
                (last.0 + 1, 0)
            } else {
                (last.0, last.1 + 1)
            };
            assert_eq!((segment, at), next, "{id}");
            last = next;
        }
        assert_eq!(place(u32::MAX - (1 << FIRST)).0, (31 - FIRST) as usize);
        assert_eq!(place(u32::MAX).0, (32 - FIRST) as usize);
    }

    /// Numbers in a worker's stock are taken from the table, but no resource has them yet.
    #[test]
    fn a_number_in_stock_is_not_a_live_resource() {
        let fut = |id| {
            let inner = Latch::new(FutInner { state: FutState::None, waiters: Vec::new() });
            Resource::Fut(Arc::new(Fut { id, base: Symbol::from("f"), inner }))
        };
        for (in_order, block) in [(true, 1), (false, BLOCK as u64)] {
            let table = Table::new(4, 1 << 20, in_order);
            let ids: Vec<u32> = (0..3).map(|_| table.enter(fut).0).collect();
            assert_eq!(ids, [0, 1, 2]);
            assert_eq!(table.counts(), [3, 3u64.next_multiple_of(block), 0, 0]);
            assert_eq!(table.sweep(|id| id == 1, |live| 2 * live), [0, 2]);
            assert_eq!(table.counts(), [1, 3u64.next_multiple_of(block), 1, 2]);
        }
    }
}
