//! The table of futures and channels, by number.
//!
//! Every task makes and looks up resources all the time, so there is no lock for the table as a
//! whole: each slot has its own, and the slots lie in segments, each twice as long as the one
//! before, that are made when a number first falls into them and never move. A slot is empty once
//! its resource is collected (`crate::collect`), and its number is given to a later one. A
//! collection hands the free numbers out among the workers; one that has none left takes from the
//! others before it takes a new number. So a number is never above the largest live count by
//! more than the workers that take one at the same time, and the table does not grow over a
//! long run.

use crate::lanes;
use crate::rt::{Resource, lock};
use crate::sync::{AtomicU64, Latch, Ordering, RwLock};
use std::sync::{OnceLock, PoisonError};

/// The binary logarithm of the length of the first segment.
const FIRST: u32 = if cfg!(loom) { 2 } else { 8 };

type Segment = Box<[RwLock<Option<Resource>>]>;

pub struct Table {
    segments: [OnceLock<Segment>; (32 - FIRST) as usize],
    /// The numbers given so far, those of empty slots included.
    given: AtomicU64,
    /// The resources in the table.
    live: AtomicU64,
    /// When the live count reaches this, a collection is wanted.
    collect_at: AtomicU64,
    /// The numbers of the empty slots, in one list for each worker.
    free: Vec<Latch<Vec<u32>>>,
    /// How many there are in all lists.
    spare: AtomicU64,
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
    pub fn new(workers: usize, collect_at: usize) -> Table {
        Table {
            segments: std::array::from_fn(|_| OnceLock::new()),
            given: AtomicU64::new(0),
            live: AtomicU64::new(0),
            collect_at: AtomicU64::new(collect_at as u64),
            free: (0..workers.max(1)).map(|_| Latch::new(Vec::new())).collect(),
            spare: AtomicU64::new(0),
            collections: AtomicU64::new(0),
            freed: AtomicU64::new(0),
            aborted: AtomicU64::new(0),
        }
    }

    fn slot(&self, id: u32) -> Option<&RwLock<Option<Resource>>> {
        let (segment, at) = place(id);
        self.segments.get(segment)?.get()?.get(at)
    }

    /// A free number: of the worker's own list, of another one, or a new one.
    fn number(&self) -> u32 {
        if self.spare.load(Ordering::SeqCst) > 0 {
            let me = lanes::mine().unwrap_or(0);
            for k in 0..self.free.len() {
                if let Some(id) = lock(&self.free[(me + k) % self.free.len()]).pop() {
                    self.spare.fetch_sub(1, Ordering::SeqCst);
                    return id;
                }
            }
        }
        // The last segment ends with the number 2^32 - 1 - 2^FIRST.
        let id = u32::try_from(self.given.fetch_add(1, Ordering::SeqCst)).ok();
        let id = id.filter(|&id| place(id).0 < self.segments.len());
        id.expect("fewer than 2^32 futures and channels are live at one time")
    }

    /// Enters the resource that `make` makes of its number. The number, and whether it is time for
    /// a collection.
    pub fn enter(&self, make: impl FnOnce(u32) -> Resource) -> (u32, bool) {
        let id = self.number();
        let (segment, at) = place(id);
        let slots = self.segments[segment]
            .get_or_init(|| (0..1usize << (segment as u32 + FIRST)).map(|_| RwLock::new(None)).collect());
        *slots[at].write().unwrap_or_else(PoisonError::into_inner) = Some(make(id));
        let live = self.live.fetch_add(1, Ordering::SeqCst) + 1;
        (id, live >= self.collect_at.load(Ordering::SeqCst))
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
        [&self.live, &self.given, &self.collections, &self.freed].map(|n| n.load(Ordering::SeqCst))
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
        // Neighbouring numbers to the same worker, so that workers seldom write to one cache line.
        for (list, ids) in self.free.iter().zip(freed.chunks(freed.len().div_ceil(self.free.len()).max(1))) {
            lock(list).extend(ids.iter().rev());
        }
        let n = freed.len() as u64;
        self.spare.fetch_add(n, Ordering::SeqCst);
        let live = self.live.fetch_sub(n, Ordering::SeqCst) - n;
        self.collections.fetch_add(1, Ordering::SeqCst);
        self.freed.fetch_add(n, Ordering::SeqCst);
        self.collect_at.store(next(live), Ordering::SeqCst);
        freed
    }

    /// A collection was given up: the next one after `more` new resources.
    pub fn put_off(&self, more: usize) {
        let live = self.live.load(Ordering::SeqCst);
        self.collect_at.store(live.saturating_add(more as u64), Ordering::SeqCst);
        self.aborted.fetch_add(1, Ordering::SeqCst);
    }
}

#[cfg(all(test, not(loom)))]
mod tests {
    use super::*;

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
}
