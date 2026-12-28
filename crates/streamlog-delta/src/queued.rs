//! A GPU whose work is waited for only where something is read back, and whose buffers are used
//! again ([`Queued`]).
//!
//! A round of an evaluation is a chain of some twenty primitives. To wait for each of them costs more than
//! many of them take: about a tenth of a millisecond and more on an Apple GPU. So [`Launcher::run`] of a GPU only
//! starts its kernels, which run one after another in the order they were started, and what waits is
//! reading: a number that the host needs to go on, or a result.
//!
//! **Failure.** A kernel that fails then fails after `run` has come back, and whoever reads next may have nothing to do
//! with it: several evaluations and batches share a device. So every run has a number, a
//! buffer has the number of the last run that wrote to it, and after a failure none of the runs that were
//! under way counts as done. Their buffers are refused from then on, by whoever reads them and by whatever run is
//! to read them, with the error of the device. A result that stays on the device is asked for with
//! [`Launcher::finished`] before it counts as computed. So a failure is reported to everyone it concerns, and
//! perhaps to some it does not: they compute again without the device, which is slower and as right.
//!
//! **Memory.** New buffers cost time as well: the driver takes some hundred microseconds
//! for a large one, and a new one has pages that no kernel has touched yet. A buffer that is dropped goes on a shelf
//! ([`crate::shelf`]). It may be written again before the kernels that still read it are done, because
//! whatever writes it is started after them. The host never writes into such a buffer: what it uploads goes to new memory.

use crate::device::Res;
use crate::parallel::{Launch, Launcher};
use crate::shelf::{BEYOND, Shelf, rounded};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Mutex, MutexGuard, PoisonError};

/// The launcher of a GPU, used as the module says. Clones share it.
pub struct Queued<L: Launcher>(Arc<Inner<L>>);

impl<L: Launcher> Clone for Queued<L> {
    fn clone(&self) -> Self {
        Queued(self.0.clone())
    }
}

struct Inner<L: Launcher> {
    on: L,
    /// What the shelf may hold ([`Shelf::new_memory`]).
    beyond: usize,
    line: Mutex<Line>,
    shelf: Arc<Mutex<Shelf<L::Buffer>>>,
}

/// The runs of the launcher, numbered from 1.
#[derive(Default)]
struct Line {
    /// How many were started, and how many of them were waited for.
    started: u64,
    done: u64,
    /// The first and the last of the runs that were under way when one failed, and its error.
    failed: Vec<(u64, u64, String)>,
}

impl Line {
    fn fail(&mut self, first: u64, last: u64, why: String) {
        match self.failed.last_mut() {
            // A device that is lost fails again and again, for the same reason.
            Some((_, end, _)) if *end + 1 == first => *end = last,
            _ => self.failed.push((first, last, why)),
        }
    }

    /// Whether what the run of that number wrote may be read.
    fn sound(&self, written: u64) -> Res<()> {
        match self.failed.iter().find(|(first, last, _)| (*first..=*last).contains(&written)) {
            Some((_, _, why)) => Err(why.clone()),
            None => Ok(()),
        }
    }
}

/// A buffer whose memory goes on the shelf.
pub struct Lent<B> {
    /// `None` only while it is dropped.
    buffer: Option<B>,
    /// The elements that were asked for, and their bytes; those of its memory.
    len: usize,
    asked: usize,
    bytes: usize,
    /// The number of the last run that writes to it; 0 if there is none.
    written: AtomicU64,
    shelf: Arc<Mutex<Shelf<B>>>,
}

impl<B> Lent<B> {
    fn there(&self) -> &B {
        self.buffer.as_ref().expect("a buffer in use")
    }

    fn written(&self) -> u64 {
        self.written.load(Ordering::Relaxed)
    }
}

impl<B> Drop for Lent<B> {
    fn drop(&mut self) {
        if let Some(buffer) = self.buffer.take() {
            locked(&self.shelf).give(self.bytes, buffer, self.asked);
        }
    }
}

fn locked<T>(mutex: &Mutex<T>) -> MutexGuard<'_, T> {
    mutex.lock().unwrap_or_else(PoisonError::into_inner)
}

impl<L: Launcher> Queued<L> {
    /// Fewer elements get memory for so many, so that small buffers fit each other.
    const LEAST: usize = 64;
    /// From so many bytes on, new memory is taken only after looking whether there is room for it.
    const LARGE: usize = 1 << 20;

    pub fn new(on: L) -> Queued<L> {
        // Only a device that shares the memory of the machine says what is left of it.
        let beyond = if on.room().is_some() { BEYOND } else { 1 };
        Queued(Arc::new(Inner { on, beyond, line: Mutex::default(), shelf: Arc::default() }))
    }

    /// The launcher itself.
    pub fn launcher(&self) -> &L {
        &self.0.on
    }

    /// The bytes that lie on the shelf.
    pub fn spare(&self) -> usize {
        locked(&self.0.shelf).spare
    }

    /// Waits for what was started.
    fn wait(&self, line: &mut Line) {
        if line.done < line.started {
            if let Err(why) = self.0.on.finish() {
                line.fail(line.done + 1, line.started, why);
            }
            line.done = line.started;
        }
    }

    /// The lock, once everything that was started is done, if the buffer may be read.
    fn read(&self, buffer: &Lent<L::Buffer>) -> Res<MutexGuard<'_, Line>> {
        let mut line = locked(&self.0.line);
        self.wait(&mut line);
        line.sound(buffer.written())?;
        Ok(line)
    }

    /// Gives everything on the shelf back to the device, whose kernels no longer use it.
    fn clear(&self) {
        let given = locked(&self.0.shelf).above(0);
        if !given.is_empty() {
            self.wait(&mut locked(&self.0.line));
        }
    }

    fn lent(&self, buffer: L::Buffer, len: usize, asked: usize, bytes: usize) -> Lent<L::Buffer> {
        let written = AtomicU64::new(0);
        Lent { buffer: Some(buffer), len, asked, bytes, written, shelf: self.0.shelf.clone() }
    }

    /// New memory of the device for a buffer that asked for it, or for as much as it needs if there is no more.
    fn new_memory(&self, len: usize, asked: usize) -> Res<Lent<L::Buffer>> {
        let size = rounded(len.max(Self::LEAST));
        let given = locked(&self.0.shelf).new_memory(4 * size, self.0.beyond);
        drop(given);
        if 4 * size >= Self::LARGE && self.0.on.room().is_some_and(|room| room < 4 * size) {
            self.clear();
        }
        if let Ok(buffer) = self.0.on.alloc(size) {
            return Ok(self.lent(buffer, len, asked, 4 * size));
        }
        self.clear();
        locked(&self.0.shelf).left(4 * size, asked);
        let buffer = self.0.on.alloc(len)?;
        let bytes = 4 * len.max(1);
        let mut shelf = locked(&self.0.shelf);
        (shelf.asked, shelf.lent) = (shelf.asked + asked, shelf.lent + bytes);
        drop(shelf);
        Ok(self.lent(buffer, len, asked, bytes))
    }
}

impl<L: Launcher> Launcher for Queued<L> {
    type Buffer = Lent<L::Buffer>;

    fn name(&self) -> &str {
        self.0.on.name()
    }

    /// What lies on the shelf is taken first, or given back.
    fn room(&self) -> Option<usize> {
        self.0.on.room().map(|room| room + locked(&self.0.shelf).spare)
    }

    fn alloc(&self, len: usize) -> Res<Self::Buffer> {
        let asked = len.max(Self::LEAST).checked_mul(4).ok_or("a buffer that large has no size")?;
        let found = locked(&self.0.shelf).ask(asked, |_| true);
        match found {
            Some((bytes, buffer)) => Ok(self.lent(buffer, len, asked, bytes)),
            None => self.new_memory(len, asked),
        }
    }

    fn upload(&self, data: &[u32]) -> Res<Self::Buffer> {
        let buffer = self.0.on.upload(data)?;
        let bytes = 4 * data.len().max(1);
        let mut shelf = locked(&self.0.shelf);
        shelf.asked += bytes;
        shelf.most = shelf.most.max(shelf.asked);
        shelf.lent += bytes;
        drop(shelf);
        Ok(self.lent(buffer, data.len(), bytes, bytes))
    }

    fn download(&self, buffer: &Self::Buffer, len: usize) -> Res<Vec<u32>> {
        if len > buffer.len {
            return Err(format!("download: {len} of {} elements", buffer.len));
        }
        let _line = self.read(buffer)?;
        self.0.on.download(buffer.there(), len)
    }

    fn peek(&self, buffer: &Self::Buffer, index: usize) -> Res<u32> {
        if index >= buffer.len {
            return Err(format!("peek: element {index} of {}", buffer.len));
        }
        let _line = self.read(buffer)?;
        self.0.on.peek(buffer.there(), index)
    }

    fn run(&self, launches: &[Launch<'_, Self::Buffer>]) -> Res<()> {
        let mut line = locked(&self.0.line);
        // A buffer that is written in parts is as sound as each of them.
        for buffer in launches.iter().flat_map(|l| l.inputs.iter().chain(&l.outputs)) {
            line.sound(buffer.written())?;
        }
        line.started += 1;
        let number = line.started;
        for buffer in launches.iter().flat_map(|l| &l.outputs) {
            buffer.written.store(number, Ordering::Relaxed);
        }
        let on: Vec<_> = launches
            .iter()
            .map(|l| Launch {
                kernel: l.kernel,
                n: l.n,
                parameters: l.parameters.clone(),
                inputs: l.inputs.iter().map(|b| b.there()).collect(),
                outputs: l.outputs.iter().map(|b| b.there()).collect(),
            })
            .collect();
        self.0.on.run(&on).inspect_err(|why| line.fail(number, number, why.clone()))
    }

    fn finish(&self) -> Res<()> {
        let mut line = locked(&self.0.line);
        let first = line.done + 1;
        self.wait(&mut line);
        (first..=line.done).try_for_each(|number| line.sound(number))
    }

    fn finished(&self, buffer: &Self::Buffer) -> Res<()> {
        self.read(buffer).map(drop)
    }

    fn rest(&self) {
        let given = locked(&self.0.shelf).rest();
        drop(given);
    }
}
