//! The path by which a task came to exist, as the runtime carries it.
//!
//! The reference machine names a task by the whole path ([`TaskId`]), a copy for each task.
//! A task that spawns its successor and ends, over and over, would copy a path that is one step
//! longer each time. Here a task shares the path of the one that made it, and counts how
//! often the same step was taken last instead of listing it, so a new task costs the same at
//! any depth, and that chain takes no more memory the longer it runs. The name is written out
//! ([`Path::id`]) for a report and in a recorded run.

use std::sync::Arc;
use streamlog_core::TaskId;

/// A path: the one before its last run of equal steps, and that run.
#[derive(Clone, Debug, Default)]
pub struct Path {
    before: Option<Arc<Path>>,
    step: u32,
    /// How often `step` was taken; 0 for the initial task only.
    times: u32,
}

impl Path {
    /// The path of the initial task.
    pub fn root() -> Path {
        Path::default()
    }

    fn child(&self, step: u32) -> Path {
        if self.times > 0 && self.step == step && self.times < u32::MAX {
            return Path { before: self.before.clone(), step, times: self.times + 1 };
        }
        let before = (self.times > 0).then(|| Arc::new(self.clone()));
        Path { before, step, times: 1 }
    }

    /// The two components of R-PAR.
    pub fn split(&self) -> (Path, Path) {
        (self.child(TaskId::LEFT), self.child(TaskId::RIGHT))
    }

    /// The `k`-th task (from 0) that this one spawns.
    pub fn spawned(&self, k: u32) -> Path {
        self.child(TaskId::spawn(k))
    }

    /// The name the reference machine gives the task.
    pub fn id(&self) -> TaskId {
        let mut runs = Vec::new();
        let mut at = Some(self);
        while let Some(path) = at {
            runs.push((path.step, path.times as usize));
            at = path.before.as_deref();
        }
        runs.iter().rev().flat_map(|(step, times)| std::iter::repeat_n(*step, *times)).collect()
    }
}

/// One after the other, since a long path would overflow the stack if each part dropped the
/// one before it.
impl Drop for Path {
    fn drop(&mut self) {
        let mut before = self.before.take();
        while let Some(mut path) = before.and_then(Arc::into_inner) {
            before = path.before.take();
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The path and the reference machine's name, taken step by step together.
    #[test]
    fn a_path_is_written_out_as_the_name_of_the_reference_machine() {
        let steps = [0, 1, 1, 2, 2, 2, 3, 2, 0, 0, 5, 5, 5, 5, 1];
        let (mut path, mut id) = (Path::root(), TaskId::root());
        assert_eq!(path.id(), id);
        for step in steps {
            (path, id) = match step {
                0 => (path.split().0, id.left()),
                1 => (path.split().1, id.right()),
                k => (path.spawned(k - 2), id.spawned(k - 2)),
            };
            assert_eq!(path.id(), id);
        }
        assert_eq!(id.to_string(), "0.L.R.R.s0.s0.s0.s1.s0.L.L.s3.s3.s3.s3.R");
    }

    /// Equal steps take no memory, and a path of a million different ones is dropped without
    /// a deep recursion.
    #[test]
    fn a_long_path_is_shared_and_dropped() {
        let mut same = Path::root();
        for _ in 0..1_000_000 {
            same = same.spawned(0);
        }
        assert!(same.before.is_none() && same.times == 1_000_000);
        let mut different = Path::root();
        for i in 0..1_000_000 {
            different = different.spawned(i % 2);
        }
        let sibling = different.spawned(7);
        drop(different);
        assert_eq!(sibling.id().to_string().len(), 1 + 3 * 1_000_001);
    }
}
