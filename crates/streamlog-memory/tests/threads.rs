//! Threads that come and go leave nothing behind in the count. Each thread adds its own
//! count to the total only every 64 KiB; what a thread has not yet added when it ends must
//! reach the total then. Before 2026-12-20 it was lost: a device that started some 1,500
//! threads a round (`ane`, whose conversions ran on scoped threads) made the total grow by
//! about 290 KB a round with nothing allocated, until its run stopped at its limit.

use streamlog_memory::{Counting, in_use};

#[global_allocator]
static MEMORY: Counting = Counting;

#[test]
fn threads_that_end_leave_nothing_in_the_count() {
    // Whatever the first threads set up once is counted before the measure begins.
    std::thread::scope(|s| {
        s.spawn(|| drop(vec![0u8; 16]));
    });
    let before = in_use() as isize;
    for _ in 0..20_000 {
        // The parent allocates, the thread frees: the thread's own count ends below zero,
        // short of the batch.
        let block = Box::new([7u8; 200]);
        std::thread::scope(|s| {
            s.spawn(move || drop(block));
        });
        // A thread that allocates what the parent keeps: its count ends above zero.
        let kept = std::thread::scope(|s| s.spawn(|| vec![1u8; 300]).join().unwrap());
        drop(kept);
    }
    let after = in_use() as isize;
    // The main thread's own count may lag the total by up to its batch.
    assert!((after - before).abs() < 1 << 20, "{before} then {after}: {} bytes adrift", after - before);
}
