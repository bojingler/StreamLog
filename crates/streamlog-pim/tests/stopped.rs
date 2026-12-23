//! A run that is stopped from outside gives back its memory, wherever it stands: a host such as
//! `streamlog mcp` starts and stops many runs in one process. One test, in a process of its own,
//! since the memory counted is that of the whole process.

use std::time::Duration;
use streamlog_check::elaborate;
use streamlog_pim::{Config, Machine};
use streamlog_syntax::load_kl1;

#[global_allocator]
static MEMORY: streamlog_memory::Counting = streamlog_memory::Counting;

/// Programs that do not end by themselves, each standing somewhere else when it is stopped.
const PROGRAMS: [(&str, &str); 7] = [
    (
        "an endless search with `all`, shared by the workers",
        ":- pred walk(+list(int), -list(int)).
walk(L, L).
walk(L, R) :- walk([1 | L], R).
walk(L, R) :- walk([2 | L], R).
main :- _ = all(R : walk([], R)).
",
    ),
    (
        "an endless search with `once`, with an answer behind it that is kept",
        ":- pred list(+int, +list(int), -list(int)).
list(0, L, L).
list(N, L, R) :- N > 0, list(N - 1, [N | L], R).
:- pred forever(+int).
forever(N) :- forever(N + 1).
:- pred find(-list(int)).
find([]) :- forever(0).
find(L) :- list(5000, [], L).
main :- once find(_).
",
    ),
    (
        "a task that waits for a future, and its owner for a message",
        ":- ext src : ch(int).
main :- new F : fut(int), ( wait(F, _) | src ? X, F! := X ).
",
    ),
    ("a deadlock", "main :- new C : ch(int, 1), ( C ? _, C ! 1 | C ? _, C ! 2 ).\n"),
    (
        "a full mailbox",
        ":- proc fill(+ch(list(int)), +int).
fill(C, N) :- C ! [N, N, N], fill(C, N + 1).
main :- new C : ch(list(int), 100), fill(C, 0).
",
    ),
    (
        "tasks without end",
        ":- proc spin(+int).
spin(N) :- spin(N + 1).
main :- spawn spin(0), spawn spin(1), spin(2).
",
    ),
    (
        "a group that waits",
        ":- ext src : ch(int).
:- proc work(+int).
work(_) :- src ? _.
main :- new W : fut(std::outcome), group W! work(1), wait(W, _).
",
    ),
];

#[test]
fn a_run_stopped_anywhere_gives_its_memory_back() {
    let mut lost = Vec::new();
    for (what, src) in PROGRAMS {
        let mut prog = load_kl1(src).unwrap_or_else(|e| panic!("{what}: {e:?}"));
        elaborate(&mut prog).unwrap_or_else(|e| panic!("{what}: {}", e[0]));
        let code = streamlog_pim::load(&prog).unwrap();
        let run = |n: u64| {
            let config =
                Config { workers: 2 + (n % 5) as usize, quantum: 1 + (n % 40) as u32, ..Config::default() };
            let mut machine = Machine::start(code.clone(), config);
            let _ = machine.next_event(Duration::from_millis(5 + n % 10));
            let _ = machine.interrupt();
        };
        // The first runs fill what the process keeps for good.
        (0..3).for_each(run);
        let before = streamlog_memory::in_use();
        (0..60).for_each(run);
        let kept = streamlog_memory::in_use().saturating_sub(before);
        println!("{what}: {kept} bytes kept after 60 runs");
        // The count of the memory in use is off by some 60 kB, up or down: each thread adds
        // to it in portions.
        if kept > 1 << 20 {
            lost.push(format!("{what}: {kept} bytes"));
        }
    }
    assert!(lost.is_empty(), "stopped runs kept memory: {}", lost.join("; "));
}
