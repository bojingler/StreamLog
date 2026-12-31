//! How much memory large tables and relations take: what is counted is what the process has in use, so these have a process of
//! their own, and one test after the other.

use streamlog_syntax::Syntax;

#[global_allocator]
static MEMORY: streamlog_memory::Counting = streamlog_memory::Counting;

/// The bytes that what `make` gives has in use, with it.
fn taken<T>(make: impl FnOnce() -> T) -> (usize, T) {
    // Threads that ended have added what they counted; those of a pool may each be 64 KiB off.
    let before = streamlog_memory::in_use();
    let made = make();
    (streamlog_memory::in_use().saturating_sub(before), made)
}

#[test]
fn a_table_takes_the_room_of_its_numbers_and_a_relation_that_no_query_reads_takes_none() {
    let dir = std::env::temp_dir().join(format!("streamlog-memory-of-tables-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("a directory");
    let rows = 400_000;
    let line = |i: usize| format!("{}\t{}\tgroup {}\n", i * 7919 % rows, i, i % 100);
    std::fs::write(dir.join("t.tsv"), (0..rows).map(line).collect::<String>()).expect("a file");
    let root = ":- table t(-int, -int, -string) from \"t.tsv\".\nmain :- true.\n";
    std::fs::write(dir.join("root.kl1"), root).expect("a file");
    let (bytes, loaded) = taken(|| {
        streamlog_syntax::load_in(root, Syntax::Kl1, Some(&dir.join("root.kl1"))).expect("a program")
    });
    std::fs::remove_dir_all(&dir).expect("the directory is gone");
    // Two numbers of eight bytes and a code of four. As a list of terms a row took 200.
    assert!(bytes < 24 * rows, "{} bytes a row", bytes / rows);
    drop(loaded);

    // The closure of a path has two million rows, 24 MB as it is computed.
    let links: Vec<String> = (0..2000).map(|i| format!("({i}, {})", i + 1)).collect();
    let program = |query: &str| {
        let src = format!(
            ":- ext out : ch(set(int)).\n:- table e(-int, -int) = {{{}}}.\n:- pred p(-int, -int).\np(X, Y) :- e(X, Y).\np(X, Z) :- p(X, Y), e(Y, Z).\n:- pred size(-int).\nsize(N) :- N = count{{X, Y | p(X, Y)}}.\nmain :- S = @gpu all(N : {query}), out ! S.\n",
            links.join(", ")
        );
        let mut prog = streamlog_syntax::load_kl1(&src).expect("a program");
        streamlog_check::elaborate(&mut prog).expect("a program");
        prog
    };
    let (size, all) = (program("size(N)"), program("p(0, N)"));
    // What a first load leaves for the next ones does not count.
    drop(streamlog_pim::load(&size).expect("loaded"));
    let (small, code) = taken(|| streamlog_pim::load(&size).expect("loaded"));
    drop(code);
    let (large, _code) = taken(|| streamlog_pim::load(&all).expect("loaded"));
    assert!(large > 20_000_000 && small < 6_000_000, "{small} bytes with the number, {large} with the rows");
}
