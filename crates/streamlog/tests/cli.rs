//! The command line as a user meets it: exit statuses X1–X5 of specification §5, the
//! deadlock diagnostic, and the line protocol of the environment channels (docs/language/syntax.md).
//! What the two machines have in common is tested on both: `run` is the parallel runtime,
//! `ref run` the reference machine.

use std::fs;
use std::io::Write;
use std::path::PathBuf;
use std::process::{Command, Stdio};

fn conformance(name: &str) -> String {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../conformance").join(name);
    path.to_str().expect("a UTF-8 path").to_string()
}

fn read(name: &str) -> String {
    fs::read_to_string(conformance(name)).unwrap()
}

/// Writes a program to a file of its own and returns the path.
fn program(file: &str, src: &str) -> String {
    let path = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(file);
    fs::write(&path, src).unwrap();
    path.to_str().expect("a UTF-8 path").to_string()
}

/// The two commands that execute a program.
const MACHINES: [&[&str]; 2] = [&["run"], &["ref", "run"]];

/// Runs `file` on a machine, with further options and the lines of standard input.
fn run(machine: &[&str], file: &str, options: &[&str], input: &str) -> Ran {
    let mut args = machine.to_vec();
    args.push(file);
    args.extend_from_slice(options);
    streamlog(&args, input)
}

struct Ran {
    status: i32,
    stdout: String,
    stderr: String,
}

fn streamlog(args: &[&str], input: &str) -> Ran {
    let mut child = Command::new(env!("CARGO_BIN_EXE_streamlog"))
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("the streamlog binary");
    // The pipe is closed when the handle is dropped: the end of the environment's input.
    child.stdin.take().expect("a pipe").write_all(input.as_bytes()).unwrap();
    let out = child.wait_with_output().unwrap();
    Ran {
        status: out.status.code().expect("an exit status"),
        stdout: String::from_utf8(out.stdout).unwrap(),
        stderr: String::from_utf8(out.stderr).unwrap(),
    }
}

/// Specification v0.12: negated calls and aggregates are read in both syntaxes, printed and
/// checked (0.2.23); the reference machine runs them (0.2.24), and so does the parallel
/// runtime (0.2.25), which evaluates `tabled all` over a predicate that v0.12 alone makes
/// eligible (0.2.26) and `@gpu all` over one with negated calls (0.2.28) or aggregates
/// (0.2.29); it refuses `@gpu all` only over a predicate with relation positions, saying
/// why.
#[test]
fn negation_and_aggregates_are_checked_printed_and_run_by_both_machines() {
    let src = "data node = a | b | c\n\
               table move : −node × −node rows (a,b), (a,c), (b,c)\n\
               Ext: out : ch(int)\n\
               pred deg : −node × −int\n\
               deg(x, n) :- (∃w:node) move(x, w) . (n = count{y:node | move(x, y)}) . 0\n\
               pred inner : −node\n\
               inner(x) :- (∃y:node) move(y, x) . ¬move(x, y) . 0\n\
               main = (∃n:int) once deg(a, n) . out⟨n⟩ . 0\n";
    let file = program("v012.sl", src);
    let checked = streamlog(&["check", &file], "");
    assert_eq!(checked.status, 0, "{}", checked.stderr);

    let ascii = streamlog(&["fmt", &file, "--ascii"], "");
    assert_eq!(ascii.status, 0, "{}", ascii.stderr);
    assert!(ascii.stdout.contains("not move(x, y)"), "{}", ascii.stdout);
    assert!(ascii.stdout.contains("count{y:node | move(x, y)}"), "{}", ascii.stdout);

    // The KL1 printing reads back: the reader infers nothing it was not given here, and
    // a tuple written without its type gets it from the atom.
    let kl1 = streamlog(&["fmt", &file, "--kl1"], "");
    assert_eq!(kl1.status, 0, "{}", kl1.stderr);
    assert!(kl1.stdout.contains("not move("), "{}", kl1.stdout);
    let back = program("v012.kl1", &kl1.stdout);
    assert_eq!(streamlog(&["check", &back], "").status, 0, "{}", kl1.stdout);
    let inferred = program(
        "v012-inferred.kl1",
        ":- data node = a | b | c.\n\
         :- table move(-node, -node) = {(a,b), (a,c), (b,c)}.\n\
         :- pred deg(-node, -int).\n\
         deg(X, N) :- move(X, _), N = count{Y | move(X, Y)}.\n\
         main :- true.\n",
    );
    let ran = streamlog(&["check", &inferred], "");
    assert_eq!(ran.status, 0, "{}", ran.stderr);

    // Both machines run them: the reference machine since 0.2.24, the parallel runtime
    // since 0.2.25, and `query` asks its pure engine.
    for machine in MACHINES {
        let ran = run(machine, &file, &[], "");
        assert_eq!((ran.status, ran.stdout.as_str()), (0, "out!2\n"), "{machine:?}: {}", ran.stderr);
    }
    // `inner(x)`: some `y` moves to `x` and `x` does not move back to it.
    let asked = streamlog(&["query", &file, "inner(x)"], "");
    assert_eq!(asked.status, 0, "{}", asked.stderr);
    assert!(asked.stdout.contains("x = b") && asked.stdout.contains("x = c"), "{}", asked.stdout);
    assert!(!asked.stdout.contains("x = a"), "{}", asked.stdout);

    // `deg` is GPU-eligible by v0.12 only: both machines evaluate its `ext(p)` for `tabled
    // all` (the parallel runtime since 0.2.26) and for `@gpu all` (since 0.2.29, the count
    // on the CPU at load, read by the bulk engine as a table).
    let with = |op: &str| {
        program(
            &format!("v012-{}.sl", if op == "tabled all" { "tabled" } else { "gpu" }),
            &src.replace("Ext: out : ch(int)", "Ext: out : ch(int), degs : ch(set(pair(node, int)))").replace(
                "main = (∃n:int) once deg(a, n) . out⟨n⟩ . 0",
                &format!(
                    "main = (∃s:set(pair(node, int))) (∃x:node) (∃n:int) (s = {op}(pair(x, n) : deg(x, n))) . degs⟨s⟩ . 0"
                ),
            ),
        )
    };
    for op in ["tabled all", "@gpu all"] {
        let file = with(op);
        for machine in MACHINES {
            let ran = run(machine, &file, &[], "");
            assert_eq!(
                (ran.status, ran.stdout.as_str()),
                (0, "degs!{pair(a,2),pair(b,1)}\n"),
                "{op}, {machine:?}: {}",
                ran.stderr
            );
        }
    }
    // A predicate with a relation position: its extension depends on the set each query
    // passes. The bulk engine reads the instance, computed when the batch asks for it, as a
    // relation of its own.
    let hop = program(
        "v012-hop.sl",
        "data node = a | b | c\n\
         Ext: out : ch(set(node))\n\
         pred hop : +set(pair(node, node)) × −node × −node\n\
         hop(e, x, y) :- member(pair(x, y), e) . 0\n\
         hop(e, x, y) :- (∃z:node) member(pair(x, z), e) . hop(e, z, y) . 0\n\
         main = (∃s:set(node)) (∃y:node) (s = @gpu all(y : hop({pair(a,b), pair(b,c)}, a, y))) . out⟨s⟩ . 0\n",
    );
    let ran = run(&["ref", "run"], &hop, &[], "");
    assert_eq!((ran.status, ran.stdout.as_str()), (0, "out!{b,c}\n"), "{}", ran.stderr);
    for device in ["cpu", "rows", "cores"] {
        let ran = run(&["run"], &hop, &["--device", device], "");
        assert_eq!(
            (ran.status, ran.stdout.as_str(), ran.stderr.as_str()),
            (0, "out!{b,c}\n", ""),
            "{device}"
        );
    }
}

/// S-NOT on the reference machine (§3.4): a negated call whose search takes more sub-steps
/// than one step may take is decided after the steps it needs, and one whose search never
/// ends leaves its task searching, by the rule's self-loop, while another task goes on.
#[test]
fn a_negated_call_is_decided_by_its_whole_search_and_a_divergent_one_searches_on() {
    let src = "Ext: out : ch(int)\n\
               pred down : +int\n\
               down(n) :- ord::lt(0, n) . (∃m:int) int::sub(n, 1, m) . down(m) . 0\n\
               pred nd : +int\n\
               nd(n) :- ¬down(n) . 0\n\
               pred spin : +int\n\
               spin(x) :- spin(x) . 0\n\
               pred nspin : +int\n\
               nspin(x) :- ¬spin(x) . 0\n";
    // The search of `down(40000)` fails after some 200,000 sub-steps, two steps' worth.
    let long = program("nd.sl", &format!("{src}main = if nd(40000) then out⟨1⟩ . 0 else out⟨2⟩ . 0\n"));
    let ran = streamlog(&["ref", "run", &long, "--max-steps", "1000"], "");
    assert_eq!((ran.status, ran.stdout.as_str()), (0, "out!1\n"), "{}", ran.stderr);
    let main = "main = (if nspin(1) then out⟨1⟩ . 0 else out⟨2⟩ . 0) | out⟨3⟩ . 0\n";
    let forever = program("nspin.sl", &format!("{src}{main}"));
    let ran = streamlog(&["ref", "run", &forever, "--max-steps", "20"], "");
    assert_eq!((ran.status, ran.stdout.as_str()), (5, "out!3\n"), "{}", ran.stderr);
}

#[test]
fn x1_successful_runs_exit_with_0() {
    for (file, line) in [
        ("examples/ex1.sl", "out!pair(42,done)\n"),
        ("examples/ex1.kl1", "out!pair(42,done)\n"),
        ("examples/ex2.sl", "report!{b,c,d}\n"),
        ("examples/ex2.kl1", "report!{b,c,d}\n"),
    ] {
        for machine in MACHINES {
            let ran = run(machine, &conformance(file), &[], "");
            assert_eq!((ran.status, ran.stdout.as_str()), (0, line), "{machine:?} {file}: {}", ran.stderr);
            assert_eq!(ran.stderr, "", "{machine:?} {file}");
        }
    }
}

#[test]
fn the_trace_option_prints_every_visible_event_and_the_outcome() {
    let ran =
        streamlog(&["ref", "run", &conformance("examples/ex1.sl"), "--trace", "--schedule", "random:7"], "");
    assert_eq!((ran.status, ran.stdout.as_str()), (0, "out!pair(42,done)\n✓\n"), "{}", ran.stderr);

    let ran = streamlog(&["run", &conformance("examples/ex1.sl"), "--trace", "--workers", "3"], "");
    assert_eq!((ran.status, ran.stdout.as_str()), (0, "out!pair(42,done)\n✓\n"), "{}", ran.stderr);
}

#[test]
fn x1_a_deadlock_exits_with_2_and_is_reported() {
    // Control B1: a task that waits on a future only it can resolve.
    let src = format!("{}\nmain = (νφ:int) wait φ(x) . (φ! := 0) . 0\n", read("fixtures/controls.sl"));
    let path = program("b1.sl", &src);
    for machine in MACHINES {
        let ran = run(machine, &path, &[], "");
        assert_eq!(ran.status, 2, "{machine:?}: {}", ran.stderr);
        assert_eq!(ran.stdout, "");
        // Every remaining task, the resource it waits on, the owner of the capability, the cycle.
        for part in
            ["deadlock: 1 task remains", "task 0: waitf(", "this task itself owns", "cycle: task 0 → task 0"]
        {
            assert!(ran.stderr.contains(part), "{machine:?}: the report lacks `{part}`:\n{}", ran.stderr);
        }

        // Example 3 ends in a deadlock by design: the server waits for requests for ever.
        let ran = run(machine, &conformance("examples/ex3.sl"), &[], "");
        assert_eq!((ran.status, ran.stdout.as_str()), (2, "out!7\nout!7\n"), "{machine:?}: {}", ran.stderr);
        assert!(ran.stderr.contains("waitc("), "{machine:?}: {}", ran.stderr);
        assert!(ran.stderr.contains("holds 0 of 4 messages"), "{machine:?}: {}", ran.stderr);
    }
}

#[test]
fn x1_errors_change_the_status_to_1_or_3() {
    let completed = "ext out : ch(int)\nmain = ( (1 = 2) . out<1> . 0 | out<2> . 0 )\n";
    let completed = program("errors.sl", completed);
    let deadlocked =
        "main = (new f:int) (new g:int) ( (1 = 2) . (f! := 0) . 0 | wait g(x) . (g! := x) . 0 )\n";
    let deadlocked = program("errors-deadlock.sl", deadlocked);
    for machine in MACHINES {
        let ran = run(machine, &completed, &[], "");
        assert_eq!((ran.status, ran.stdout.as_str()), (1, "out!2\n"), "{machine:?}: {}", ran.stderr);
        assert!(ran.stderr.contains("err(fail)"), "{machine:?}: {}", ran.stderr);

        let ran = run(machine, &deadlocked, &[], "");
        assert_eq!(ran.status, 3, "{machine:?}: {}", ran.stderr);
        assert!(
            ran.stderr.contains("err(fail)") && ran.stderr.contains("deadlock: 1 task remains"),
            "{machine:?}: {}",
            ran.stderr
        );
    }
}

#[test]
fn inputs_are_read_at_quiescence_and_x4_reports_the_end_of_input() {
    // Case S1: the run waits for `go`.
    let src = format!("{}\nmain = (νφ:int) spawn late(φ!) . spawn show(φ) . 0\n", read("fixtures/spawn.sl"));
    let path = program("s1.sl", &src);

    for machine in MACHINES {
        for input in ["go?7\n", "go 7\n", "% a comment\n\n  go ? 7  \n"] {
            let ran = run(machine, &path, &[], input);
            assert_eq!(
                (ran.status, ran.stdout.as_str()),
                (0, "out!7\n"),
                "{machine:?}, input {input:?}: {}",
                ran.stderr
            );
        }

        // Lines that are not inputs of this state are reported and never delivered.
        let ran = run(machine, &path, &[], "go?done\nnowhere?1\ngo2?1\ngo\ngo?7\n");
        assert_eq!((ran.status, ran.stdout.as_str()), (0, "out!7\n"), "{machine:?}: {}", ran.stderr);
        assert_eq!(ran.stderr.matches("ignored").count(), 4, "{machine:?}: {}", ran.stderr);
        assert!(ran.stderr.contains("no task is receiving on `go2`"), "{machine:?}: {}", ran.stderr);
        assert!(
            ran.stderr.contains("`nowhere` is not an environment channel"),
            "{machine:?}: {}",
            ran.stderr
        );

        // The environment goes away while the run is waiting: no outcome, status 4 (X2, X4).
        let ran = run(machine, &path, &["--trace"], "");
        assert_eq!((ran.status, ran.stdout.as_str()), (4, ""), "{machine:?}: {}", ran.stderr);
        assert!(
            ran.stderr.contains("waiting for input on go (the state was quiescent)"),
            "{machine:?}: {}",
            ran.stderr
        );
    }
}

#[test]
fn x5_the_step_limit_is_a_resource_stop() {
    // `gen` never ends and is never quiescent.
    let src = format!("{}\nmain = spawn gen(0) . 0\n", read("fixtures/spawn.sl"));
    let path = program("gen.sl", &src);
    let ran = streamlog(&["ref", "run", &path, "--max-steps", "500"], "");
    assert_eq!(ran.status, 5, "{}", ran.stderr);
    assert!(ran.stderr.contains("resource stop") && ran.stderr.contains("not quiescent"), "{}", ran.stderr);
}

#[test]
fn x5_the_task_limit_is_a_resource_stop() {
    // `fork` doubles the number of tasks for ever. The limit stops the program; a spawn is
    // never dropped or postponed (§5, task creation).
    let src = format!("{}\nmain = spawn fork(0) . 0\n", read("fixtures/spawn.sl"));
    let path = program("fork.sl", &src);
    for workers in ["1", "4"] {
        let ran = streamlog(&["run", &path, "--max-tasks", "500", "--workers", workers], "");
        assert_eq!(ran.status, 5, "{}", ran.stderr);
        assert!(
            ran.stderr.contains("resource stop") && ran.stderr.contains("the limit of 500 live tasks"),
            "{}",
            ran.stderr
        );
    }
}

#[test]
fn x5_the_memory_limit_is_a_resource_stop() {
    // On the runtime, `fork` doubles the number of tasks for ever, and the task limit is
    // set too high to stop it first.
    let src = format!("{}\nmain = spawn fork(0) . 0\n", read("fixtures/spawn.sl"));
    let path = program("fork-memory.sl", &src);
    for workers in ["1", "4"] {
        let ran = streamlog(
            &["run", &path, "--max-tasks", "100000000", "--max-memory", "64", "--workers", workers],
            "",
        );
        assert_eq!(ran.status, 5, "{}", ran.stderr);
        assert!(ran.stderr.contains("resource stop") && ran.stderr.contains("64 MiB"), "{}", ran.stderr);
    }
    // On the reference machine, a string that doubles with every call.
    let src = "proc grow : +string
grow(s) :- (exists t : string) once string::concat(s, s, t) . grow(t) . 0
main = spawn grow(\"0123456789abcdef\") . 0
";
    let path = program("grow.sl", src);
    let ran = streamlog(&["ref", "run", &path, "--max-memory", "128"], "");
    assert_eq!(ran.status, 5, "{}", ran.stderr);
    assert!(ran.stderr.contains("resource stop") && ran.stderr.contains("128 MiB"), "{}", ran.stderr);
    // The option is checked like any other.
    for bad in [&["check", &path, "--max-memory", "0"][..], &["check", &path, "--max-memory"][..]] {
        assert_eq!(streamlog(bad, "").status, 64, "{bad:?}");
    }
    assert_eq!(streamlog(&["check", &path, "--max-memory", "none"], "").status, 0);
}

#[test]
fn the_version_names_the_build() {
    let ran = streamlog(&["--version"], "");
    assert_eq!(ran.status, 0, "{}", ran.stderr);
    let first = ran.stdout.lines().next().unwrap_or("");
    let version = env!("CARGO_PKG_VERSION");
    let stage = match version.split_once('-') {
        _ if version.starts_with("0.") => "(alpha)",
        Some((_, rest)) if rest.starts_with("beta.") => "(beta)",
        None => "(release)",
        Some(_) => panic!("no stage is known for the version {version}"),
    };
    assert!(first.starts_with(&format!("streamlog {version} {stage}")), "{first}");
    assert!(first.contains(", commit ") && first.ends_with(", specification v0.13.16"), "{first}");
    assert!(ran.stdout.contains("devices built in: cpu"), "{}", ran.stdout);
    assert_eq!(streamlog(&["-V"], "").stdout, ran.stdout);
}

/// An aggregate whose destination an earlier atom binds compares its value with it (S-AGG
/// unifies the destination). The bulk engine dropped such a variable after the atom that
/// bound it and bound it anew, under `tabled all` and `@gpu all` on every device, until the
/// differential test found it at 0.3.0 (seed 1107 of 2000).
#[test]
fn an_aggregate_compares_a_destination_bound_before_it() {
    let src = |op: &str| {
        format!(
            "data n = n0 | n1 | n2 | n3\n\
             Ext: rn : ch(set(n))\n\
             table t1 : −n × −n rows (n0,n0), (n1,n0), (n2,n2), (n0,n1)\n\
             pred d0 : −n\n\
             d0(h0) :- (∃l0:n) t1(l0, h0) . (l0 = max{{a0:n | t1(a0, a0)}}) . 0\n\
             P₀ = (∃s:set(n)) (∃h:n) (s = {op}(h : d0(h))) . rn⟨s⟩ . 0\n"
        )
    };
    for op in ["tabled all", "@gpu all", "all"] {
        let path = program(&format!("bound-destination-{}.sl", op.len()), &src(op));
        for machine in MACHINES {
            let ran = run(machine, &path, &["--trace"], "");
            assert_eq!(
                (ran.status, ran.stdout.as_str()),
                (0, "rn!{n2}\n✓\n"),
                "{op} on {machine:?}: {}",
                ran.stderr
            );
        }
        for device in ["cores", "rows"] {
            let ran = run(&["run"], &path, &["--trace", "--device", device], "");
            assert_eq!(ran.stdout, "rn!{n2}\n✓\n", "{op} on {device}: {}", ran.stderr);
        }
    }
}

/// `--help` and `-h` print the usage wherever they stand, also after a command, and are
/// never taken for a file name (they were, with status 66, until 0.3.0).
#[test]
fn help_is_asked_for_anywhere_on_the_line() {
    let usage = streamlog(&["help"], "");
    assert_eq!(usage.status, 0, "{}", usage.stderr);
    assert!(usage.stdout.starts_with("usage:"), "{}", usage.stdout);
    for args in
        [&["--help"][..], &["-h"], &["run", "--help"], &["run", "prog.kl1", "-h"], &["explain", "--help"]]
    {
        let ran = streamlog(args, "");
        assert_eq!((ran.status, &ran.stdout), (0, &usage.stdout), "{args:?}: {}", ran.stderr);
    }
}

#[test]
fn a_run_that_never_ends_and_is_never_waiting_reads_no_input() {
    // S6a: `gen` runs for ever, yet `emit` must get its turn (F1, F2). The run reaches no
    // outcome, so the test ends it from outside after the first line of output.
    let src = format!("{}\nmain = spawn gen(0) . spawn emit(1) . 0\n", read("fixtures/spawn.sl"));
    let path = program("s6a.sl", &src);
    for workers in ["1", "2", "8"] {
        let mut child = Command::new(env!("CARGO_BIN_EXE_streamlog"))
            .args(["run", &path, "--workers", workers])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            .spawn()
            .expect("the streamlog binary");
        let mut line = String::new();
        std::io::BufRead::read_line(&mut std::io::BufReader::new(child.stdout.take().unwrap()), &mut line)
            .unwrap();
        assert_eq!(line, "out!1\n", "{workers} worker(s)");
        child.kill().unwrap();
        child.wait().unwrap();
    }
}

#[test]
fn check_accepts_and_rejects() {
    let ran = streamlog(&["check", &conformance("examples/ex3.kl1")], "");
    assert_eq!(ran.status, 0, "{}", ran.stderr);
    assert!(ran.stdout.contains("well-formed and well-typed"));

    // N1 of §2.6 is rejected, with the reason; a rejected program is never run.
    for command in [vec!["check"], vec!["ref", "run"], vec!["run"]] {
        let mut args = command.clone();
        let path = conformance("static/N01.sl");
        args.push(&path);
        let ran = streamlog(&args, "");
        assert_eq!(ran.status, 65, "{command:?}: {}", ran.stderr);
        assert!(ran.stderr.contains("not a write capability"), "{}", ran.stderr);
        assert_eq!(ran.stdout, "");
    }

    // Every error of the text and of names, up to 20; more are counted.
    for (errors, note) in [(20, None), (23, Some("streamlog: 3 more errors, not shown"))] {
        let procs = (0..errors).map(|n| format!(":- proc p{n}(+int).\np{n}(X) :- nobody(X).\n"));
        let path = program("many-errors.kl1", &(procs.collect::<String>() + "main :- true.\n"));
        let ran = streamlog(&["check", &path], "");
        assert_eq!(ran.status, 65, "{}", ran.stderr);
        assert_eq!(ran.stderr.matches("unknown procedure or channel `nobody`").count(), 20, "{}", ran.stderr);
        assert_eq!(ran.stderr.contains("more errors"), note.is_some(), "{}", ran.stderr);
        assert!(note.is_none_or(|n| ran.stderr.contains(n)), "{}", ran.stderr);
    }

    assert_eq!(streamlog(&["check", &conformance("no-such-file.sl")], "").status, 66);
    assert_eq!(streamlog(&[], "").status, 64);
    assert_eq!(
        streamlog(&["ref", "run", &conformance("examples/ex1.sl"), "--schedule", "lifo"], "").status,
        64
    );
    for options in [&["--workers", "0"][..], &["--workers"], &["--quantum", "many"], &["--schedule", "lifo"]]
    {
        assert_eq!(run(&["run"], &conformance("examples/ex1.sl"), options, "").status, 64, "{options:?}");
    }
}

#[test]
fn fmt_prints_each_syntax_and_the_output_is_the_same_program() {
    let original = streamlog(&["ref", "run", &conformance("examples/ex3.sl"), "--trace"], "");
    for (option, file) in
        [("--formal", "ex3-formal.sl"), ("--ascii", "ex3-ascii.sl"), ("--kl1", "ex3-printed.kl1")]
    {
        let printed = streamlog(&["fmt", &conformance("examples/ex3.sl"), option], "");
        assert_eq!(printed.status, 0, "{option}: {}", printed.stderr);
        if option == "--ascii" {
            // The program is ASCII; its comments are kept as written (C27).
            assert!(printed.stdout.lines().all(|l| l.starts_with('%') || l.is_ascii()), "{}", printed.stdout);
            assert!(printed.stdout.contains("% events: out!7 out!7 δ"), "{}", printed.stdout);
        }
        let again = streamlog(&["ref", "run", &program(file, &printed.stdout), "--trace"], "");
        assert_eq!(
            (again.status, &again.stdout),
            (original.status, &original.stdout),
            "{option}:\n{}",
            printed.stdout
        );
    }
}

/// `fmt` keeps the operator notation of the source; `fmt --expand` prints the program of §1
/// that runs, in each syntax, and that program runs as the source does.
#[test]
fn fmt_expand_prints_the_program_that_runs() {
    let source = conformance("notation/O4.sl");
    // O4 takes *else*, then fails its task on purpose: status 1, "completed with errors".
    let original = streamlog(&["ref", "run", &source, "--trace"], "");
    assert!(
        original.stdout.contains("which!2") && original.stdout.contains("err(fail)"),
        "{}",
        original.stdout
    );
    let kept = streamlog(&["fmt", &source], "");
    assert!(kept.stdout.contains("if x div y > 0 then"), "{}", kept.stdout);
    for (options, file) in [
        (vec!["--expand"], "O4-expanded.sl"),
        (vec!["--ascii", "--expand"], "O4-expanded-ascii.sl"),
        (vec!["--expand", "--kl1"], "O4-expanded.kl1"),
    ] {
        let mut args = vec!["fmt", source.as_str()];
        args.extend(&options);
        let printed = streamlog(&args, "");
        assert_eq!(printed.status, 0, "{options:?}: {}", printed.stderr);
        assert!(
            printed.stdout.contains("main_if1") && printed.stdout.contains("int::div"),
            "{}",
            printed.stdout
        );
        assert!(!printed.stdout.contains(" div "), "{options:?}: the notation is left:\n{}", printed.stdout);
        let again = streamlog(&["ref", "run", &program(file, &printed.stdout), "--trace"], "");
        assert_eq!(
            (again.status, &again.stdout),
            (original.status, &original.stdout),
            "{options:?}:\n{}",
            printed.stdout
        );
    }
}

/// Copies a directory and everything in it.
fn copy_dir(from: &std::path::Path, to: &std::path::Path) {
    fs::create_dir_all(to).unwrap();
    for entry in fs::read_dir(from).unwrap() {
        let entry = entry.unwrap();
        let target = to.join(entry.file_name());
        if entry.file_type().unwrap().is_dir() {
            copy_dir(&entry.path(), &target);
        } else {
            fs::copy(entry.path(), target).unwrap();
        }
    }
}

#[test]
fn conform_runs_every_case_of_the_specification_on_either_machine() {
    // N: 109 files (N56 since v0.12.1, N57–N67 since v0.13, N68 and N69 since v0.13.5, N70 since v0.13.11, N71 since v0.13.13). Examples: 3 in each syntax. B: 28. S: 7, and S7 per operator. C: 14 (C13 since 0.3.11, C14 since 0.3.26). G: 51
    // runs of the single-component cases, G10 per operator, G12 with four scripts and G17
    // with two per operator, G19. O: 77 files, besides the expected expansions and the
    // files that the cases include (`notation/include/`).
    let cases = 109 + 6 + 28 + (7 + 3) + 14 + (51 + 3 + 4 * 3 + 2 * 3 + 1) + 78;
    // The parallel runtime batches `@gpu all`: there the six scripts of G12 and G17 run in
    // both batch shapes.
    // The cases of specification v0.12 (B28–B34; G22–G31 and G33 per operator, G24 without
    // `all`; G32 with the four scripts of G12, for `tabled all` and `@gpu all`): the
    // reference machine runs them all. The parallel runtime runs B28–B34 and the ten cases
    // with `all` (0.2.25), the eleven with `tabled all` and G32's four scripts with it
    // (0.2.26), the three of negated calls, G22–G24, with `@gpu all` (0.2.28), and the six
    // of aggregates and computed values, G25–G30 (0.2.29), and those of relation arguments,
    // G31 and G33 with `@gpu all` and G32's four scripts in both batch shapes (0.2.32).
    let v012_psi = 7 + (10 * 3 + 2) + 4 * 2;
    let v012_pim = 7 + 10 + 11 + 4 + 3 + 6 + 2 + 4 * 2;
    // The controls of specification v0.13 (B35–B47): the reference machine runs them (0.3.8),
    // the parallel runtime those of groups (0.3.10) and of ends and capabilities in messages
    // (0.3.11); B46 came with v0.13.2, and B47 with v0.13.15.
    let v013 = 13;
    for (machine, cases) in [("pim", cases + 6 + v012_pim + v013), ("psi", cases + v012_psi + v013)] {
        let ran = streamlog(&["conform", &conformance(""), "--machine", machine, "--repeats", "1"], "");
        assert_eq!(ran.status, 0, "{machine}:\n{}\n{}", ran.stdout, ran.stderr);
        assert!(ran.stdout.contains(&format!("{cases} cases, 0 failed")), "{machine}:\n{}", ran.stdout);
        assert!(!ran.stdout.contains("FAIL"), "{machine}:\n{}", ran.stdout);
        assert!(!ran.stdout.contains("not yet run"), "{machine}:\n{}", ran.stdout);
    }
}

/// The devices this machine has, as `streamlog devices` lists them.
fn available() -> Vec<String> {
    let listed = streamlog(&["devices"], "");
    assert_eq!(listed.status, 0, "{}", listed.stderr);
    listed
        .stdout
        .lines()
        .filter_map(|l| {
            let mut words = l.split_whitespace();
            let name = words.next()?;
            (words.next() == Some("available")).then(|| name.to_string())
        })
        .collect()
}

#[test]
fn the_devices_are_listed_and_the_ones_without_hardware_are_always_there() {
    let listed = streamlog(&["devices"], "");
    for name in ["cpu", "rows", "host", "cores", "metal", "opencl", "cuda"] {
        assert!(listed.stdout.lines().any(|l| l.starts_with(name)), "{name}:\n{}", listed.stdout);
    }
    let here = available();
    for name in ["cpu", "rows", "host", "cores"] {
        assert!(here.iter().any(|d| d == name), "{name}: {here:?}");
    }
    if cfg!(all(target_os = "macos", target_arch = "aarch64")) {
        // A Mac of GitHub's runners is a virtual machine and may have no GPU.
        if std::env::var_os("GITHUB_ACTIONS").is_none() {
            assert!(here.iter().any(|d| d == "metal"), "{here:?}");
        }
        assert!(!here.iter().any(|d| d == "cuda"), "{here:?}");
    }
}

#[test]
fn device_check_passes_on_every_device_of_this_machine_and_says_which_it_has_not() {
    for name in ["cpu", "host", "cores", "metal", "opencl", "cuda"] {
        let ran =
            streamlog(&["device", "check", name, "--rounds", "40", "--rows", "5000", "--seed", "3"], "");
        if available().iter().any(|d| d == name) {
            assert_eq!(ran.status, 0, "{name}:\n{}\n{}", ran.stdout, ran.stderr);
            assert!(ran.stdout.contains("ok    40 rounds from seed 3"), "{name}:\n{}", ran.stdout);
        } else {
            assert_eq!(ran.status, 69, "{name}:\n{}\n{}", ran.stdout, ran.stderr);
            assert!(ran.stderr.contains(&format!("the device `{name}` cannot be used")), "{}", ran.stderr);
        }
    }
    // `rows` is the definition: it has no primitives, and the check says so.
    let ran = streamlog(&["device", "check", "rows"], "");
    assert_eq!(ran.status, 1, "{}", ran.stdout);
    assert!(ran.stdout.contains("FAIL"), "{}", ran.stdout);
    assert_eq!(streamlog(&["device", "check", "abacus"], "").status, 64);
    assert_eq!(streamlog(&["device", "check", "cpu", "--rounds"], "").status, 64);
}

#[test]
fn conform_passes_on_every_device_of_this_machine() {
    for name in ["rows", "host", "cores", "metal", "opencl", "cuda"] {
        let ran = streamlog(&["conform", &conformance(""), "--device", name, "--repeats", "1"], "");
        if available().iter().any(|d| d == name) {
            assert_eq!(ran.status, 0, "{name}:\n{}\n{}", ran.stdout, ran.stderr);
            assert!(ran.stdout.contains(" cases, 0 failed"), "{name}:\n{}", ran.stdout);
            // The record names the device: the batches were evaluated where the run said.
            let shared =
                ran.stdout.lines().find(|l| l.contains("G17 σ_F with @gpu all, shared batch")).unwrap();
            assert!(shared.ends_with(&format!("2 batches, 3 requests on {name}")), "{shared}");
        } else {
            assert_eq!(ran.status, 69, "{name}:\n{}\n{}", ran.stdout, ran.stderr);
        }
    }
    assert_eq!(streamlog(&["conform", "--device", "abacus"], "").status, 64);
}

#[test]
fn conform_reports_a_batch_shape_that_was_not_formed_as_such() {
    // G17 with a set that no run can stage together: two queries of one task. The events
    // are right in every run; the shared runs fail the batch-shape requirement alone.
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("conformance-shape");
    let _ = fs::remove_dir_all(&dir);
    copy_dir(&PathBuf::from(conformance("")), &dir);
    let case = dir.join("bulk/G17.sl");
    let text = fs::read_to_string(&case).unwrap();
    assert!(text.contains("% batch-shape: {(F,2), (G,1)}"));
    fs::write(&case, text.replace("% batch-shape: {(F,2), (G,1)}", "% batch-shape: {(F,1), (F,2)}")).unwrap();

    let ran = streamlog(&["conform", dir.to_str().unwrap(), "--repeats", "1"], "");
    assert_eq!(ran.status, 1, "{}", ran.stdout);
    assert!(ran.stdout.contains(" cases, 2 failed"), "{}", ran.stdout);
    let failures: Vec<&str> = ran.stdout.lines().filter(|l| l.starts_with("FAIL")).collect();
    assert_eq!(failures.len(), 2, "{failures:?}");
    for line in failures {
        assert!(line.contains("G17") && line.contains("@gpu all, shared batch"), "{line}");
        assert!(line.contains("batch-shape requirement"), "{line}");
    }
    // The reference machine forms no batches, and the set does not apply to it.
    let ran = streamlog(&["conform", dir.to_str().unwrap(), "--machine", "psi"], "");
    assert_eq!(ran.status, 0, "{}", ran.stdout);
}

#[test]
fn run_gives_the_same_events_on_every_device_and_under_every_batching() {
    // S7: a query that succeeds, then one whose destination differs.
    let fixture = read("fixtures/bulk.sl");
    let failing =
        program("device-s7.sl", &format!("{fixture}\n{}", read("spawn/S7.sl").replace("OP", "@gpu all")));
    // Two tasks with a query each.
    let routing =
        program("device-g12.sl", &format!("{fixture}\n{}", read("bulk/G12.sl").replace("OP", "@gpu all")));
    let devices = available();
    assert!(devices.len() >= 3, "{devices:?}");
    for device in &devices {
        for batching in
            [&[][..], &["--batch", "1"], &["--batch", "1000", "--flush", "none"], &["--flush", "50"]]
        {
            let mut options = vec!["--device", device.as_str()];
            options.extend_from_slice(batching);
            let ran = run(&["run"], &failing, &options, "");
            assert_eq!(ran.status, 1, "{device} {batching:?}: {}", ran.stderr);
            assert_eq!(ran.stdout, "", "{device} {batching:?}");
            assert!(
                ran.stderr.starts_with("err(fail)\nerr(poisoned(fail))\n"),
                "{device} {batching:?}: {}",
                ran.stderr
            );

            let ran = run(&["run"], &routing, &options, "");
            assert_eq!(ran.status, 0, "{device} {batching:?}: {}", ran.stderr);
            let mut lines: Vec<&str> = ran.stdout.lines().collect();
            lines.sort_unstable();
            assert_eq!(lines, ["report!{b,c,d}", "report2!{d}"], "{device} {batching:?}");
            assert_eq!(ran.stderr, "", "{device} {batching:?}");
        }
    }
    // A device that this machine does not have ends the run before it starts.
    if !available().iter().any(|d| d == "cuda") {
        let ran = run(&["run"], &routing, &["--device", "cuda"], "");
        assert_eq!(ran.status, 69, "{}", ran.stderr);
        assert_eq!(ran.stdout, "");
        assert!(ran.stderr.contains("the device `cuda` cannot be used"), "{}", ran.stderr);
    }
    assert_eq!(run(&["run"], &routing, &["--device", "abacus"], "").status, 64);
    assert_eq!(run(&["run"], &routing, &["--batch", "0"], "").status, 64);
    assert_eq!(run(&["run"], &routing, &["--flush", "soon"], "").status, 64);
}

#[test]
fn conform_reports_a_case_that_fails() {
    // The same directory with one trace altered: B2 is said to end in a deadlock.
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("conformance-altered");
    let _ = fs::remove_dir_all(&dir);
    copy_dir(&PathBuf::from(conformance("")), &dir);
    let table = dir.join("controls/cases.txt");
    let text = fs::read_to_string(&table).unwrap();
    let row = text.lines().find(|l| l.starts_with("B2 ")).expect("the row of B2");
    assert!(row.ends_with('✓'), "{row}");
    let altered = format!("{} δ", row.trim_end_matches('✓').trim_end());
    fs::write(&table, text.replace(row, &altered)).unwrap();

    for machine in ["pim", "psi"] {
        let ran = streamlog(&["conform", dir.to_str().unwrap(), "--machine", machine, "--repeats", "1"], "");
        assert_eq!(ran.status, 1, "{machine}:\n{}", ran.stdout);
        assert!(ran.stdout.contains(" cases, 1 failed"), "{machine}:\n{}", ran.stdout);
        let line = ran.stdout.lines().find(|l| l.starts_with("FAIL")).expect("a failing case");
        assert!(line.contains("B2"), "{line}");
    }

    assert_eq!(streamlog(&["conform", "no-such-directory"], "").status, 66);
    assert_eq!(streamlog(&["conform", "--machine", "delta"], "").status, 64);
}

#[test]
fn bench_counts_the_inferences_it_reports_and_every_device_agrees() {
    // Small sizes: the test is about the counts, which the command checks itself (the
    // calls of the engine against the number known in advance, and every device against
    // the first), not about speed.
    let ran = streamlog(
        &[
            "bench",
            "--rounds",
            "2",
            "--depth",
            "3",
            "--nodes",
            "40",
            "--edges",
            "90",
            "--runs",
            "1",
            "--workers",
            "1",
            "--workers",
            "3",
            "--device",
            "cpu",
            "--device",
            "host",
            "--device",
            "cores",
        ],
        "",
    );
    assert_eq!(ran.status, 0, "{}\n{}", ran.stdout, ran.stderr);
    // One task, two rounds: 2 · (1 + 31 + 30 · 496) + 1 calls.
    let one = ran.stdout.lines().find(|l| l.trim_start().starts_with("1 ")).expect("the row of one worker");
    assert!(one.contains(" 29,825 "), "{one}");
    let three = ran.stdout.lines().find(|l| l.trim_start().starts_with("3 ")).expect("the row of three");
    assert!(three.contains(" 89,475 "), "{three}");
    // One `all` over 8 leaves: 15 calls of `leaf`, 7 of `digit`, and 8 · (31 + 30 · 496).
    let tree: Vec<&str> =
        ran.stdout.lines().skip_while(|l| !l.starts_with("or-parallel")).skip(2).take(2).collect();
    assert_eq!(tree.len(), 2, "{}", ran.stdout);
    for row in &tree {
        assert!(row.contains(" 119,310 "), "{row}");
    }
    // The rows of one part's table, by its first line.
    fn table<'a>(stdout: &'a str, part: &str) -> Vec<&'a str> {
        stdout
            .lines()
            .skip_while(|l| !l.starts_with(part))
            .skip(2)
            .take_while(|l| l.starts_with("  "))
            .collect()
    }
    // Arithmetic: one sum of a thousand numbers at four magnitudes, a tenth of the rounds, adding the numbers
    // and their squares (the command checks the calls itself).
    let rows = table(&ran.stdout, "arithmetic");
    assert_eq!(rows.iter().filter(|row| row.contains(" 1,000 ")).count(), 8, "{}", ran.stdout);
    let rows = table(&ran.stdout, "bottom-up");
    assert_eq!(rows.len(), 3, "{}", ran.stdout);
    let counts = |row: &str| row.split_whitespace().skip(1).take(3).map(str::to_string).collect::<Vec<_>>();
    assert_eq!(counts(rows[0]), counts(rows[1]), "{}", ran.stdout);
    assert_eq!(counts(rows[0]), counts(rows[2]), "{}", ran.stdout);
    // Batches: every device answered (the command compares the answers itself).
    let rows = table(&ran.stdout, "batches:");
    assert_eq!(rows.len(), 3, "{}", ran.stdout);
    assert!(
        rows.iter().all(|row| row.split_whitespace().nth(1) == rows[0].split_whitespace().nth(1)),
        "{}",
        ran.stdout
    );
    // Independent closures: `xpu` spreads them over its members and must count as `cpu` does.
    let ran = streamlog(
        &[
            "bench",
            "--rounds",
            "1",
            "--depth",
            "1",
            "--nodes",
            "40",
            "--edges",
            "90",
            "--closures",
            "3",
            "--runs",
            "1",
            "--workers",
            "1",
            "--device",
            "cpu",
            "--device",
            "xpu",
        ],
        "",
    );
    assert_eq!(ran.status, 0, "{}\n{}", ran.stdout, ran.stderr);
    assert!(ran.stdout.contains("closures of 3 random graphs"), "{}", ran.stdout);
    let rows = table(&ran.stdout, "bottom-up");
    assert_eq!(rows.len(), 2, "{}", ran.stdout);
    assert_eq!(counts(rows[0]), counts(rows[1]), "{}", ran.stdout);
    assert_eq!(streamlog(&["bench", "--device", "abacus"], "").status, 64);
    assert_eq!(streamlog(&["bench", "--runs", "0"], "").status, 64);
    // The dense part (0.3.26): the joins and the dense plan agree on both graphs; a size the
    // dense plan does not take is refused.
    let ran =
        streamlog(&["bench", "--dense", "40,70", "--runs", "1", "--device", "cores", "--device", "host"], "");
    assert_eq!(ran.status, 0, "{}{}", ran.stdout, ran.stderr);
    for graph in ["ring", "random"] {
        for plan in ["joins", "dense cores", "dense host"] {
            let shown = ran.stdout.lines().filter(|l| l.contains(graph) && l.contains(plan)).count();
            assert_eq!(shown, 2, "{graph}, {plan}:\n{}", ran.stdout);
        }
    }
    assert!(!ran.stdout.contains("bottom-up"), "only the dense part runs:\n{}", ran.stdout);
    assert_eq!(streamlog(&["bench", "--dense", "0"], "").status, 64);
    assert_eq!(streamlog(&["bench", "--dense", "16385"], "").status, 64);
    // A device that this machine does not have ends the command before anything is measured.
    if !available().iter().any(|d| d == "cuda") {
        let ran = streamlog(&["bench", "--device", "cuda"], "");
        assert_eq!(ran.status, 69, "{}", ran.stderr);
        assert_eq!(ran.stdout, "");
    }
}

#[test]
fn qualified_names_are_declared_and_run_on_every_machine_device_and_syntax() {
    // §1.1 of v0.11: outside the reserved namespaces a program declares qualified names for
    // data types, constants, constructors, tables, predicates and procedures. Such a name is
    // one name: `geo::path` and `path` are two predicates. Values print and read as written.
    let src = "data geo::node = geo::a | b | geo::c | geo::wrap(geo::node)\n\
               Ext: inq : ch(geo::node), out : ch(set(geo::node)), outw : ch(geo::node)\n\
               table geo::edge : −geo::node × −geo::node rows (geo::a, b), (b, geo::c)\n\
               pred geo::path : −geo::node × −geo::node\n\
               geo::path(x, y) :- geo::edge(x, y) . 0\n\
               geo::path(x, y) :- (∃z:geo::node) geo::edge(x, z) . geo::path(z, y) . 0\n\
               pred path : −geo::node × −geo::node\n\
               path(x, y) :- geo::edge(y, x) . 0\n\
               proc geo::serve : +geo::node\n\
               geo::serve(n) :- (∃s:set(geo::node)) (∃y:geo::node) (s = @gpu all(y : geo::path(n, y))) . out⟨s⟩ . \
               outw⟨geo::wrap(n)⟩ . (∃t:set(geo::node)) (∃x:geo::node) (t = @gpu all(x : path(b, x))) . out⟨t⟩ . 0\n\
               main = (∃n:geo::node) inq(n) . geo::serve(n) . 0\n";
    let formal = program("qualified.sl", src);
    let printed = streamlog(&["fmt", &formal, "--kl1"], "");
    assert_eq!(printed.status, 0, "{}", printed.stderr);
    let kl1 = program("qualified.kl1", &printed.stdout);
    let expected = "out!{b,geo::c}\noutw!geo::wrap(geo::a)\nout!{geo::a}\n";
    for file in [&formal, &kl1] {
        let ran = run(&["ref", "run"], file, &[], "inq?geo::a\n");
        assert_eq!((ran.status, ran.stdout.as_str()), (0, expected), "{file}: {}", ran.stderr);
        for device in available() {
            let ran = run(&["run"], file, &["--device", &device], "inq?geo::a\n");
            assert_eq!((ran.status, ran.stdout.as_str()), (0, expected), "{file} {device}: {}", ran.stderr);
        }
    }
    // The reserved namespaces stay closed, and a variable is never qualified.
    let reserved = program("reserved-namespace.sl", "pred std::now : −int\nmain = 0\n");
    let ran = streamlog(&["check", &reserved], "");
    assert_eq!(ran.status, 65, "{}", ran.stderr);
    assert!(ran.stderr.contains("reserved namespace `std`"), "{}", ran.stderr);
    let bound = program("qualified-variable.sl", "main = (∃geo::x:int) (geo::x = 1) . 0\n");
    let ran = streamlog(&["check", &bound], "");
    assert_eq!(ran.status, 65, "{}", ran.stderr);
    assert!(ran.stderr.contains("never qualified"), "{}", ran.stderr);
}

#[test]
fn inputs_are_read_at_the_payload_type_rationals_included() {
    // §1.2: at `rat` an integer or a rational literal, in any form, is read; at `int` only
    // an integer literal, so `4/2` is not an input for an `int` channel.
    let src = "Ext: inq : ch(rat), ini : ch(int), outq : ch(rat), outi : ch(int)\n\
               main = (∃q:rat) inq(q) . (∃r:rat) once rat::mul(q, -1/3, r) . outq⟨r⟩ . \
               (∃i:int) ini(i) . outi⟨i⟩ . 0\n";
    let path = program("rat-input.sl", src);
    for machine in MACHINES {
        let ran = run(machine, &path, &[], "inq?4/2\nini?7\n");
        assert_eq!(
            (ran.status, ran.stdout.as_str()),
            (0, "outq!-2/3\nouti!7\n"),
            "{machine:?}: {}",
            ran.stderr
        );
        let ran = run(machine, &path, &[], "inq?-6/4\nini?4/2\nini?1\n");
        assert_eq!(
            (ran.status, ran.stdout.as_str()),
            (0, "outq!1/2\nouti!1\n"),
            "{machine:?}: {}",
            ran.stderr
        );
        assert!(
            ran.stderr.contains("`ini` carries int, and `4/2` is not a value of that type"),
            "{machine:?}: {}",
            ran.stderr
        );
    }
}

#[test]
fn ref_explore_lists_every_trace_and_a_schedule_for_each_deadlock() {
    // Two tasks write to `out`: both orders are runs of the program.
    let either = program(
        "explore-either.kl1",
        ":- ext out : ch(int).\n:- proc say(+int).\nsay(N) :- out ! N.\nmain :- spawn say(1), spawn say(2).\n",
    );
    let ran = streamlog(&["ref", "explore", &either], "");
    assert_eq!(ran.status, 0, "{}{}", ran.stdout, ran.stderr);
    assert!(ran.stdout.contains("\n  out!1 out!2 ✓\n  out!2 out!1 ✓\n"), "{}", ran.stdout);
    assert!(ran.stdout.contains("deadlocks: none"), "{}", ran.stdout);
    assert!(ran.stdout.contains("runs that never end: none"), "{}", ran.stdout);

    // Two tasks wait for one message: whichever takes it, the other waits for ever, and the
    // explorer shows how it comes to that.
    let racy = program(
        "explore-racy.kl1",
        ":- ext out : ch(int).\n:- proc take(+ch(int)).\ntake(C) :- C ? X, out ! X.\n\
         main :- new C : ch(int, 1), spawn take(C), spawn take(C), C ! 7.\n",
    );
    let ran = streamlog(&["ref", "explore", &racy], "");
    assert_eq!(ran.status, 1, "{}{}", ran.stdout, ran.stderr);
    assert!(ran.stdout.contains("  out!7 δ\n"), "{}", ran.stdout);
    assert!(ran.stdout.contains("deadlocks, each with a shortest way to it:"), "{}", ran.stdout);
    assert!(ran.stdout.contains("\n    main (task 0) sends 7 on C@0#"), "{}", ran.stdout);
    assert!(ran.stdout.contains("\n    deadlock: 1 task remains, and none can move\n"), "{}", ran.stdout);
    assert!(!ran.stdout.contains("R-SEND"), "{}", ran.stdout);
    let ran = streamlog(&["ref", "explore", &racy, "--moves"], "");
    assert!(ran.stdout.contains(" task 0 R-SEND\n"), "{}", ran.stdout);
    assert!(!ran.stdout.contains("sends 7"), "{}", ran.stdout);

    // Inputs are offered to every run in order; the runs end waiting for more.
    let echo = program(
        "explore-echo.kl1",
        ":- ext inp : ch(int).\n:- ext out : ch(int).\n:- proc echo(+int).\necho(N) :- inp ? X, out ! X, echo(N).\nmain :- echo(0).\n",
    );
    let ran = streamlog(&["ref", "explore", &echo], "inp 5\ninp?6\n");
    assert_eq!(ran.status, 0, "{}{}", ran.stdout, ran.stderr);
    assert!(ran.stdout.contains("\n  inp?5 out!5 inp?6 out!6\n"), "{}", ran.stdout);

    // A limit on the states is a resource stop.
    let ran = streamlog(&["ref", "explore", &either, "--max-states", "3"], "");
    assert_eq!(ran.status, 5, "{}{}", ran.stdout, ran.stderr);
    let ran = streamlog(&["ref", "explore", &either, "--max-states", "0"], "");
    assert_eq!(ran.status, 64);
}

#[test]
fn ref_run_reports_the_steps_it_took_and_that_many_suffice() {
    let path = program("steps.sl", &read("examples/ex1.sl"));
    let ran = streamlog(&["ref", "run", &path, "--steps"], "");
    assert_eq!(ran.status, 0, "{}", ran.stderr);
    let steps: usize = ran
        .stderr
        .lines()
        .find_map(|l| l.strip_prefix("streamlog: ")?.strip_suffix(" steps")?.parse().ok())
        .unwrap_or_else(|| panic!("no step count in {:?}", ran.stderr));
    assert!(steps > 0);
    // Without `--steps` nothing is reported, and the count is the step limit the run needs.
    let quiet = streamlog(&["ref", "run", &path], "");
    assert!(!quiet.stderr.contains(" steps"), "{}", quiet.stderr);
    let enough = streamlog(&["ref", "run", &path, "--max-steps", &steps.to_string()], "");
    assert_eq!(enough.status, 0, "{}", enough.stderr);
    let short = streamlog(&["ref", "run", &path, "--max-steps", &(steps - 1).to_string()], "");
    assert_eq!(short.status, 5, "{}", short.stderr);
}

#[test]
fn a_test_file_can_turn_off_the_check_of_configuration_typing() {
    let src = read("examples/ex1.sl");
    let off = program("validate-off.sl", &format!("% validate: off\n{src}"));
    let ran = streamlog(&["test", &off], "");
    assert_eq!(ran.status, 0, "{}{}", ran.stdout, ran.stderr);
    assert!(ran.stdout.contains("ok"), "{}", ran.stdout);
    let on = program("validate-on.sl", &format!("% validate: on\n{src}"));
    assert_eq!(streamlog(&["test", &on], "").status, 0);
    let bad = program("validate-bad.sl", &format!("% validate: maybe\n{src}"));
    let ran = streamlog(&["test", &bad], "");
    assert_eq!(ran.status, 1, "{}", ran.stdout);
    assert!(ran.stdout.contains("`% validate: maybe` is neither `on` nor `off`"), "{}", ran.stdout);
}

/// A reader that closes standard output early ends the command quietly with status 141,
/// not with a panic (register C24). The program prints about 2 MB, more than a pipe holds,
/// so some of its writes come after the reader is gone.
#[test]
fn a_closed_pipe_ends_the_command_quietly() {
    let file = program(
        "pipe.sl",
        "Ext: out : ch(int)\n\
         proc count : +int\n\
         count(n) :- if ord::lt(n, 200000) then (out⟨n⟩ . (∃m:int) once int::add(n, 1, m) . count(m) . 0) else 0\n\
         main = count(0) . 0\n",
    );
    let mut child = std::process::Command::new(env!("CARGO_BIN_EXE_streamlog"))
        .args(["run", &file])
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .unwrap();
    {
        use std::io::Read;
        let mut first = [0u8; 16];
        child.stdout.as_mut().unwrap().read_exact(&mut first).unwrap();
        assert!(first.starts_with(b"out!0\nout!1\n"), "{}", String::from_utf8_lossy(&first));
    }
    drop(child.stdout.take());
    let out = child.wait_with_output().unwrap();
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert_eq!(out.status.code(), Some(141), "{stderr}");
    assert!(!stderr.contains("panicked"), "{stderr}");
}

/// A run without `--device` evaluates its batches on `cores`. What does not fit in the 32 bits of a
/// device's columns goes to the CPU without a word, since no device was asked for; with one, a diagnostic
/// says so for each batch.
#[test]
fn without_a_device_numbers_outside_32_bits_are_no_failure() {
    let file = program(
        "wide-instances.kl1",
        ":- ext out : ch(set(int)).\n\
         :- pred has(+set(int), -int).\nhas(S, X) :- member(X, S).\n\
         :- pred both(+set(int), +set(int), -int).\nboth(S, T, X) :- has(S, X), has(T, X).\n\
         main :- A = @gpu all(X : both({1, 5000000000}, {2, 5000000000}, X)), out ! A,\n\
         \u{20}       B = @gpu all(X : both({1, 2}, {2, 3}, X)), out ! B.\n",
    );
    for (options, first, failures) in
        [(&["--batches"][..], "cpu", 0), (&["--batches", "--device", "cores"], "cpu", 1)]
    {
        let ran = run(&["run"], &file, options, "");
        assert_eq!((ran.status, ran.stdout.as_str()), (0, "out!{5000000000}\nout!{2}\n"), "{}", ran.stderr);
        assert_eq!(ran.stderr.matches("failed on batch").count(), failures, "{options:?}: {}", ran.stderr);
        assert!(ran.stderr.contains(&format!("batch 0 on {first}: ")), "{options:?}: {}", ran.stderr);
        assert!(ran.stderr.contains("batch 1 on cores: "), "{options:?}: {}", ran.stderr);
    }
}

/// Typed columns (ROADMAP, *Decided*, item 34): in the evaluation of `ext(p)` on a device a
/// column of type `int` holds the numbers themselves, in 32 bits. A table with a number
/// outside them is evaluated on the CPU, with a diagnostic, and the answer is the same.
#[test]
fn a_number_outside_32_bits_sends_the_extensions_to_the_cpu() {
    for (weight, moved) in [("2147483646", false), ("2147483647", true), ("-2147483648", false)] {
        let src = format!(
            "data node = a | b | c\n\
             Ext: out : ch(set(node))\n\
             table w : −node × −int      rows (a, -3), (b, {weight}), (c, 0)\n\
             pred heavier : −node × −node\n\
             heavier(x, y) :- (∃m:int) (∃n:int) w(x, m) . w(y, n) . ord::lt(n, m) . 0\n\
             main = (∃s:set(node)) (∃x:node) (s = @gpu all(x : heavier(x, a))) . out⟨s⟩ . 0\n"
        );
        let file = program(&format!("typed-{moved}-{}.sl", weight.len()), &src);
        let expected = if weight.starts_with('-') { "out!{c}\n" } else { "out!{b,c}\n" };
        for device in ["cpu", "cores"] {
            let ran = run(&["run"], &file, &["--device", device], "");
            assert_eq!(
                (ran.status, ran.stdout.as_str()),
                (0, expected),
                "{weight} on {device}: {}",
                ran.stderr
            );
            assert_eq!(
                ran.stderr.contains("did not compute the extensions")
                    && ran.stderr.contains("outside the 32 bits"),
                moved,
                "{weight} on {device}: {}",
                ran.stderr
            );
        }
        let ran = run(&["ref", "run"], &file, &[], "");
        assert_eq!((ran.status, ran.stdout.as_str()), (0, expected), "{weight}: {}", ran.stderr);
    }
}

/// `--io json` (0.3.13): the events and the inputs of a run as JSON lines, on both machines.
/// Values are written as `--write` writes JSON, a rational that is no decimal tagged
/// `{"rat": "n/d"}`; an input is read at its channel's payload type, and a line that is no
/// such input is reported and skipped.
/// The one written form of a list is its constructor term, which nests as deep as the list is long;
/// what a run writes is an input for the next.
#[test]
fn a_long_list_that_was_written_is_read_back_on_both_machines() {
    let file =
        program("echo-list.kl1", ":- ext l : ch(list(int)), o : ch(list(int)).\nmain :- l ? L, o ! L.\n");
    let n = 30_000;
    let list = format!("{}nil{}", "cons(1,".repeat(n), ")".repeat(n));
    for machine in MACHINES {
        let options: &[&str] = if machine == ["run"].as_slice() { &[] } else { &["--no-validate"] };
        let ran = run(machine, &file, options, &format!("l?{list}\n"));
        assert_eq!(ran.status, 0, "{machine:?}: {}", ran.stderr.chars().take(300).collect::<String>());
        assert!(ran.stdout == format!("o!{list}\n"), "{machine:?}: another list");
    }
}

#[test]
fn events_and_inputs_cross_the_boundary_as_json_on_both_machines() {
    let file = program(
        "io-json.sl",
        "Ext: outr : ch(rat),  outs : ch(string),  outl : ch(list(int)),  outo : ch(std::outcome),  ask : ch(rat)\n\
         P₀ = outr⟨1/3⟩ . outs⟨\"a \\\"quoted\\\" line\"⟩ . outl⟨cons(1, cons(2, nil))⟩ .\n\
         \x20    outo⟨std::failed(std::poisoned(std::fail))⟩ . ask(x) . outr⟨x⟩ . (1 = 2) . 0\n",
    );
    let input = "not json\n{\"channel\": \"ask\", \"value\": \"x\"}\n\
                 {\"channel\": \"ask\", \"value\": 1, \"value\": 2}\n\
                 {\"channel\": \"ask\", \"value\": {\"rat\": \"7/3\"}}\n";
    let expected = "{\"channel\": \"outr\", \"value\": {\"rat\": \"1/3\"}}\n\
                    {\"channel\": \"outs\", \"value\": \"a \\\"quoted\\\" line\"}\n\
                    {\"channel\": \"outl\", \"value\": [1, 2]}\n\
                    {\"channel\": \"outo\", \"value\": {\"std::failed\": [{\"std::poisoned\": [\"std::fail\"]}]}}\n\
                    {\"channel\": \"outr\", \"value\": {\"rat\": \"7/3\"}}\n";
    for machine in MACHINES {
        let ran = run(machine, &file, &["--io", "json"], input);
        assert_eq!(ran.status, 1, "{machine:?}: {}", ran.stderr);
        assert_eq!(ran.stdout, expected, "{machine:?}");
        assert!(ran.stderr.contains("input `not json` ignored"), "{machine:?}: {}", ran.stderr);
        assert!(
            ran.stderr.contains("the string \"x\" is no JSON value of type rat"),
            "{machine:?}: {}",
            ran.stderr
        );
        // With --trace, the input, the error and the outcome are JSON lines too.
        let traced =
            run(machine, &file, &["--io", "json", "--trace"], "{\"channel\": \"ask\", \"value\": 0.25}\n");
        assert!(
            traced.stdout.ends_with(
                "{\"channel\": \"ask\", \"value\": 0.25, \"input\": true}\n\
                 {\"channel\": \"outr\", \"value\": 0.25}\n{\"err\": \"std::fail\"}\n{\"outcome\": \"✓\"}\n"
            ),
            "{machine:?}: {}",
            traced.stdout
        );
    }
    let wrong = run(&["run"], &file, &["--io", "xml"], "");
    assert_eq!(wrong.status, 64, "{}", wrong.stderr);
}

/// `--inputs eager` (0.3.13): an input is offered as soon as a task receives on its channel,
/// not only when the run waits. One task computes for a while; the initial task waits for
/// an input. By default the input is read only at quiescence, after the computation; eager,
/// it is taken at once, while the other task still computes.
///
/// When the input line arrives is up to the system: on a busy machine (a runner of CI under
/// Windows, 2026-12-18) it came after the computation, and the outputs came in the other
/// order, which eager inputs allow. So an eager run must give both outputs, and of up to ten
/// runs one must show the input taken first; the parallel runtime takes a hundred times as many
/// steps as the reference machine, whose steps are slower. Two million take it 0.1 s, several ticks
/// of the clock under Windows (up to 16 ms), after which a line may first be looked for: with a
/// tenth of them no run of ten showed it on a fast machine (2026-12-26).
#[test]
fn eager_inputs_are_taken_while_the_program_still_moves() {
    for machine in MACHINES {
        let steps = if machine == ["run"] { 2_000_000 } else { 20_000 };
        let file = program(
            &format!("eager-{}.sl", machine.len()),
            &format!(
                "Ext: ask : ch(int),  out : ch(int)\n\
                 proc spin : +int\n\
                 spin(n) :- if ord::eq(n, 0) then out⟨0⟩ . 0 else (∃m:int) once int::sub(n, 1, m) . spin(m) . 0\n\
                 P₀ = spawn spin({steps}) . ask(x) . out⟨x⟩ . 0\n"
            ),
        );
        let quiescent = run(machine, &file, &[], "ask?7\n");
        assert_eq!(quiescent.status, 0, "{machine:?}: {}", quiescent.stderr);
        assert_eq!(quiescent.stdout, "out!0\nout!7\n", "{machine:?}");
        let both = |stdout: &str, lines: [&str; 2]| {
            let mut found: Vec<&str> = stdout.lines().collect();
            found.sort_unstable();
            found == lines
        };
        let mut first = false;
        for _ in 0..10 {
            let eager = run(machine, &file, &["--inputs", "eager"], "ask?7\n");
            assert_eq!(eager.status, 0, "{machine:?}: {}", eager.stderr);
            assert!(both(&eager.stdout, ["out!0", "out!7"]), "{machine:?}: {}", eager.stdout);
            if eager.stdout == "out!7\nout!0\n" {
                first = true;
                break;
            }
        }
        assert!(first, "{machine:?}: in ten eager runs the input was never taken during the computation");
        // With JSON, and the end of the input while the run still waits: terminated (4).
        let json = run(
            machine,
            &file,
            &["--inputs", "eager", "--io", "json"],
            "{\"channel\": \"ask\", \"value\": 7}\n",
        );
        assert_eq!(json.status, 0, "{machine:?}: {}", json.stderr);
        assert!(
            both(
                &json.stdout,
                ["{\"channel\": \"out\", \"value\": 0}", "{\"channel\": \"out\", \"value\": 7}"]
            ),
            "{machine:?}: {}",
            json.stdout
        );
        let ended = run(machine, &file, &["--inputs", "eager"], "");
        assert_eq!(ended.status, 4, "{machine:?}: {}", ended.stderr);
    }
}

/// `--inputs eager` (fixed in 0.3.26): an input taken after the runtime has reported
/// quiescence, and before the run loop has read that report, makes the report stale. Taken
/// as quiescent, it read the end of the input and ended a run that was still going, so its
/// last outputs were lost (status 4, "the state was not quiescent"). With a computation
/// short enough that its output and the report come before the input line, that happened on
/// every run (400 of 400 on the Linux machine); the test above, whose computation is long,
/// met it only under load. Both outputs must come, in either order.
#[test]
fn eager_inputs_lose_no_output_when_the_input_comes_after_quiescence() {
    for (n, runs) in [(0, 20), (50, 10), (500, 10)] {
        let file = program(
            &format!("eager-{n}.sl"),
            &format!(
                "Ext: ask : ch(int),  out : ch(int)\n\
                 proc spin : +int\n\
                 spin(n) :- if ord::eq(n, 0) then out⟨0⟩ . 0 else (∃m:int) once int::sub(n, 1, m) . spin(m) . 0\n\
                 P₀ = spawn spin({n}) . ask(x) . out⟨x⟩ . 0\n"
            ),
        );
        for _ in 0..runs {
            let ran = run(
                &["run"],
                &file,
                &["--inputs", "eager", "--io", "json"],
                "{\"channel\": \"ask\", \"value\": 7}\n",
            );
            assert_eq!(ran.status, 0, "spin({n}): {}{}", ran.stdout, ran.stderr);
            let mut lines: Vec<&str> = ran.stdout.lines().collect();
            lines.sort_unstable();
            assert_eq!(
                lines,
                ["{\"channel\": \"out\", \"value\": 0}", "{\"channel\": \"out\", \"value\": 7}"],
                "spin({n}): {}",
                ran.stderr
            );
            let text = run(&["run"], &file, &["--inputs", "eager"], "ask?7\n");
            assert_eq!(text.status, 0, "spin({n}), text: {}{}", text.stdout, text.stderr);
            assert!(
                text.stdout.contains("out!7") && text.stdout.contains("out!0"),
                "spin({n}): {}",
                text.stdout
            );
        }
    }
}

/// With `--inputs eager`, a report of quiescence can be out of date although the run is
/// quiescent again: an input was offered since, and what the program did with it waits behind
/// the report. The outputs come at once all the same, and not only with the next line (seen on
/// a CI runner with four CPUs; before 0.3.42 about one start in five showed it). Without the option
/// they do, too, although lines that follow each other at once are written together.
#[test]
fn a_run_shows_its_outputs_before_it_waits_for_the_next_line() {
    let file = program(
        "eager-outputs.kl1",
        ":- ext req : ch(int), out : ch(int).\n\
         :- proc echo(+int).\n\
         echo(_) :- req ? X, out ! X, echo(X).\n\
         main :- echo(0).\n",
    );
    for start in 0..60 {
        let inputs = if start < 40 { "eager" } else { "quiescent" };
        let mut child = Command::new(env!("CARGO_BIN_EXE_streamlog"))
            .args(["run", &file, "--inputs", inputs])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            .spawn()
            .unwrap();
        let mut stdin = child.stdin.take().unwrap();
        let stdout = std::io::BufReader::new(child.stdout.take().unwrap());
        let (tell, told) = std::sync::mpsc::channel();
        let reader = std::thread::spawn(move || {
            for line in std::io::BufRead::lines(stdout) {
                if tell.send(line.unwrap()).is_err() {
                    break;
                }
            }
        });
        // Three lines at once, then none until all three outputs have come.
        let mut late = None;
        for round in 0..5 {
            stdin.write_all(b"req?1\nreq?2\nreq?3\n").and_then(|()| stdin.flush()).unwrap();
            for n in 1..=3 {
                match told.recv_timeout(std::time::Duration::from_secs(10)) {
                    Ok(out) => assert_eq!(out, format!("out!{n}")),
                    Err(why) => late = late.or(Some(format!("start {start}, round {round}, out!{n}: {why}"))),
                }
            }
            if late.is_some() {
                break;
            }
        }
        drop(stdin);
        child.wait().unwrap();
        reader.join().unwrap();
        assert_eq!(late, None, "an output that did not come within 10 s");
    }
}

/// Far more lines than are read ahead, each answered before the next is taken.
#[test]
fn many_lines_are_answered_one_after_the_other() {
    let file = program(
        "many-lines.kl1",
        ":- ext req : ch(int), out : ch(int).\n\
         :- proc echo(+int).\n\
         echo(_) :- req ? X, if X > 0 then out ! X, echo(X) else true.\n\
         main :- echo(0).\n",
    );
    let lines = |channel: &str| (1..=20_000).map(|n| format!("{channel}{n}\n")).collect::<String>();
    // From a file: neither side waits for the other at a full pipe.
    let input = PathBuf::from(&file).with_extension("in");
    std::fs::write(&input, lines("req?") + "req?0\n").unwrap();
    let ran = Command::new(env!("CARGO_BIN_EXE_streamlog"))
        .args(["run", &file])
        .stdin(std::fs::File::open(&input).unwrap())
        .output()
        .unwrap();
    assert_eq!(ran.status.code(), Some(0), "{}", String::from_utf8_lossy(&ran.stderr));
    assert!(ran.stdout == lines("out!").into_bytes(), "{} bytes", ran.stdout.len());
}

/// A conversation: each line is written once the answer to the one before has come. Whoever waits is
/// woken at once, on both sides, also while a timer runs. If one looked only now and then (every
/// 100 ms, for a request to end the run), 150 lines would take 15 seconds.
#[test]
fn a_conversation_does_not_wait_between_its_lines() {
    let echo = "\
        :- proc echo(+int).\n\
        echo(_) :- req ? X, if X > 0 then out ! X, echo(X) else true.\n";
    let plain = format!(":- ext req : ch(int), out : ch(int).\n{echo}main :- echo(1).\n");
    let timer = format!(
        ":- include(host).\n:- ext req : ch(int), out : ch(int).\n{echo}\
         main :- (host::start(K), new F : fut(int), host::after(K, 600000, F!), wait(F, _)) | echo(1).\n"
    );
    for (name, src) in [("talk.kl1", plain), ("talk-timer.kl1", timer)] {
        for inputs in ["quiescent", "eager"] {
            let mut child = Command::new(env!("CARGO_BIN_EXE_streamlog"))
                .args(["run", &program(name, &src), "--inputs", inputs])
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .stderr(Stdio::null())
                .spawn()
                .unwrap();
            let mut stdin = child.stdin.take().unwrap();
            let mut stdout = std::io::BufReader::new(child.stdout.take().unwrap());
            let started = std::time::Instant::now();
            for n in 1..=150 {
                stdin.write_all(format!("req?{n}\n").as_bytes()).and_then(|()| stdin.flush()).unwrap();
                let mut line = String::new();
                std::io::BufRead::read_line(&mut stdout, &mut line).unwrap();
                assert_eq!(line, format!("out!{n}\n"));
            }
            let took = started.elapsed();
            child.kill().unwrap();
            child.wait().unwrap();
            assert!(took < std::time::Duration::from_secs(8), "{name}, {inputs}: {took:?}");
        }
    }
}

/// Lines that follow each other at once are written together, but none is held back while the run
/// goes on without showing another one: it computes, or it waits for a timer.
#[test]
fn a_line_is_not_held_back_while_the_run_goes_on() {
    let computes = "\
        :- ext out : ch(int).\n\
        :- proc spin(+int).\n\
        spin(N) :- spin(N + 1).\n\
        main :- out ! 1, spin(0).\n";
    let waits = "\
        :- include(host).\n\
        :- ext out : ch(int).\n\
        main :- host::start(K), out ! 1, new F : fut(int), host::after(K, 600000, F!), wait(F, _), out ! 2.\n";
    for (name, src) in [("held-computes.kl1", computes), ("held-waits.kl1", waits)] {
        let mut child = Command::new(env!("CARGO_BIN_EXE_streamlog"))
            .args(["run", &program(name, src)])
            .stdin(Stdio::null())
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            .spawn()
            .unwrap();
        let mut stdout = std::io::BufReader::new(child.stdout.take().unwrap());
        let (tell, told) = std::sync::mpsc::channel();
        let reader = std::thread::spawn(move || {
            let mut line = String::new();
            let _ = std::io::BufRead::read_line(&mut stdout, &mut line);
            let _ = tell.send(line);
        });
        let line = told.recv_timeout(std::time::Duration::from_secs(20));
        child.kill().unwrap();
        child.wait().unwrap();
        reader.join().unwrap();
        assert_eq!(line.as_deref(), Ok("out!1\n"), "{name}");
    }
}

/// Standard output and standard error in one file: a diagnostic comes after the lines that the run
/// had shown before it, though those are written together.
#[test]
fn a_diagnostic_comes_after_the_lines_before_it() {
    let src = "\
        :- ext out : ch(int).\n\
        :- pred one(+int).\n\
        one(1).\n\
        :- proc count(+int, +int).\n\
        count(N, M) :- if N > M then once one(2) else out ! N, count(N + 1, M).\n\
        main :- count(1, 100).\n";
    let file = program("order.kl1", src);
    let both = PathBuf::from(&file).with_extension("txt");
    let to = std::fs::File::create(&both).unwrap();
    let status = Command::new(env!("CARGO_BIN_EXE_streamlog"))
        .args(["run", &file])
        .stdin(Stdio::null())
        .stdout(to.try_clone().unwrap())
        .stderr(to)
        .status()
        .unwrap();
    assert_eq!(status.code(), Some(1));
    let text = std::fs::read_to_string(&both).unwrap();
    let lines: Vec<&str> = text.lines().collect();
    let outputs: Vec<String> = (1..=100).map(|n| format!("out!{n}")).collect();
    assert_eq!(lines[..100], outputs, "{text}");
    assert_eq!(lines[100], "err(fail)", "{text}");
}

/// An input line that comes while a timer of the host is pending and no task receives on its
/// channel waits for the program to come to its receive, and so do the lines behind it: the
/// run waits, but the timer can still move it on. (Before 0.3.41 the line was reported and
/// lost, found by the evaluation of the skills.) A line for a channel on which no task ever
/// receives would hold up the others until the last timer, here for 20 seconds, so it is
/// reported at once. Once nothing is pending, a line that no task receives is reported as
/// before.
#[test]
fn an_input_line_waits_while_a_timer_can_bring_the_program_to_its_receive() {
    let file = program(
        "input-and-timer.kl1",
        ":- include(host).\n\
         :- ext req : ch(int), last : ch(int), out : ch(int).\n\
         :- proc pause(+snd(host::message)).\n\
         pause(K) :- new F : fut(int), host::after(K, 150, F!), wait(F, _).\n\
         main :- host::start(K), new G : fut(host::reply), spawn host::alarm(K, 20000, \"beat\", G!),\n\
         \x20   req ? A, out ! A, pause(K), req ? B, out ! B, pause(K),\n\
         \x20   last ? C, out ! C, host::cancel(K, \"beat\"), req ? D, out ! D.\n",
    );
    for machine in MACHINES {
        for inputs in ["quiescent", "eager"] {
            let start = std::time::Instant::now();
            let ran =
                run(machine, &file, &["--inputs", inputs], "req?1\nout?9\nreq?2\nlast?3\nlast?4\nreq?5\n");
            assert_eq!(
                (ran.status, ran.stdout.as_str()),
                (0, "out!1\nout!2\nout!3\nout!5\n"),
                "{machine:?}, {inputs}: {}",
                ran.stderr
            );
            let ignored: Vec<&str> = ran.stderr.lines().filter(|l| l.contains("ignored")).collect();
            assert_eq!(
                ignored,
                [
                    "streamlog: input `out?9` ignored: no task is receiving on `out`",
                    "streamlog: input `last?4` ignored: no task is receiving on `last`"
                ],
                "{machine:?}, {inputs}"
            );
            let took = start.elapsed();
            assert!(took < std::time::Duration::from_secs(10), "{machine:?}, {inputs}: {took:?}");
        }
    }
}

/// `ref explore` needs all inputs before the first run. A program that receives on no
/// environment channel has none, and is explored at once although standard input stays open;
/// for another one a note says what the command waits for.
#[test]
fn ref_explore_waits_for_inputs_only_if_the_program_can_take_some_and_says_so() {
    let explore = |file: &str| {
        Command::new(env!("CARGO_BIN_EXE_streamlog"))
            .args(["ref", "explore", file])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap()
    };
    let sends = program("explore-sends.kl1", ":- ext out : ch(int).\nmain :- out ! 1.\n");
    let mut child = explore(&sends);
    let open = child.stdin.take();
    let start = std::time::Instant::now();
    let status = loop {
        if let Some(status) = child.try_wait().unwrap() {
            break status;
        }
        if start.elapsed() > std::time::Duration::from_secs(30) {
            child.kill().unwrap();
            panic!("`ref explore` waits for inputs that the program cannot take");
        }
        std::thread::sleep(std::time::Duration::from_millis(20));
    };
    drop(open);
    assert_eq!(status.code(), Some(0));

    // The channel is handed on, so its new owner may receive on it.
    let takes = program(
        "explore-takes.kl1",
        ":- ext inp : ch(int), out : ch(int).\n:- proc copy(+ch(int)).\ncopy(C) :- C ? X, out ! X.\nmain :- copy(inp).\n",
    );
    let mut child = explore(&takes);
    let mut open = child.stdin.take().unwrap();
    std::thread::sleep(std::time::Duration::from_millis(1500));
    open.write_all(b"inp?7\n").unwrap();
    drop(open);
    let ran = child.wait_with_output().unwrap();
    let (stdout, stderr) = (String::from_utf8(ran.stdout).unwrap(), String::from_utf8(ran.stderr).unwrap());
    assert_eq!(ran.status.code(), Some(0), "{stdout}{stderr}");
    assert!(stdout.contains("\n  inp?7 out!7 ✓\n"), "{stdout}");
    assert!(stderr.contains("reading the inputs from standard input until it ends"), "{stderr}");
}

/// The module `host` (0.3.13, W3 slice 3): `run` and `ref run` answer its requests. Random
/// numbers repeat with `--seed`; the arguments are those after `--`; an environment variable
/// is read only with `--allow-env`; and a clock reading is not held up by a timer that is
/// still running, because each reply goes to the task that asked.
#[test]
fn the_host_module_is_answered_by_both_machines() {
    let file = program(
        "hosted.kl1",
        ":- include(host).\n\
         :- ext out : ch(int), words : ch(list(string)), var : ch(host::reply).\n\
         :- proc below(+int, +int).\n\
         below(D, M) :- if D < M then out ! 1 else out ! 0.\n\
         :- proc reached(+int, +int).\n\
         reached(D, M) :- if D >= M then out ! 1 else out ! 0.\n\
         main :- host::start(K), host::now(K, T0), new F : fut(int), spawn host::after(K, 400, F!),\n\
         \x20   host::now(K, T1), below(T1 - T0, 300),\n\
         \x20   host::random(K, 6, R1), host::random(K, 6, R2), out ! R1, out ! R2,\n\
         \x20   host::args(K, A), words ! A, host::env(K, \"STREAMLOG_TEST_VARIABLE\", V), var ! V,\n\
         \x20   wait(F, T2), reached(T2 - T0, 400).\n",
    );
    for machine in MACHINES {
        let ran = run(machine, &file, &["--seed", "7", "--", "a", "b c"], "");
        assert_eq!(ran.status, 0, "{machine:?}: {}", ran.stderr);
        assert_eq!(
            ran.stdout,
            "out!1\nout!4\nout!2\nwords!cons(\"a\",cons(\"b c\",nil))\nvar!host::failed(\"not allowed\")\nout!1\n",
            "{machine:?}"
        );
        assert!(ran.stderr.contains("random numbers from the seed 7"), "{machine:?}: {}", ran.stderr);
        // Granted, the variable is read; a variable that is not set is `host::unset`.
        for (value, expected) in [(Some("hello"), "var!host::text(\"hello\")"), (None, "var!host::unset")] {
            let mut command = Command::new(env!("CARGO_BIN_EXE_streamlog"));
            command.args(machine).arg(&file).args(["--allow-env"]).stdin(Stdio::null());
            match value {
                Some(v) => command.env("STREAMLOG_TEST_VARIABLE", v),
                None => command.env_remove("STREAMLOG_TEST_VARIABLE"),
            };
            let out = command.output().unwrap();
            let stdout = String::from_utf8(out.stdout).unwrap();
            assert_eq!(out.status.code(), Some(0), "{machine:?}: {}", String::from_utf8_lossy(&out.stderr));
            assert!(stdout.contains(expected), "{machine:?}: {stdout}");
        }
    }
}

/// Files through the module `host` (0.3.14, W3 slice 4): read, written and listed only inside
/// the directories that `--allow-read` and `--allow-write` grant. A path outside them is
/// refused before it is looked up, `..` does not lead out, and neither does a symbolic link.
#[test]
fn files_are_read_and_written_only_where_the_run_allows() {
    let src = ":- include(host).\n\
               :- ext out : ch(host::reply).\n\
               main :- host::start(K),\n\
               \x20   host::read_file(K, \"files/a.txt\", Y1), out ! Y1,\n\
               \x20   host::read_file(K, \"secret.txt\", Y2), out ! Y2,\n\
               \x20   host::read_file(K, \"files/../secret.txt\", Y3), out ! Y3,\n\
               \x20   host::read_file(K, \"files/link.txt\", Y4), out ! Y4,\n\
               \x20   host::read_file(K, \"files/latin1.txt\", Y5), out ! Y5,\n\
               \x20   host::read_file(K, \"files/none.txt\", Y6), out ! Y6,\n\
               \x20   host::write_file(K, \"files/new.txt\", \"one \", Y7), out ! Y7,\n\
               \x20   host::append_file(K, \"files/new.txt\", \"two\", Y8), out ! Y8,\n\
               \x20   host::read_file(K, \"files/new.txt\", Y9), out ! Y9,\n\
               \x20   host::write_file(K, \"files/link.txt\", \"x\", Y10), out ! Y10,\n\
               \x20   host::write_file(K, \"secret.txt\", \"x\", Y11), out ! Y11,\n\
               \x20   host::write_file(K, \"files/dangling.txt\", \"x\", Y12), out ! Y12,\n\
               \x20   host::list_dir(K, \"files\", Y13), out ! Y13.\n";
    // A link leads out of the granted directory where the system lets a test make one.
    let link =
        if cfg!(unix) { "out!host::failed(\"not allowed\")" } else { "out!host::failed(\"not found\")" };
    let expected = [
        "out!host::text(\"hello\")",
        "out!host::failed(\"not allowed\")",
        "out!host::failed(\"not allowed\")",
        link,
        "out!host::failed(\"not UTF-8\")",
        "out!host::failed(\"not found\")",
        "out!host::done",
        "out!host::done",
        "out!host::text(\"one two\")",
        if cfg!(unix) { "out!host::failed(\"not allowed\")" } else { "out!host::done" },
        "out!host::failed(\"not allowed\")",
        // A link to a file that does not exist yet, outside: the write would create it there.
        if cfg!(unix) { "out!host::failed(\"not allowed\")" } else { "out!host::done" },
    ]
    .join("\n")
        // Without a link (Windows), the write of `files/link.txt` makes the file, so the
        // listing is the same everywhere.
        + "\nout!host::strings(cons(\"a.txt\",cons(\"dangling.txt\",cons(\"latin1.txt\",cons(\"link.txt\",cons(\"new.txt\",nil))))))\n";
    for machine in MACHINES {
        let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(format!("host-files-{}", machine.len()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(dir.join("files")).unwrap();
        fs::write(dir.join("files/a.txt"), "hello").unwrap();
        fs::write(dir.join("files/latin1.txt"), b"\xe9t\xe9").unwrap();
        fs::write(dir.join("secret.txt"), "secret").unwrap();
        fs::write(dir.join("files.kl1"), src).unwrap();
        #[cfg(unix)]
        {
            std::os::unix::fs::symlink("../secret.txt", dir.join("files/link.txt")).unwrap();
            std::os::unix::fs::symlink("../planted.txt", dir.join("files/dangling.txt")).unwrap();
        }
        let ran = |options: &[&str]| {
            let out = Command::new(env!("CARGO_BIN_EXE_streamlog"))
                .args(machine)
                .arg("files.kl1")
                .args(options)
                .current_dir(&dir)
                .stdin(Stdio::null())
                .output()
                .unwrap();
            (
                out.status.code(),
                String::from_utf8(out.stdout).unwrap(),
                String::from_utf8(out.stderr).unwrap(),
            )
        };
        let (status, stdout, stderr) = ran(&["--allow-read", "files", "--allow-write", "files"]);
        assert_eq!(status, Some(0), "{machine:?}: {stderr}");
        assert_eq!(stdout, expected, "{machine:?}");
        assert_eq!(fs::read_to_string(dir.join("secret.txt")).unwrap(), "secret", "{machine:?}");
        assert!(!dir.join("planted.txt").exists(), "{machine:?}");
        // Nothing granted: every request is refused, and nothing is written.
        fs::remove_file(dir.join("files/new.txt")).unwrap();
        let (status, stdout, _) = ran(&[]);
        assert_eq!(status, Some(0), "{machine:?}");
        assert_eq!(stdout.matches("not allowed").count(), 13, "{machine:?}: {stdout}");
        assert!(!dir.join("files/new.txt").exists(), "{machine:?}");
        // Writing does not grant reading.
        let (_, stdout, _) = ran(&["--allow-write", "files"]);
        assert!(stdout.starts_with("out!host::failed(\"not allowed\")\n"), "{machine:?}: {stdout}");
        // A grant of a directory that does not exist is a usage error.
        let (status, _, stderr) = ran(&["--allow-read", "nowhere"]);
        assert_eq!(status, Some(64), "{machine:?}: {stderr}");
    }
}

/// `run --counters` (0.3.17, W4): at the end, on standard error, what the run did. In the
/// bank example every count of calls, spawns and messages is fixed by the program, whatever
/// the interleaving: 35 deposits and 3 requests with a reply, and the close.
#[test]
fn counters_report_what_the_run_did() {
    let bank = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../examples/bank.kl1");
    let bank = bank.to_str().unwrap();
    for options in [
        &["--counters"][..],
        &["--counters", "--workers", "1"],
        &["--counters", "--workers", "4", "--quantum", "1"],
    ] {
        let ran = run(&["run"], bank, options, "");
        assert_eq!(ran.status, 0, "{options:?}: {}", ran.stderr);
        assert_eq!(ran.stdout, "statement!refused(240)\nstatement!paid(120)\nstatement!paid(120)\n");
        for line in [
            "  calls: serve 39, account 38, client 35\n",
            "  spawns: client 3, account 1\n",
            "  messages: Bank 39, Reply 3\n",
            "  outputs: statement 3\n",
        ] {
            assert!(ran.stderr.contains(line), "{options:?}: {line:?} in\n{}", ran.stderr);
        }
        assert!(ran.stderr.contains("5 tasks ended"), "{options:?}: {}", ran.stderr);
    }
    assert!(!run(&["run"], bank, &[], "").stderr.contains("counters"));
}

/// `run --inspect <ms>` (W4, the inspector): every so many milliseconds the run is held at
/// its safe points, its tasks go to standard error, and it goes on to its own end.
#[test]
fn inspect_lists_the_tasks_of_a_run_as_it_goes() {
    let file = program(
        "inspect.sl",
        "Ext: out : ch(int)
proc count : +int
count(n) :- if ord::eq(n, 0) then out⟨0⟩ . 0 else (∃m:int) once int::sub(n, 1, m) . count(m) . 0
P₀ = count(5000000) . 0
",
    );
    for options in [&["--inspect", "10"][..], &["--inspect", "10", "--workers", "4"]] {
        let ran = run(&["run"], &file, options, "");
        assert_eq!(ran.status, 0, "{options:?}: {}", ran.stderr);
        assert_eq!(ran.stdout, "out!0\n", "{options:?}");
        let looks = ran.stderr.matches("streamlog: inspect after ").count();
        assert!(looks >= 1, "{options:?}: no inspection in\n{}", ran.stderr);
        assert!(
            ran.stderr.contains("1 task(s)") && ran.stderr.contains("count"),
            "{options:?}: {}",
            ran.stderr
        );
    }
    let ran = run(&["run"], &file, &["--inspect", "0"], "");
    assert_eq!(ran.status, 64, "{}", ran.stderr);
}

/// A run in which every task waits for an input has no safe point to be held at: its tasks are
/// listed all the same, once per wait, with and without eager inputs.
#[test]
fn inspect_lists_the_tasks_of_a_run_that_waits() {
    let file = program(
        "inspect-waiting.kl1",
        ":- ext i : ch(int), o : ch(int).
:- proc echo(+int).
echo(N) :- i ? X, o ! X + N, echo(N + 1).
main :- echo(0).
",
    );
    for options in [&["--inspect", "20"][..], &["--inspect", "20", "--inputs", "eager"]] {
        let mut child = Command::new(env!("CARGO_BIN_EXE_streamlog"))
            .arg("run")
            .arg(&file)
            .args(options)
            .stdin(Stdio::piped())
            .stdout(Stdio::null())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        let mut input = child.stdin.take().unwrap();
        let mut notes = std::io::BufRead::lines(std::io::BufReader::new(child.stderr.take().unwrap()));
        // Each report is awaited before the next input is sent. On a slow machine the time for a look may come
        // before the task waits again: then the run is held on the way, and the next look finds it waiting.
        for n in 0..3 {
            loop {
                let told = notes.next().unwrap().unwrap();
                assert!(
                    told.starts_with("streamlog: inspect after ") && told.ends_with(": 1 task(s)"),
                    "{told}"
                );
                let task = notes.next().unwrap().unwrap();
                if task == "  task 0: receiving on the environment channel `i`, at a receive in `echo`" {
                    break;
                }
                assert!(task.starts_with("  task 0: runnable, at "), "{options:?}: {task}");
            }
            writeln!(input, "i?{n}").unwrap();
        }
        drop(input);
        assert_eq!(child.wait().unwrap().code(), Some(4), "{options:?}");
    }
}

/// The exit status of an exploration is about every run, not only about those whose traces are
/// kept: of two clients one makes the server fail, and one trace is kept.
#[test]
fn an_error_in_a_trace_that_is_not_printed_counts() {
    for bad in [1, 2] {
        let file = program(
            &format!("unprinted-{bad}.kl1"),
            &format!(
                ":- ext out : ch(int).
:- proc serve(+int).
serve(X) :- if X = {bad} then once 1 = 2 else out ! X.
main :- new C : ch(int, 2), spawn send(C, 1), spawn send(C, 2), C ? X, serve(X), C ? _.
:- proc send(+ch(int), +int).
send(C, X) :- C ! X.
"
            ),
        );
        let ran = streamlog(&["ref", "explore", &file, "--traces", "1"], "");
        assert!(ran.stdout.contains("(the first 1)"), "{}{}", ran.stdout, ran.stderr);
        assert_eq!(ran.status, 1, "{}{}", ran.stdout, ran.stderr);
    }
}

/// The messages that a newcomer meets first say what to do.
#[test]
fn the_first_mistakes_are_explained() {
    for (name, text, said) in [
        (
            "no-parameter.kl1",
            ":- proc p().\nmain :- true.\n",
            "a predicate or procedure has at least one parameter",
        ),
        (
            "kept-twice.kl1",
            ":- proc p(prom(int)).\np(F) :- F := 1, F := 2.\nmain :- new A : fut(int), spawn p(A!), wait(A, _).\n",
            "a promise is kept exactly once",
        ),
        (
            "not-any.kl1",
            ":- table r(-int, -int) = {(1, 2)}.\n:- pred q(-int).\nq(X) :- X = 1, not r(X, _).\nmain :- true.\n",
            "define a predicate without this parameter and negate that",
        ),
        ("no-main.kl1", ":- pred q(-int).\nq(1).\n", "in a `.kl1` file `main :- …`"),
    ] {
        let file = program(name, text);
        let out = Command::new(env!("CARGO_BIN_EXE_streamlog")).args(["check", &file]).output().unwrap();
        assert_eq!(out.status.code(), Some(65), "{name}");
        let told = String::from_utf8_lossy(&out.stderr);
        assert!(told.contains(said), "{name}: {told}");
    }
}

/// A declaration that is refused because its name is taken is told once, and not again at each
/// of its clauses. A clause without any declaration is still an error.
#[test]
fn the_clauses_of_a_refused_declaration_bring_no_error_of_their_own() {
    let taken = program(
        "taken.kl1",
        ":- data t = route | other.\n:- pred route(-int).\nroute(1).\nroute(2).\nnone(1).\nmain :- true.\n",
    );
    let out = Command::new(env!("CARGO_BIN_EXE_streamlog")).args(["check", &taken]).output().unwrap();
    let told = String::from_utf8_lossy(&out.stderr);
    assert_eq!(out.status.code(), Some(65), "{told}");
    assert_eq!(told.matches("`route`").count(), 1, "{told}");
    assert!(told.contains("clause for `none`, which is not declared"), "{told}");
}

/// The position in a message about an input is one in the line, not in the value.
#[test]
fn a_refused_input_is_shown_at_its_place_in_the_line() {
    let file = program("place.kl1", ":- ext i : ch(int), o : ch(int).\nmain :- i ? X, o ! X.\n");
    let ran = run(&["run"], &file, &[], "i?x\n  i ?  pair(1,y)\ni 3\n");
    assert_eq!((ran.status, ran.stdout.as_str()), (0, "o!3\n"), "{}", ran.stderr);
    assert!(ran.stderr.contains("`i?x` ignored: 1:3: `x`"), "{}", ran.stderr);
    assert!(ran.stderr.contains("`i ?  pair(1,y)` ignored: 1:13: `y`"), "{}", ran.stderr);
}

/// `run --batches` (C28, 0.3.17): at the end, a line per batch of `@gpu all` requests, with
/// its device, its requests by predicate and why it was formed. Which requests share a
/// batch depends on timing; that every request is in exactly one batch does not.
#[test]
fn batches_are_listed_with_their_requests() {
    let file = program(
        "batches.kl1",
        ":- data node = a | b | c | d.\n\
         :- table edge(-node, -node) = {(a, b), (b, c), (c, d)}.\n\
         :- pred reach(-node, -node).\n\
         reach(X, Y) :- edge(X, Y).\n\
         reach(X, Z) :- edge(X, Y), reach(Y, Z).\n\
         :- ext out : ch(set(node)).\n\
         :- proc ask(+node).\n\
         ask(X) :- S = @gpu all(Y : reach(X, Y)), out ! S.\n\
         main :- spawn ask(a), spawn ask(b), spawn ask(c), spawn ask(d).\n",
    );
    for options in [&["--batches"][..], &["--batches", "--batch", "2", "--flush", "none"]] {
        let ran = run(&["run"], &file, options, "");
        assert_eq!(ran.status, 0, "{options:?}: {}", ran.stderr);
        assert_eq!(ran.stdout.lines().count(), 4, "{options:?}: {}", ran.stdout);
        let lines: Vec<&str> = ran.stderr.lines().filter(|l| l.starts_with("  batch ")).collect();
        assert!(ran.stderr.contains(&format!("streamlog: {} batch(es) of @gpu all requests", lines.len())));
        let mut requests = 0;
        for line in &lines {
            assert!(line.contains(" on cores: "), "{line}");
            let n: usize = line.split(": ").nth(1).unwrap().split(' ').next().unwrap().parse().unwrap();
            assert!(line.contains(&format!("(reach {n})")), "{line}");
            assert!(line.contains(", flushed "), "{line}");
            requests += n;
        }
        assert_eq!(requests, 4, "{options:?}: {}", ran.stderr);
    }
    assert!(!run(&["run"], &file, &[], "").stderr.contains("batch"));
}

/// The deadlock reports of the two machines name each task the same way (0.3.18): by the
/// path by which it came to exist, `0.L` and `0.R` from R-PAR and `s<k>` for the k-th task
/// a task spawned, whatever the schedule. Record and replay (W4) name tasks so too.
#[test]
fn both_machines_name_the_tasks_of_a_deadlock_alike() {
    let file = program(
        "names.kl1",
        ":- ext out : ch(int).\n\
         :- proc waiter(+fut(int)).\n\
         waiter(F) :- wait(F, X), out ! X.\n\
         :- proc twice(+fut(int)).\n\
         twice(F) :- spawn waiter(F), spawn waiter(F), wait(F, _).\n\
         :- proc pass(prom(int), +fut(int)).\n\
         pass(P, G) :- wait(G, X), P := X.\n\
         main :- new F : fut(int), new G : fut(int), (spawn twice(F), pass(F!, G) | pass(G!, F)).\n",
    );
    let names = |stderr: &str| {
        let mut names: Vec<String> = stderr
            .lines()
            .filter_map(|l| l.trim_start().strip_prefix("task "))
            .map(|l| l.split(':').next().unwrap().to_string())
            .collect();
        names.sort();
        names
    };
    for machine in MACHINES {
        for _ in 0..5 {
            let ran = run(machine, &file, &[], "");
            assert_eq!(ran.status, 2, "{machine:?}: {}", ran.stderr);
            assert_eq!(
                names(&ran.stderr),
                ["0.L", "0.L.s0", "0.L.s0.s0", "0.L.s0.s1", "0.R"],
                "{machine:?}: {}",
                ran.stderr
            );
            assert!(
                ran.stderr.contains("cycle: task 0.L → task 0.R → task 0.L"),
                "{machine:?}: {}",
                ran.stderr
            );
        }
    }
}

/// Record and replay (0.3.19, W4): `run --record` writes what the parallel runtime did, and
/// `replay` runs the reference machine along it. Runs that complete, fail, deadlock or wait
/// at the end of their input replay; a record whose events were swapped does not; programs
/// with v0.13's ends and groups replay too (since 0.3.24).
#[test]
fn a_recorded_run_replays_on_the_reference_machine() {
    let examples = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../examples");
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR"));
    let record = dir.join("run.record");
    let record = record.to_str().unwrap();
    let error = program("fails.sl", "Ext: out : ch(int)\nP₀ = out⟨1⟩ . (1 = 2) . out⟨2⟩ . 0\n");
    let deadlock = program(
        "deadlock.kl1",
        ":- proc pass(prom(int), +fut(int)).\n\
         pass(P, G) :- wait(G, X), P := X.\n\
         main :- new F : fut(int), new G : fut(int), (pass(F!, G) | pass(G!, F)).\n",
    );
    let bank = examples.join("bank.kl1");
    let sieve = examples.join("sieve.kl1");
    let ring = examples.join("ring.kl1");
    for (file, input, status) in [
        (bank.to_str().unwrap(), "", 0),
        (sieve.to_str().unwrap(), "limit?30\n", 0),
        (error.as_str(), "", 1),
        (deadlock.as_str(), "", 2),
        (ring.to_str().unwrap(), "", 4),
    ] {
        for _ in 0..3 {
            let ran = run(&["run"], file, &["--record", record], input);
            assert_eq!(ran.status, status, "{file}: {}", ran.stderr);
            let replayed = streamlog(&["replay", file, record], "");
            assert_eq!(replayed.status, 0, "{file}: {}{}", replayed.stdout, replayed.stderr);
            assert!(
                replayed.stdout.starts_with("the run is an execution of the reference machine"),
                "{file}: {}",
                replayed.stdout
            );
        }
    }
    // Two events of a record swapped: the reference machine cannot follow it.
    let ran = run(&["run"], sieve.to_str().unwrap(), &["--record", record], "limit?30\n");
    assert_eq!(ran.status, 0);
    let text = fs::read_to_string(record).unwrap();
    let mut lines: Vec<&str> = text.lines().collect();
    let events: Vec<usize> = (0..lines.len()).filter(|i| lines[*i].contains("primes!")).collect();
    lines.swap(events[0], events[1]);
    fs::write(record, lines.join("\n") + "\n").unwrap();
    let replayed = streamlog(&["replay", sieve.to_str().unwrap(), record], "");
    assert_eq!(replayed.status, 1, "{}", replayed.stdout);
    assert!(replayed.stderr.contains("streamlog: replay failed: "), "{}", replayed.stderr);
    // v0.13's ends, capabilities and groups (C39, 0.3.24): whether a channel is closed or
    // abandoned depends on when tasks drop names; the replay searches for an order.
    let ends = program("ends.sl", "Ext: out : ch(int)\nP₀ = (νc:int, 1) c⁺⟨1⟩ . c⁻(x) . out⟨x⟩ . 0\n");
    let nobody = program("nobody.sl", "Ext: out : ch(int)\nP₀ = (νc:int, 1) c⁺⟨1⟩ . c⁺⟨2⟩ . out⟨0⟩ . 0\n");
    let stream = program(
        "stream.sl",
        "Ext: out : ch(int)
proc prod : +snd(int)
prod(o) :- o⟨1⟩ . o⟨2⟩ . o⟨3⟩ . 0
proc consume : +rcv(int) × +int
consume(i, a) :- on i(x) then (∃b:int) once int::add(a, x, b) . consume(i, b) . 0 else out⟨a⟩ . 0
P₀ = (νc:int, 1) spawn prod(c⁺) . spawn consume(c⁻, 0) . 0
",
    );
    let group = program(
        "group.sl",
        "Ext: outo : ch(std::outcome)
proc try : +int
try(n) :- (n = 1) . 0
P₀ = (νφ:std::outcome) group φ! try(0) . wait φ(o) . outo⟨o⟩ . 0
",
    );
    let hub = examples.join("hub.kl1");
    // The workflow uses the host (its server runs in a group): its replies are inputs.
    let workflow = examples.join("workflow.kl1");
    // The agent of the Outlook (W7): its proposals are the input lines of its file.
    let agent = examples.join("knowledge/agent.kl1");
    let proposals: String = fs::read_to_string(&agent)
        .unwrap()
        .lines()
        .filter_map(|l| l.strip_prefix("% input: "))
        .map(|l| format!("{l}\n"))
        .collect();
    for (file, input, status) in [
        (ends.as_str(), "", 0),
        (nobody.as_str(), "", 1),
        (stream.as_str(), "", 0),
        (group.as_str(), "", 0),
        (hub.to_str().unwrap(), "", 0),
        (workflow.to_str().unwrap(), "", 0),
        (agent.to_str().unwrap(), proposals.as_str(), 0),
    ] {
        for workers in ["1", "4", "16"] {
            for _ in 0..3 {
                let ran = run(&["run"], file, &["--record", record, "--workers", workers], input);
                assert_eq!(ran.status, status, "{file}: {}", ran.stderr);
                let replayed = streamlog(&["replay", file, record], "");
                assert_eq!(
                    replayed.status, 0,
                    "{file}, {workers} workers: {}{}",
                    replayed.stdout, replayed.stderr
                );
                assert!(
                    replayed.stdout.starts_with("the run is an execution of the reference machine"),
                    "{file}: {}",
                    replayed.stdout
                );
            }
        }
    }
}

/// `examples/workflow.kl1` (W7, 0.3.20): a trip booked in steps as a group with a deadline
/// and a compensation, on both machines with the host. The first trip is booked in time
/// and its alarm cancelled, so the run does not wait for that deadline (2 s); the second
/// times out and its hotel is cancelled. The failures are the group's and the host's
/// server's, caught, so the run is error-free.
#[test]
fn the_workflow_meets_its_deadline_or_compensates() {
    let workflow = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../examples/workflow.kl1");
    let once = |machine| {
        let started = std::time::Instant::now();
        let ran = run(machine, workflow.to_str().unwrap(), &[], "");
        let took = started.elapsed();
        assert_eq!(ran.status, 0, "{machine:?}: {}", ran.stderr);
        assert_eq!(
            ran.stdout, "log!booked(\"trip 1\")\nlog!timed_out(\"trip 2\")\nlog!cancelled(\"hotel\")\n",
            "{machine:?}"
        );
        assert!(ran.stderr.contains("caught(fail)"), "{machine:?}: {}", ran.stderr);
        took
    };
    // The first trip's alarm of two seconds is cancelled. On a machine with much to do its task may begin only after both
    // steps are confirmed: the judge's `cancel` finds no alarm then, and the run waits for the one that comes.
    for machine in MACHINES {
        let took: Vec<_> =
            (0..5).map(|_| once(machine)).take_while(|took| took.as_millis() >= 1900).collect();
        assert!(took.len() < 5, "{machine:?}: the runs took {took:?}");
    }
}

/// A client of the host removed with its group while its reply is still to come (0.4.3):
/// the other clients keep the host. Until then the server's reply to nobody failed the
/// server, and every later request waited for a server that had gone. In each round a
/// member of a group fails while three others ask the host without end; after it the
/// program asks again.
#[test]
fn a_client_removed_while_it_waits_leaves_the_host_to_the_others() {
    let file = program(
        "removed.kl1",
        ":- include(host).
:- ext out : ch(int).
:- proc asker(+snd(host::message)).
asker(K) :- host::random(K, 5, _), asker(K).
:- proc sleeper(+snd(host::message)).
sleeper(K) :- new D : fut(int), host::after(K, 60, D!), wait(D, _), 1 = 2.
:- proc breaker(+snd(host::message), +int).
breaker(K, Ms) :- new D : fut(int), host::after(K, Ms, D!), wait(D, _), 1 = 2.
:- proc crowd(+snd(host::message), +int).
crowd(K, Ms) :- spawn asker(K), spawn asker(K), spawn sleeper(K), breaker(K, Ms).
:- proc rounds(+snd(host::message), +int).
rounds(K, N) :-
    if N = 0 then true
    else new W : fut(std::outcome), group W! crowd(K, N), wait(W, _),
        host::now(K, _), out ! N, rounds(K, N - 1).
main :- host::start(K), rounds(K, 4), new D : fut(int), host::after(K, 80, D!), wait(D, _), out ! 0.
",
    );
    for machine in MACHINES {
        for options in [&["--seed", "1"][..], &["--seed", "1", "--inputs", "eager"]] {
            let ran = run(machine, &file, options, "");
            assert_eq!(ran.status, 0, "{machine:?} {options:?}: {}", ran.stderr);
            assert_eq!(ran.stdout, "out!4\nout!3\nout!2\nout!1\nout!0\n", "{machine:?} {options:?}");
            // The replies to the clients that were gone.
            assert!(ran.stderr.contains("caught(closed)"), "{machine:?} {options:?}: {}", ran.stderr);
        }
    }
}

/// Relation values on the device (0.3.37): under `--device`, a relation instance is
/// computed on that device, and without it on `cores`; on `rows` by the machine's own evaluator on the CPU. The exposure service of
/// the examples at 512 hosts: its trace was established by the joins, with the dense plan
/// off. At 128 hosts the CPU's evaluator, which knows no dense plan, gives what the device gives. Its questions are a search each (1.0.0-beta.16).
/// If it counts the pairs of the closure instead, it needs all of that, and has it by the dense plan, as soon as its domain is large enough.
#[test]
fn relation_values_are_computed_on_the_device_and_their_closures_by_the_dense_plan() {
    let file = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../examples/knowledge/exposure.kl1");
    let text = std::fs::read_to_string(&file).expect("the example");
    let file = file.to_str().expect("a UTF-8 path");
    let counted = |file: &str, options: &[&str], input: &str, expected: &str, computed: [&str; 2]| {
        let ran = run(&["run"], file, options, input);
        assert_eq!((ran.status, ran.stdout.as_str()), (0, expected), "{options:?} {input}\n{}", ran.stderr);
        // What the choice of a plan for a search depends on, the threads among it, is another one on every machine.
        let line = ran.stderr.lines().find(|line| line.starts_with("streamlog: relation instances: "));
        let line = line.unwrap_or_else(|| panic!("{}", ran.stderr));
        assert!(computed.iter().all(|part| line.contains(part)), "{line}");
        assert!(line.ends_with("0 followed from the one before, 0 on the CPU"), "{line}");
    };
    let large = "net?run(8, 64, 20, 3, 1)\n";
    let trace = "beat!seen(1,384,512)\nbeat!seen(2,384,0)\nbeat!seen(3,384,448)\ndone!3\n";
    let on_cores = ["6 computed on the device `cores` (", "6 from a part of a recursion below)"];
    counted(file, &["--device", "cores", "--counters"], large, trace, on_cores);
    let small = "net?run(8, 16, 20, 4, 1)\n";
    let trace = "beat!seen(1,96,16)\nbeat!seen(2,96,112)\nbeat!seen(3,96,112)\nbeat!seen(4,112,0)\ndone!4\n";
    let on_cores = ["8 computed on the device `cores` (", "8 from a part of a recursion below)"];
    counted(file, &["--counters"], small, trace, on_cores);
    counted(file, &["--device", "cores", "--counters"], small, trace, on_cores);
    // Every pair counts: the closure of each round is read by both questions.
    let (one, all) = ("N = count{X | exposed(P, I, X)}", "N = count{X, Y | reach(P, I, X, Y)}");
    assert_eq!(text.matches(one).count(), 1);
    let pairs = program("exposure-pairs.kl1", &text.replace(one, all));
    // At 512 hosts the evaluator on the CPU would take half a minute.
    for (input, rounds, other) in [(small, 4, "rows"), (large, 3, "cpu")] {
        let expected = run(&["run"], &pairs, &["--device", other], input);
        assert_eq!(expected.status, 0, "{}", expected.stderr);
        let computed = format!("{} computed on the device `cores` ({rounds} by the dense plan", 2 * rounds);
        let from = "0 from a part of a recursion below)";
        counted(&pairs, &["--counters"], input, &expected.stdout, [&computed, from]);
    }
    let on_rows = run(&["run"], file, &["--device", "rows"], small);
    assert_eq!((on_rows.status, on_rows.stdout.as_str()), (0, trace), "{}", on_rows.stderr);
    // Two instances of one predicate in one evaluation, each a predicate of its own.
    let two = program(
        "two-instances.kl1",
        ":- data node = a | b | c | d.\n:- ext out : ch(set(node)).\n\
         :- pred has(+set(node), -node).\nhas(S, X) :- member(X, S).\n\
         :- pred both(+set(node), +set(node), -node).\nboth(S, T, X) :- has(S, X), has(T, X).\n\
         main :- A = @gpu all(X : both({b, c}, {a, b}, X)), out ! A.\n",
    );
    for (machine, options) in
        [(&["ref", "run"][..], &[][..]), (&["run"], &[]), (&["run"], &["--device", "cores"])]
    {
        let ran = run(machine, &two, options, "");
        assert_eq!(
            (ran.status, ran.stdout.as_str()),
            (0, "out!{b}\n"),
            "{machine:?} {options:?}\n{}",
            ran.stderr
        );
    }
}

/// A service whose graph changes a little from round to round (1.0.0-beta.14): from the fifth set on the engine corrects the relations of the
/// last one, with a closure, a negated call and a count over them, and the events are those of `rows`, where the machine's own evaluator computes
/// every set anew.
#[test]
fn a_graph_that_changes_a_little_is_followed_from_set_to_set() {
    // Forty chains of eight links.
    let links: Vec<String> = (0..360).filter(|n| n % 9 != 8).map(|n| format!("({n}, {})", n + 1)).collect();
    let links = links.join(", ");
    let file = program(
        "followed.kl1",
        &format!(
            ":- data answer = round(int, set(int), set(int), set(pair(int, int))).
:- ext out : ch(answer).
:- table edge(-int, -int) = {{{links}}}.
:- pred link(+set(pair(int, int)), -int, -int).
link(E, X, Y) :- member(pair(X, Y), E).
link(E, X, Y) :- member(pair(X, Z), E), link(E, Z, Y).
:- pred leaves(+set(pair(int, int)), -int).
leaves(E, X) :- member(pair(X, _), E).
:- pred ends(+set(pair(int, int)), -int).
ends(E, Y) :- member(pair(_, Y), E), not leaves(E, Y).
:- pred far(+set(pair(int, int)), -int, -int).
far(E, X, N) :- leaves(E, X), N = count{{Y | link(E, X, Y)}}, N > 8.
:- proc serve(+int, +set(pair(int, int))).
serve(R, E) :-
    if R > 0 then
        A = @gpu all(Y : link(E, 3, Y)), B = @gpu all(Y : ends(E, Y)), C = @gpu all(pair(X, N) : far(E, X, N)),
        out ! round(R, A, B, C),
        once set::insert(pair(R * 9 - 1, R * 9), E, E1), once set::insert(pair(R * 20, R * 20 + 1), {{}}, D), once set::diff(E1, D, E2),
        serve(R - 1, E2)
    else true.
main :- E = tabled all(pair(X, Y) : edge(X, Y)), serve(12, E).
"
        ),
    );
    let expected = run(&["run"], &file, &["--device", "rows"], "");
    assert_eq!((expected.status, expected.stdout.lines().count()), (0, 12), "{}", expected.stderr);
    for options in
        [&["--counters"][..], &["--device", "xpu", "--counters"], &["--workers", "1", "--counters"]]
    {
        let ran = run(&["run"], &file, options, "");
        assert_eq!((ran.status, &ran.stdout), (0, &expected.stdout), "{options:?}\n{}", ran.stderr);
        let counted = "), 24 followed from the one before, 0 on the CPU\n";
        assert!(ran.stderr.contains(counted), "{options:?}\n{}", ran.stderr);
    }
    // Three tables joined below the recursion, and two questions about each set: the first four sets of each are computed.
    let file = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../examples/knowledge/exposure.kl1");
    let file = file.to_str().expect("a UTF-8 path");
    let network = "net?run(120, 3, 60, 12, 1)\n";
    let expected = run(&["run"], file, &["--device", "rows"], network);
    let ran = run(&["run"], file, &["--counters"], network);
    assert_eq!((ran.status, &ran.stdout), (0, &expected.stdout), "{}", ran.stderr);
    assert!(ran.stderr.contains("), 16 followed from the one before, 0 on the CPU\n"), "{}", ran.stderr);
}

/// Numbers beyond the 32 bits of a device, where a rule names one: as the result of a computation, as a sum, in a head. What a device cannot
/// tell the CPU computes, and the answers are those of the reference machine. (Until 1.0.0-beta.13 the device passed over such rules: no row.)
#[test]
fn a_number_beyond_the_codes_of_a_device_is_left_to_the_cpu() {
    let links =
        (0..360).filter(|n| n % 9 != 8).map(|n| format!("({n}, {})", n + 1)).collect::<Vec<_>>().join(", ");
    let file = program(
        "beyond.kl1",
        &format!(
            ":- ext out : ch(set(int)).
:- table t(-int) = {{(-1), (0), (5)}}.
:- table u(-int) = {{(1), (2000000000), (2000000001), (999999998)}}.
:- table edge(-int, -int) = {{{links}}}.
:- pred least(-int).
least(X) :- t(X), int::sub(X, -2147483648, 2147483647).
:- pred five(-int).
five(X) :- t(X), int::mul(X, 1000000000, 5000000000).
:- pred all_of(-int).
all_of(X) :- u(X), 5000000000 = sum{{Y | u(Y)}}.
:- pred five_of(+set(int), -int).
five_of(E, X) :- member(X, E), int::mul(X, 1000000000, 5000000000).
:- pred sum_of(+set(int), -int).
sum_of(E, X) :- member(X, E), 5000000000 = sum{{Y | member(Y, E)}}.
:- pred path(+set(pair(int, int)), -int, -int).
path(E, X, Y) :- member(pair(X, Y), E).
path(E, 3000000000, 5) :- member(pair(_, 5), E).
path(E, X, Y) :- member(pair(X, Z), E), path(E, Z, Y).
main :- T = tabled all(X : t(X)), U = tabled all(X : u(X)), E = tabled all(pair(X, Y) : edge(X, Y)),
    A = @gpu all(X : least(X)), out ! A, B = @gpu all(X : five(X)), out ! B, C = @gpu all(X : all_of(X)), out ! C,
    D = @gpu all(X : five_of(T, X)), out ! D, F = @gpu all(X : sum_of(U, X)), out ! F,
    G = @gpu all(Y : path(E, 3000000000, Y)), out ! G.
"
        ),
    );
    let all = "out!{1,999999998,2000000000,2000000001}\n";
    let expected = format!("out!{{-1}}\nout!{{5}}\n{all}out!{{5}}\n{all}out!{{5}}\n");
    let reference = run(&["ref", "run"], &file, &[], "");
    assert_eq!((reference.status, &reference.stdout), (0, &expected), "{}", reference.stderr);
    for device in available() {
        let ran = run(&["run"], &file, &["--device", &device], "");
        assert_eq!((ran.status, &ran.stdout), (0, &expected), "{device}: {}", ran.stderr);
    }
}
