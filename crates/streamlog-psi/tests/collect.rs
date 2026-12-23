//! What the replay drops from the states of the reference machine (`streamlog_psi::collect`)
//! changes nothing: on generated programs a state that is collected after every step, one
//! collected now and then and one never collected go through the same steps side by side.

use streamlog_check::elaborate;
use streamlog_core::{Program, Term};
use streamlog_gen::{Rng, concurrent_program, concurrent_v013};
use streamlog_psi::collect::{collect, store_size};
use streamlog_psi::machine::held_names;
use streamlog_psi::{Enabled, Machine, Rule, State, validate};
use streamlog_syntax::load_formal;

fn runs() -> u64 {
    std::env::var("STREAMLOG_PROPERTY_RUNS").ok().and_then(|s| s.parse().ok()).unwrap_or(150)
}

fn load(src: &str) -> Program {
    let mut prog = load_formal(src).unwrap_or_else(|d| panic!("{d:?}\n{src}"));
    elaborate(&mut prog).unwrap_or_else(|e| panic!("{e:?}\n{src}"));
    prog
}

fn collected(s: &State) -> State {
    let mut s = s.clone();
    collect(&mut s);
    s
}

/// Runs the program by a random schedule, up to 400 steps, and returns the sizes of the
/// store at the end, not collected and collected.
fn side_by_side(prog: &Program, rng: &mut Rng, what: &str) -> (usize, usize) {
    let machine = Machine::new(prog).unwrap();
    let mut whole = machine.initial();
    let (mut always, mut sometimes) = (whole.clone(), whole.clone());
    for step in 0..400 {
        let what = format!("{what}, step {step}");
        // The same steps are open, and the same choice at a send on an abandoned channel.
        let open = machine.enabled_all(&whole);
        assert_eq!(open, machine.enabled_all(&always), "{what}");
        assert_eq!(machine.halt(&whole), machine.halt(&always), "{what}");
        let mut ways: Vec<(usize, Option<Rule>)> = Vec::new();
        for (i, (id, e)) in open.iter().enumerate() {
            let rules = machine.alternatives(&whole, id);
            assert_eq!(rules, machine.alternatives(&always, id), "{what}: task {id}");
            ways.extend(rules.into_iter().map(|r| (i, Some(r))));
            if matches!(e, Enabled::Input(_)) {
                ways.push((i, None));
            }
        }
        if ways.is_empty() {
            break;
        }
        let (i, rule) = ways[rng.below(ways.len())];
        let id = &open[i].0;
        let input = Term::int(step as i64);
        let take = |s: &mut State| {
            let before = held_names(s);
            let fired = match rule {
                Some(rule) => machine.step_with(s, id, rule),
                None => machine.step(s, id, Some(&input)),
            };
            // Whether the step drops a name for good, by which the replay defers steps.
            (fired.unwrap_or_else(|e| panic!("{what}: {e}")), !before.is_subset(&held_names(s)))
        };
        let shown = take(&mut whole);
        assert_eq!(shown, take(&mut always), "{what}");
        assert_eq!(shown, take(&mut sometimes), "{what}");
        collect(&mut always);
        if rng.below(5) == 0 {
            collect(&mut sometimes);
        }
        // When a state was collected before does not show in it: equal states stay equal.
        assert_eq!(collected(&whole), always, "{what}");
        assert_eq!(collected(&sometimes), always, "{what}");
        validate(&machine, &always).unwrap_or_else(|why| panic!("{what}: {why}"));
    }
    (store_size(&whole), store_size(&always))
}

#[test]
fn a_collected_state_goes_on_as_the_whole_one() {
    let (mut whole, mut left) = (0, 0);
    for seed in 0..runs() {
        for (kind, src) in [
            ("v0.13", concurrent_v013(&mut Rng::new(seed), 4 + (seed % 14) as usize)),
            ("v0.12", concurrent_program(&mut Rng::new(seed), 4 + (seed % 14) as usize)),
        ] {
            let prog = load(&src);
            for schedule in 0..4 {
                let what = format!("{kind}, seed {seed}, schedule {schedule}");
                let sizes = side_by_side(&prog, &mut Rng::new(10_000 * schedule + seed), &what);
                whole += sizes.0;
                left += sizes.1;
            }
        }
    }
    println!("{whole} channels, futures and types at the ends of the runs, {left} after collecting");
    assert!(4 * left < whole, "{left} of {whole} stay");
}

/// The future of a group that nobody waits for is out of every task's reach, and the group
/// still resolves it.
#[test]
fn the_future_of_a_group_nobody_waits_for_stays() {
    let prog = load(
        "Ext: out : ch(int)
proc work : +int
work(n) :- (∃m:int) once int::add(n, 1, m) . out⟨m⟩ . (m = 1) . 0
P₀ = (νw:std::outcome) group w! work(1) . (νv:std::outcome) group v! work(0) . 0
",
    );
    for schedule in 0..20 {
        let (_, left) = side_by_side(&prog, &mut Rng::new(schedule), &format!("schedule {schedule}"));
        assert_eq!(left, 0);
    }
}

/// A channel whose receive end only an unreachable future still names is abandoned, but not
/// plainly (§3.3, v0.13.2): a send on it may fail and may go through. So that future stays.
#[test]
fn a_value_out_of_reach_that_names_a_channel_in_reach_stays() {
    let prog = load(
        "data two = two(rcv(int), rcv(int))
Ext: out : ch(int)
P₀ = (νc:int, 1) (νd:int, 1) (νφ:two) (νψ:int) φ! := two(c⁻, d⁻) . ψ! := 3 . c⁺⟨1⟩ . out⟨1⟩ . 0
",
    );
    let machine = Machine::new(&prog).unwrap();
    let mut s = machine.initial();
    let id = s.tasks.keys().next().unwrap().clone();
    for _ in 0..6 {
        machine.step(&mut s, &id, None).unwrap();
    }
    assert_eq!((s.mailboxes.len(), s.futures.len()), (2, 2));
    // The future that holds 3 goes. Nobody can reach the other channel either, but the value
    // that stays names it, so it stays for the value's type.
    assert!(collect(&mut s).is_empty());
    assert_eq!((s.mailboxes.len(), s.futures.len()), (2, 1));
    validate(&machine, &s).unwrap();
    assert_eq!(machine.alternatives(&s, &id), [Rule::SendGone, Rule::Send]);
    machine.step_with(&mut s, &id, Rule::Send).unwrap();
    // The send was the last use of the channel.
    assert_eq!(collect(&mut s).len(), 2);
    assert_eq!((s.mailboxes.len(), s.futures.len()), (0, 0));
}
