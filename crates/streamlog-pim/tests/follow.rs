//! Instances that are followed from one set to the next (`streamlog_delta::follow`): the answers are those of an engine that computes each of
//! them anew, whatever comes and goes, and following begins, ends and lets go of the sets when it should.

use std::collections::BTreeSet;
use std::sync::Arc;
use std::sync::atomic::Ordering::SeqCst;
use streamlog_core::{Program, Symbol, Term};
use streamlog_delta::conformance::Rng;
use streamlog_delta::{
    Arg, ColumnEngine, Cores, Cpu, Demand, Device, Engine, Follow, Host, Parallel, Request, RowEngine,
};

mod graphs;
use graphs::*;

type Arcs = BTreeSet<(String, String)>;

/// The sets of a service: they change a little from question to question, and now and then altogether.
struct Service {
    nodes: usize,
    arcs: Arcs,
}

impl Service {
    fn new(rng: &mut Rng, nodes: usize, arcs: usize) -> Service {
        let mut service = Service { nodes, arcs: Arcs::new() };
        service.arcs = (0..arcs).map(|_| service.arc(rng)).collect();
        service
    }

    fn node(&self, rng: &mut Rng) -> String {
        let n = rng.below(self.nodes);
        // Some of them are in a zone.
        ["b", "d", "f", "x9"].get(n).map_or_else(|| format!("n{n:03}"), |name| name.to_string())
    }

    fn arc(&self, rng: &mut Rng) -> (String, String) {
        (self.node(rng), self.node(rng))
    }

    fn change(&mut self, rng: &mut Rng, arcs: usize) {
        for _ in 0..arcs {
            if rng.below(2) == 0 {
                self.arcs.insert(self.arc(rng));
            } else if let Some(arc) = self.arcs.iter().nth(rng.below(self.arcs.len().max(1))).cloned() {
                self.arcs.remove(&arc);
            }
        }
    }

    fn set(&self, prog: &Program) -> Term {
        arcs(prog, &self.arcs.iter().cloned().collect::<Vec<_>>())
    }
}

/// An engine as programs have it: it follows sets as it sees fit, and looks for parts.
fn auto<D: Device>(device: D, prog: &Program) -> (ColumnEngine<D>, Arc<Counted>) {
    let (engine, counted) = engine_on(device, prog);
    (engine.following(Follow::Auto), counted)
}

/// Long rows of sets, each asked about in several ways; two rows side by side, and one that is left and taken up again.
#[test]
fn answers_are_those_of_an_engine_that_computes_every_set_anew() {
    let prog = program(SOURCE);
    let (mut followed, mut answered) = (0, 0);
    for seed in 0..5 {
        let rng = &mut Rng::new(seed);
        let (on_cores, _) = auto(Cores::with(3, 1), &prog);
        let (on_host, _) = auto(Parallel(Host), &prog);
        let always = engine_on(Cpu, &prog).0.following(Follow::Always).by_demand(Demand::Always);
        let anew = engine_on(Cores::with(3, 1), &prog).0.by_demand(Demand::Never);
        let nodes = 240 + rng.below(80);
        let many = nodes + 40 + rng.below(30);
        let mut services = [Service::new(rng, nodes, many), Service::new(rng, nodes, many)];
        let mut sets = services.each_ref().map(|service| service.set(&prog));
        let mut older = sets[0].clone();
        for step in 0..60 {
            let which = usize::from(rng.below(4) == 0);
            match rng.below(30) {
                0 => services[which] = Service::new(rng, nodes, many),
                1 => services[which].change(rng, 60),
                n => services[which].change(rng, 1 + n % 3),
            }
            if rng.below(6) == 0 {
                older = sets[which].clone();
            }
            sets[which] = services[which].set(&prog);
            let few = |rng: &mut Rng| {
                Term::set((0..1 + rng.below(3)).map(|_| string(&services[0].node(rng))).collect())
            };
            // Mostly the questions of a program: the same ones about every set.
            let batch: Vec<Request> = (0..1 + rng.below(3))
                .map(|_| {
                    let s = if rng.below(8) == 0 { &older } else { &sets[which] };
                    match rng.below(5) {
                        0 | 1 => one(s, &services[0].node(rng), rng.below(2)),
                        2 => {
                            let pred = ["size", "reach"][rng.below(2)];
                            request(rng, pred, [s; 4])
                        }
                        _ => {
                            let pred = ["from", "lost", "zoned", "both", "level"][rng.below(5)];
                            let q = few(rng);
                            let q =
                                if pred == "level" { Term::set(vec![Term::int(1), Term::int(2)]) } else { q };
                            request(rng, pred, [s, &sets[0], &q, &q])
                        }
                    }
                })
                .collect();
            let expected = anew.evaluate(&batch).unwrap();
            for engine in [&on_cores as &dyn Engine, &on_host, &always] {
                let found = engine.evaluate(&batch).unwrap();
                assert_eq!(found, expected, "seed {seed}, step {step}: {batch:?}");
            }
            answered += batch.len();
        }
        for computed in [&on_cores as &dyn Engine, &on_host].map(|engine| engine.instances_computed()) {
            assert_eq!(computed.on_cpu, 0);
            followed += computed.followed;
        }
        assert!(always.instances_computed().followed > 50, "seed {seed}: {:?}", always.instances_computed());
    }
    eprintln!("{answered} questions; {followed} sets followed on two engines");
    assert!(followed > 100, "{followed}");
}

/// The first four sets of a row are computed; from the fifth on each is followed from the one before, for every way of asking.
#[test]
fn the_fifth_set_of_a_row_is_followed() {
    let prog = program(SOURCE);
    let (engine, counted) = auto(Cores::with(3, 1), &prog);
    let rng = &mut Rng::new(3);
    let mut service = Service::new(rng, 300, 330);
    let reference = engine_on(Cpu, &prog).0.by_demand(Demand::Never);
    for k in 0..12 {
        let s = service.set(&prog);
        let name = service.node(rng);
        let questions = [one(&s, &name, 0), request(&mut Rng::new(1), "size", [&s; 4]), one(&s, &name, 1)];
        for question in &questions {
            let batch = std::slice::from_ref(question);
            assert_eq!(engine.evaluate(batch).unwrap(), reference.evaluate(batch).unwrap(), "set {k}");
        }
        let computed = engine.instances_computed();
        assert_eq!(computed.followed, 2 * (k as usize).saturating_sub(3), "`reach` and `size`, set {k}");
        if k > 4 {
            assert_eq!(engine.sets_followed(), 2);
        }
        service.change(rng, 2);
    }
    // The rules were asked for while sets were computed, and once for each of the three ways of asking.
    let ruled = counted.ruled.load(SeqCst);
    assert!(ruled < 18, "{ruled}");
    // Another graph is no change of this one, and a small one is not worth it.
    let before = engine.instances_computed();
    let other = Service::new(rng, 300, 330).set(&prog);
    engine.evaluate(&[one(&other, "n001", 0)]).unwrap();
    let few = arcs(&prog, &[("a".into(), "b".into())]);
    engine.evaluate(&[one(&few, "a", 0)]).unwrap();
    let after = engine.instances_computed();
    assert_eq!((after.followed, after.on_device), (before.followed, before.on_device + 2));
    // And the row goes on where it was left.
    engine.evaluate(&[one(&service.set(&prog), "n001", 0)]).unwrap();
    assert_eq!(engine.instances_computed().followed, before.followed + 1);
}

/// A row holds the last set that was asked about, and no other one.
#[test]
fn a_row_holds_its_last_set_alone() {
    let prog = program(SOURCE);
    let (engine, _) = auto(Cpu, &prog);
    let rng = &mut Rng::new(8);
    let mut service = Service::new(rng, 200, 300);
    let mut sets = Vec::new();
    for _ in 0..8 {
        service.change(rng, 1);
        let set = service.set(&prog);
        engine.evaluate(&[one(&set, "n001", 0)]).unwrap();
        let Term::Set(elements) = &set else { unreachable!("a set") };
        sets.push(elements.downgrade());
    }
    let held: Vec<usize> = sets.iter().map(|set| usize::from(set.is_held())).collect();
    assert_eq!(held, [0, 0, 0, 0, 0, 0, 0, 1]);
    // Four rows at most: with a fifth one the one left longest ago goes.
    let others: Vec<Term> = (0..4).map(|_| Service::new(rng, 200, 300).set(&prog)).collect();
    others.iter().for_each(|set| drop(engine.evaluate(&[one(set, "n001", 0)]).unwrap()));
    assert!(!sets[7].is_held());
}

/// A program that goes back and forth between sets that it holds: each is computed once and kept, and not corrected again and again.
#[test]
fn sets_that_come_back_are_kept() {
    let prog = program(SOURCE);
    let (engine, _) = auto(Cores::with(3, 1), &prog);
    let rng = &mut Rng::new(5);
    let mut service = Service::new(rng, 300, 330);
    let mut versions: Vec<Term> = Vec::new();
    for _ in 0..3 {
        service.change(rng, 2);
        versions.push(service.set(&prog));
    }
    let ask = |set: &Term| engine.evaluate(&[request(&mut Rng::new(1), "size", [set; 4])]).unwrap();
    let first: Vec<_> = versions.iter().map(&ask).collect();
    for k in 0..30 {
        assert_eq!(ask(&versions[k % 3]), first[k % 3]);
    }
    let computed = engine.instances_computed();
    assert_eq!((computed.on_device, computed.followed), (3, 0), "{computed:?}");
    // A row that is followed goes on beside them; and a set of it that comes back is computed, once.
    let mut held = Vec::new();
    for _ in 0..8 {
        service.change(rng, 2);
        held.push(service.set(&prog));
        ask(held.last().unwrap());
        ask(&versions[0]);
    }
    let before = engine.instances_computed();
    assert!(before.followed >= 3, "{before:?}");
    (0..5).for_each(|_| drop(ask(&held[6])));
    let after = engine.instances_computed();
    assert_eq!((after.on_device, after.followed), (before.on_device + 1, before.followed));
    // One that was computed is read as long as the program holds it, however many sets came after it.
    let answer = ask(&held[6]);
    let others: Vec<Term> = (0..20).map(|_| service.set(&prog)).collect();
    others.iter().for_each(|set| drop(ask(set)));
    let before = engine.instances_computed();
    assert_eq!(ask(&held[6]), answer);
    let after = engine.instances_computed();
    assert_eq!((after.on_device, after.followed), (before.on_device, before.followed));
}

/// What is held only to be quicker goes when memory is short, and when nobody has the sets any more and other sets were asked about
/// for a while; the answers are the same after it.
#[test]
fn what_is_held_is_given_back() {
    let prog = program(SOURCE);
    let (engine, _) = auto(Cpu, &prog);
    let rng = &mut Rng::new(21);
    let mut service = Service::new(rng, 300, 330);
    let mut follow = |service: &mut Service| -> Term {
        let mut set = service.set(&prog);
        for _ in 0..8 {
            service.change(rng, 1);
            set = service.set(&prog);
            engine.evaluate(&[one(&set, "n001", 0)]).unwrap();
        }
        assert_eq!(engine.sets_followed(), 1);
        set
    };
    let weak = |set: &Term| if let Term::Set(set) = set { set.downgrade() } else { unreachable!("a set") };
    let set = follow(&mut service);
    let last = weak(&set);
    drop(set);
    assert!(last.is_held());
    engine.spare();
    assert_eq!((engine.sets_followed(), last.is_held()), (0, false));

    let set = follow(&mut service);
    let other = arcs(&prog, &[("a".into(), "b".into())]);
    let ask_others = || (0..200).for_each(|_| drop(engine.evaluate(&[one(&other, "a", 0)]).unwrap()));
    // `size` is another predicate; the rows of `reach` rest.
    let of_size =
        || (0..200).for_each(|_| drop(engine.evaluate(&[request(&mut Rng::new(1), "size", [&other; 4])])));
    of_size();
    assert_eq!(engine.sets_followed(), 1, "the program still has the set");
    let last = weak(&set);
    drop(set);
    ask_others();
    of_size();
    assert_eq!((engine.sets_followed(), last.is_held()), (0, false));
}

/// A program that goes through many short rows of sets pays for one attempt, not for one in each.
#[test]
fn short_rows_are_not_made_anew_each_time() {
    let prog = program(SOURCE);
    let (engine, counted) = auto(Cores::with(3, 1), &prog);
    let rng = &mut Rng::new(31);
    let mut asked = 0;
    for _ in 0..12 {
        let mut service = Service::new(rng, 300, 330);
        for _ in 0..5 {
            service.change(rng, 1);
            engine.evaluate(&[request(&mut Rng::new(1), "size", [&service.set(&prog); 4])]).unwrap();
            asked += 1;
        }
    }
    let computed = engine.instances_computed();
    assert_eq!(computed.on_device + computed.followed, asked);
    let attempts = counted.ruled.load(SeqCst) - computed.on_device;
    assert_eq!(attempts, 1, "{computed:?}");
}

/// Changes that touch too much are given up, and tried again later and later; the answers stay right.
#[test]
fn what_does_not_pay_is_given_up() {
    let prog = program(SOURCE);
    let (engine, counted) = auto(Cores::with(3, 1), &prog);
    let reference = engine_on(Cores::with(3, 1), &prog).0.by_demand(Demand::Never);
    // A ring of 900 nodes that is cut and closed again: every node loses and gains half of what it reaches.
    let names: Vec<String> = (0..900).map(|i| format!("r{i:03}")).collect();
    let ring: Vec<(String, String)> =
        (0..900).map(|i| (names[i].clone(), names[(i + 1) % 900].clone())).collect();
    for k in 0..44 {
        let cut = (37 * k) % 900;
        let pairs: Vec<_> =
            ring.iter().enumerate().filter(|(i, _)| *i != cut).map(|(_, p)| p.clone()).collect();
        let s = arcs(&prog, &pairs);
        let batch = [request(&mut Rng::new(1), "size", [&s; 4])];
        assert_eq!(engine.evaluate(&batch).unwrap(), reference.evaluate(&batch).unwrap(), "cut {k}");
    }
    let computed = engine.instances_computed();
    // The rules were asked for once for each set, and once for each attempt: with the fifth set, and after 32 more.
    assert_eq!((computed.on_device, computed.followed), (44, 0), "{computed:?}");
    assert_eq!(counted.ruled.load(SeqCst), 44 + 2);
}

/// Two instances of one predicate over equal sets are one relation, over others two: a row of sets does not go from the one to the other.
#[test]
fn equal_sets_are_told_from_others() {
    let prog = program(SOURCE);
    let rng = &mut Rng::new(11);
    let mut service = Service::new(rng, 120, 280);
    let anew = engine_on(Cores::with(3, 1), &prog).0.by_demand(Demand::Never);
    for follow in [Follow::Auto, Follow::Always] {
        let engine = engine_on(Cpu, &prog).0.following(follow);
        for k in 0..24 {
            let s = service.set(&prog);
            if k % 3 != 0 {
                service.change(rng, 1);
            }
            // The same set, an equal one in another place, or one that differs.
            let t = if k / 4 % 2 == 1 { s.clone() } else { service.set(&prog) };
            let batch = [request(&mut Rng::new(k), "both", [&s, &t, &s, &s])];
            assert_eq!(engine.evaluate(&batch).unwrap(), anew.evaluate(&batch).unwrap(), "{follow:?}, {k}");
        }
        // (To follow both closures of such a graph takes longer than to compute them.)
        let computed = engine.instances_computed();
        assert!(follow == Follow::Auto || computed.followed > 10, "{computed:?}");
    }
}

/// Several threads ask about rows of sets of their own at the same time; who finds the relations in use computes the instance.
#[test]
fn threads_do_not_wait_for_each_other() {
    let prog = program(SOURCE);
    let (engine, _) = auto(Cores::with(3, 1), &prog);
    std::thread::scope(|scope| {
        for t in 0..4 {
            let (engine, prog) = (&engine, &prog);
            scope.spawn(move || {
                let rng = &mut Rng::new(100 + t);
                let reference = engine_on(Cpu, prog).0.by_demand(Demand::Never);
                let mut service = Service::new(rng, 150, 280);
                for k in 0..15 {
                    let s = service.set(prog);
                    let mut request = one(&s, &service.node(rng), 0);
                    if k % 5 == 4 {
                        request = Request {
                            args: vec![Arg::Const(s.clone()), Arg::Var(1)],
                            project: vec![1],
                            pred: Symbol::new("size"),
                            template: None,
                        };
                    }
                    let batch = [request];
                    assert_eq!(engine.evaluate(&batch).unwrap(), reference.evaluate(&batch).unwrap());
                    service.change(rng, 1);
                }
            });
        }
    });
    assert!(engine.instances_computed().followed > 0);
}

/// What random programs found (2026-12-29), each over a row of sets, against the machine's own evaluation. A number that has no code on a device,
/// in the sets, in a head and in a question; an aggregate whose result is a variable of its group, and one over a relation without columns.
#[test]
fn what_random_programs_found_stays_right() {
    let source = "
        :- data link = link(int, int).
        :- pred path(+set(link), -int, -int).
        path(E, X, Y) :- member(link(X, Y), E).
        path(E, 3000000000, 5) :- member(link(_, 5), E).
        path(E, X, Y) :- member(link(X, Z), E), path(E, Z, Y).
        :- pred far(+set(link), -int, -int).
        far(E, X, Y) :- member(link(X, Y), E).
        far(E, X, Y) :- member(link(X, Z), E), far(E, Z, Y).
        :- pred own(+set(link), -int).
        own(E, N) :- member(link(_, N), E), N = count{X | far(E, X, N)}.
        :- pred seven(+set(link)).
        seven(E) :- member(link(7, _), E).
        :- pred one(+set(link), -int).
        one(E, N) :- N = count{ | seven(E)}.
        :- ext out : ch(int).
        main :- A = @gpu all(Y : path({}, 1, Y)), B = @gpu all(Y : far({}, 1, Y)), C = @gpu all(N : own({}, N)),
            D = @gpu all(N : one({}, N)), out ! 0.
    ";
    let prog = program(source);
    let asked = ["path", "far", "own", "one"].map(Symbol::new);
    let relations = Arc::new(streamlog_pim::relations::Relations::new(&prog, &asked));
    let engine = |demand: Demand, follow: Follow| {
        let engine = ColumnEngine::new(Cores::with(3, 1), &Default::default()).unwrap();
        let engine = engine.with_instances(Some(relations.clone())).computing_instances();
        engine.by_demand(demand).following(follow)
    };
    let engines = [
        engine(Demand::Always, Follow::Never),
        engine(Demand::Auto, Follow::Auto),
        engine(Demand::Always, Follow::Always),
    ];
    let machine = RowEngine::new(Default::default()).with_instances(Some(relations.clone()));
    let ctor = streamlog_core::Ctor { name: Symbol::new("link"), idx: 0 };
    for large in [0, 5_000_000_000_i64] {
        for k in 0..6 {
            // Chains of eight links, one more of them each time; the numbers of the first one are large.
            let of = |n: i64| if n < 9 { n + large } else { n };
            let links = (0..360 + 9 * k)
                .filter(|n| n % 9 != 8)
                .map(|n| Term::Ctor(ctor.clone(), vec![Term::int(of(n)), Term::int(of(n + 1))].into()));
            let set = Term::set(links.collect());
            let question = |pred: &str, first: Option<i64>, columns: usize| {
                let mut args = vec![Arg::Const(set.clone())];
                args.extend(first.map(|c| Arg::Const(Term::int(c))));
                args.extend((args.len()..=columns).map(Arg::Var));
                Request { pred: Symbol::new(pred), args, project: vec![columns], template: None }
            };
            for batch in [
                question("path", Some(3_000_000_000), 2),
                question("path", Some(of(3)), 2),
                question("far", Some(of(3)), 2),
                question("far", Some(3_000_000_000), 2),
                question("own", None, 1),
                question("one", None, 1),
            ] {
                let batch = [batch];
                let expected = machine.evaluate(&batch).unwrap();
                for engine in &engines {
                    match engine.evaluate(&batch) {
                        Ok(found) => assert_eq!(found, expected, "{large}, set {k}: {:?}", batch[0].pred),
                        // Then the batcher asks the machine.
                        Err(why) => assert!(why.contains("on the device"), "{why}"),
                    }
                }
            }
        }
    }
}
