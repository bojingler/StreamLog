//! A service whose facts change while it answers (`examples/knowledge/reachability.kl1`):
//! every question is an `@gpu all` over the set of links the service task holds at that
//! moment, a relation instance. What is computed for a set is kept while some task holds
//! the set, and released once none does, so a long run does not grow with every change.

use std::sync::Arc;
use std::time::Duration;
use streamlog_core::{Label, Outcome, Symbol, Term};
use streamlog_delta::{ColumnEngine, Cpu, Engine};
use streamlog_pim::{Config, Event, Machine};

#[test]
fn a_long_running_service_keeps_only_what_its_sets_still_need() {
    let path = format!("{}/../../examples/knowledge/reachability.kl1", env!("CARGO_MANIFEST_DIR"));
    let (prog, _) = streamlog_syntax::load_file(&path).unwrap_or_else(|e| panic!("{e:?}"));
    let code = streamlog_pim::load(&prog).unwrap();
    let engine =
        Arc::new(ColumnEngine::new(Cpu, &code.extensions()).unwrap().with_instances(code.instances()));
    let config = Config {
        collect: Some(1),
        workers: 2,
        engine: Some(engine.clone() as Arc<dyn Engine>),
        ..Config::default()
    };
    // Every link of four nodes added one by one, then dropped one by one, with a question
    // after each change: 32 different sets, each asked about once.
    let nodes = ["a", "b", "c", "d"];
    let links: Vec<(&str, &str)> = nodes.iter().flat_map(|x| nodes.iter().map(move |y| (*x, *y))).collect();
    let mut requests: Vec<String> = Vec::new();
    for (x, y) in &links {
        requests.extend([format!("add({x},{y})"), format!("ask({x})")]);
    }
    for (x, y) in &links {
        requests.extend([format!("drop({x},{y})"), format!("ask({y})")]);
    }
    requests.push("stop".into());
    let mut inputs = requests.iter().map(|r| streamlog_syntax::parse_value(&prog, r).unwrap());
    let machine = Machine::start(code.clone(), config);
    let mut answers: Vec<Term> = Vec::new();
    loop {
        match machine.next_event(Duration::from_secs(120)) {
            Some(Event::Label(Label::Out(_, v))) => answers.push(v),
            Some(Event::Label(_)) => {}
            Some(Event::Quiescent) => {
                let v = inputs.next().expect("the service waits for more requests than the test has");
                machine.offer(&Symbol::new("req"), &v).unwrap_or_else(|e| panic!("{e}"));
            }
            Some(Event::Halt(outcome)) => {
                assert_eq!(outcome, Outcome::Completed);
                break;
            }
            other => panic!("unexpected: {other:?}"),
        }
    }
    assert_eq!(answers.len(), 2 * links.len());
    // With every link, every node reaches every node; with none, none.
    let all = Term::set(nodes.iter().map(|n| streamlog_syntax::parse_value(&prog, n).unwrap()).collect());
    assert_eq!(answers[links.len() - 1], all);
    assert_eq!(answers.last(), Some(&Term::set(Vec::new())));
    // 32 instances were computed; only those of sets still held, at most the last two,
    // are kept, by the engine and by the evaluator that computed them.
    let relations = code.relations.as_ref().expect("relation instances");
    assert!(engine.instances_kept() <= 2, "{} instances kept by the engine", engine.instances_kept());
    assert!(relations.kept() <= 2, "{} instances kept by `relations`", relations.kept());
}
