//! Values: in and out by every door, and refused where they do not fit.

use std::collections::BTreeSet;
use streamlog_host::{Error, Event, Integer, Options, Program, Syntax, Value, View};

const ALL: &str = ":- data tree = leaf | node(tree, int, tree).
    :- ext i : ch(int), r : ch(rat), s : ch(string), l : ch(list(int)), t : ch(tree),
           m : ch(set(pair(string, list(rat)))), o : ch(option(int)).
    main :- true.";

fn program() -> Program {
    Program::from_text(ALL, Syntax::Kl1).unwrap_or_else(|e| panic!("{e}"))
}

#[test]
fn rusts_own_types_go_in_and_out() {
    let large = u128::MAX;
    let value = Value::from(large);
    assert_eq!(value.to_string(), large.to_string());
    assert_eq!(u128::try_from(&value), Ok(large));
    assert!(matches!(i64::try_from(&value), Err(Error::WrongValue(_))));
    assert_eq!(i128::try_from(Value::from(i128::MIN)), Ok(i128::MIN));
    assert_eq!(
        u8::try_from(Value::from(-1)).unwrap_err().to_string(),
        "`-1` is not an integer that `u8` holds"
    );
    assert_eq!(String::try_from(Value::from("a\"b")), Ok("a\"b".to_string()));
    assert_eq!(i64::try_from(Value::from("1")).unwrap_err().to_string(), "`\"1\"` is not an integer");
    let nested: Vec<(String, BTreeSet<i32>)> =
        vec![("x".into(), BTreeSet::from([3, 1])), ("y".into(), BTreeSet::new())];
    let value = Value::from(nested.clone());
    assert_eq!(value.to_string(), r#"cons(pair("x",{1,3}),cons(pair("y",{}),nil))"#);
    assert_eq!(<Vec<(String, BTreeSet<i32>)>>::try_from(&value), Ok(nested));
    // One element that does not fit is enough.
    assert!(
        <Vec<(String, BTreeSet<u8>)>>::try_from(Value::from(vec![(String::new(), BTreeSet::from([300]))]))
            .is_err()
    );
    // The elements as they are.
    let items = Vec::<Value>::try_from(Value::from(vec![1, 2])).unwrap();
    assert_eq!(items, [Value::from(1), Value::from(2)]);
    assert!(Vec::<Value>::try_from(Value::from(1)).is_err());
    assert!(<(Value, Value)>::try_from(Value::from(1)).is_err());
    assert!(BTreeSet::<Value>::try_from(Value::from(1)).is_err());
}

#[test]
fn text_is_read_at_the_type_of_its_channel() {
    let p = program();
    for (channel, text, shown) in [
        ("i", " -7 ", "-7"),
        ("r", "4/2", "2"),
        ("r", "-1/3", "-1/3"),
        ("s", r#""a\nb""#, r#""a\nb""#),
        ("l", "[1, 2]", "cons(1,cons(2,nil))"),
        ("t", "node(leaf, 1, leaf)", "node(leaf,1,leaf)"),
        ("m", r#"{pair("b", [1/2]), pair("a", [])}"#, r#"{pair("a",nil),pair("b",cons(1/2,nil))}"#),
        ("o", "some(3)", "some(3)"),
    ] {
        let value = p.read(channel, text).unwrap_or_else(|e| panic!("{channel}: {e}"));
        assert_eq!(value.to_string(), shown);
        // Written and read again, as text and as JSON, it is the same value.
        assert_eq!(p.read(channel, &value.to_string()), Ok(value.clone()));
        let json = p.to_json(channel, &value).unwrap();
        assert_eq!(p.read_json(channel, &json), Ok(value), "{json}");
    }
    for (channel, text) in
        [("i", "4/2"), ("i", "\"4\""), ("i", ""), ("l", "[1,\"a\"]"), ("t", "node(leaf)"), ("t", "X")]
    {
        assert!(matches!(p.read(channel, text), Err(Error::WrongValue(_))), "{channel}: {text}");
    }
    for (channel, json) in [("i", "1.5"), ("i", "{"), ("t", "\"node\""), ("s", "null")] {
        assert!(matches!(p.read_json(channel, json), Err(Error::WrongValue(_))), "{channel}: {json}");
    }
    assert_eq!(p.read("none", "1"), Err(Error::NoChannel("none".into())));
    assert_eq!(p.to_json("none", &Value::from(1)), Err(Error::NoChannel("none".into())));
}

#[test]
fn a_value_is_looked_into_piece_by_piece() {
    fn sum(tree: &Value) -> i64 {
        match tree.view() {
            View::Constructor("leaf", _) => 0,
            View::Constructor("node", items) => {
                let [left, n, right] = &items.collect::<Vec<_>>()[..] else { panic!() };
                sum(left) + i64::try_from(n).unwrap() + sum(right)
            }
            other => panic!("{other:?}"),
        }
    }
    let p = program();
    let leaf = p.construct("leaf", []).unwrap();
    let node = |l: &Value, n: i64, r: &Value| p.construct("node", [l.clone(), n.into(), r.clone()]).unwrap();
    let tree = node(&node(&leaf, 1, &leaf), 2, &node(&leaf, 4, &leaf));
    assert_eq!(sum(&tree), 7);
    assert_eq!(p.read("t", &tree.to_string()), Ok(tree));
    let third = Value::ratio(2, -6).unwrap();
    assert!(matches!(third.view(), View::Rational(n, d) if n == Integer::from(-1) && d == Integer::from(3)));
    assert_eq!(Value::ratio(4, 2), Some(Value::from(2)));
    assert_eq!(Value::ratio(1, 0), None);
    let set = Value::from(BTreeSet::from([3, 1, 2]));
    let View::Set(mut items) = set.view() else { panic!() };
    assert_eq!((items.len(), items.next_back()), (3, Some(Value::from(3))));
    assert!(matches!(Value::from("x").view(), View::Text("x")));
    assert_eq!(p.construct("node", []).unwrap_err().to_string(), "`node` takes 3 arguments, and is given 0");
    // Constants are ordered as they are declared, numbers by their size.
    assert!(leaf < node(&leaf, 0, &leaf) && Value::ratio(1, 2).unwrap() < Value::from(1));
}

/// Values a million deep, on a thread with a small stack.
#[test]
fn a_long_list_needs_no_deep_stack() {
    let go = || {
        let text = ":- ext in : ch(list(int)), out : ch(list(int)). main :- in ? L, out ! L.";
        let program = Program::from_text(text, Syntax::Kl1).unwrap();
        let run = program.start(Options::new()).unwrap();
        let numbers: Vec<i64> = (0..1_000_000).collect();
        for event in run.events() {
            match event {
                Event::Waiting => run.offer("in", numbers.clone()).unwrap(),
                Event::Output(_, list) => {
                    assert_eq!(Vec::<i64>::try_from(&list).as_ref(), Ok(&numbers));
                    let json = program.to_json("out", &list).unwrap();
                    assert_eq!(program.read_json("out", &json).as_ref(), Ok(&list));
                    let text = list.to_string();
                    assert_eq!(program.read("out", &text), Ok(list));
                }
                Event::Halted(_) => {}
                other => panic!("{other:?}"),
            }
        }
    };
    std::thread::Builder::new().stack_size(256 << 10).spawn(go).unwrap().join().unwrap();
}

/// A constructor belongs to its program: one that another declares elsewhere is refused.
#[test]
fn a_value_of_another_program_is_refused() {
    let one = Program::from_text(":- data d = a | b. :- ext c : ch(d). main :- c ? _.", Syntax::Kl1).unwrap();
    let other =
        Program::from_text(":- data d = b | a. :- ext c : ch(d). main :- c ? _.", Syntax::Kl1).unwrap();
    let run = one.start(Options::new()).unwrap();
    assert_eq!(run.events().next(), Some(Event::Waiting));
    assert!(matches!(run.offer("c", other.construct("a", []).unwrap()), Err(Error::WrongValue(_))));
    run.offer("c", one.construct("a", []).unwrap()).unwrap();
}
