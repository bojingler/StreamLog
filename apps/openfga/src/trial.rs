//! The tests in a store, run as OpenFGA's own command `fga model test` runs them: each with the tuples of the store and its own.

use crate::ask::Rules;
use crate::store::{Store, Who};
use std::collections::BTreeSet;
use std::fmt::Write;

/// How many of one kind passed, of how many.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct Count {
    pub passed: usize,
    pub all: usize,
}

impl Count {
    fn add(&mut self, passed: bool) {
        self.all += 1;
        self.passed += usize::from(passed);
    }

    fn merge(&mut self, other: Count) {
        self.all += other.all;
        self.passed += other.passed;
    }
}

#[derive(Clone, Debug, Default, PartialEq)]
pub struct Report {
    pub tests: Count,
    pub checks: Count,
    pub objects: Count,
    pub users: Count,
    /// What came out otherwise than expected, a line each, under the names of the tests.
    pub text: String,
}

impl Report {
    pub fn merge(&mut self, other: Report) {
        self.tests.merge(other.tests);
        self.checks.merge(other.checks);
        self.objects.merge(other.objects);
        self.users.merge(other.users);
        self.text += &other.text;
    }

    pub fn summary(&self) -> String {
        let of = |name: &str, count: Count| format!("{name} {}/{} passing", count.passed, count.all);
        let mut all = vec![of("Tests", self.tests)];
        for (name, count) in
            [("Checks", self.checks), ("ListObjects", self.objects), ("ListUsers", self.users)]
        {
            if count.all > 0 {
                all.push(of(name, count));
            }
        }
        all.join("\n")
    }
}

fn set(names: &BTreeSet<String>) -> String {
    format!("[{}]", names.iter().map(String::as_str).collect::<Vec<_>>().join(" "))
}

pub fn run(rules: &Rules, store: &Store) -> Report {
    let mut report = Report::default();
    for test in &store.tests {
        let mut tuples = store.tuples.clone();
        test.tuples.iter().for_each(|tuple| tuples.add(tuple.clone()));
        let (mut checks, mut objects, mut users) = (Count::default(), Count::default(), Count::default());
        let mut lines = String::new();
        let mut tell = |what: String, place: &str, expected: &str, got: Result<String, String>| {
            let passed = got.as_ref().is_ok_and(|got| got == expected);
            if !passed {
                let got = got.map_or_else(|e| format!("error={e}"), |got| format!("got={got}"));
                let _ = writeln!(lines, "  ⅹ {what}: expected={expected}, {got}   ({place})");
            }
            passed
        };
        for check in &test.checks {
            for user in &check.users {
                for object in &check.objects {
                    for expected in &check.expected {
                        let relation = &expected.relation;
                        let got =
                            Who::parse(user).and_then(|who| rules.check(&tuples, &who, relation, object));
                        let what = format!("Check(user={user},relation={relation},object={object})");
                        let expected_ = expected.value.to_string();
                        checks.add(tell(what, &expected.place, &expected_, got.map(|got| got.to_string())));
                    }
                }
            }
        }
        for list in &test.objects {
            for expected in &list.expected {
                let (user, kind, relation) = (&list.user, &list.kind, &expected.relation);
                let got = Who::parse(user).and_then(|who| rules.what(&tuples, &who, relation, kind));
                let what = format!("ListObjects(user={user},relation={relation},type={kind})");
                let wanted = set(&expected.value.iter().cloned().collect());
                objects.add(tell(what, &expected.place, &wanted, got.map(|got| set(&got))));
            }
        }
        for list in &test.users {
            for expected in &list.expected {
                let (object, (kind, by), relation) = (&list.object, &list.filter, &expected.relation);
                let got = rules.who(&tuples, object, relation, kind, by.as_deref());
                let filter = by.as_ref().map_or_else(|| kind.clone(), |by| format!("{kind}#{by}"));
                let what = format!("ListUsers(object={object},relation={relation},user_filter={filter})");
                let wanted = set(&expected.value.iter().cloned().collect());
                users.add(tell(what, &expected.place, &wanted, got.map(|got| set(&got))));
            }
        }
        let passed = [checks, objects, users].iter().all(|count| count.passed == count.all);
        report.tests.add(passed);
        if !passed {
            let _ = write!(report.text, "(FAILING) {}\n{lines}", test.name);
        }
        report.checks.merge(checks);
        report.objects.merge(objects);
        report.users.merge(users);
    }
    report
}
