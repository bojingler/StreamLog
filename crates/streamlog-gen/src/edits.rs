//! Random edits of programs, for the fuzz test (`crates/streamlog-pim/tests/fuzz.rs`) and for the
//! sample of accepted edits in the compatibility corpus (`corpus/README.md`).
//!
//! The same seed gives the same edit of the same text: the fuzz test names the seed of a failure.

use crate::sources::OPERATORS;

/// The generator of the edits (xorshift). The programs over random types come from
/// [`crate::Rng`]; one generator for both would change what the seeds of either stand for.
#[derive(Clone, Debug)]
pub struct EditRng(u64);

impl EditRng {
    pub fn new(seed: u64) -> EditRng {
        EditRng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1)
    }

    pub fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }

    /// A number in `0..n`, and 0 if `n` is 0.
    pub fn below(&mut self, n: usize) -> usize {
        (self.next_u64() % n.max(1) as u64) as usize
    }
}

/// A program over random data types ([`crate::values_program`]), in the KL1-flavoured syntax. One
/// of its queries is in one of the bulk forms, where the checker takes the predicate for a
/// relation (§3.6), if the program is `accepted` that way.
pub fn over_random_types(seed: u64, accepted: impl Fn(&str) -> bool) -> String {
    let text = crate::values_program(&mut crate::Rng::new(seed));
    let chosen = seed as usize % text.matches("{all}").count().max(1);
    let form = OPERATORS[seed as usize / 7 % OPERATORS.len()];
    let mut out = String::new();
    for (n, piece) in text.split("{all}").enumerate() {
        if n > 0 {
            out.push_str(if n == chosen + 1 { form } else { "all" });
        }
        out.push_str(piece);
    }
    if accepted(&out) { out } else { text.replace("{all}", "all") }
}

/// The tokens of a source text, roughly: words, and single other characters. Comments are
/// left out, since an edit there changes nothing.
fn tokens(src: &str) -> Vec<(usize, usize)> {
    let mut out = Vec::new();
    let mut chars = src.char_indices().peekable();
    while let Some((i, c)) = chars.next() {
        if c == '%' {
            while chars.peek().is_some_and(|(_, c)| *c != '\n') {
                chars.next();
            }
        } else if c.is_alphanumeric() || c == '_' {
            let mut end = i + c.len_utf8();
            while let Some(&(j, d)) = chars.peek() {
                if !(d.is_alphanumeric() || d == '_') {
                    break;
                }
                end = j + d.len_utf8();
                chars.next();
            }
            out.push((i, end));
        } else if !c.is_whitespace() {
            out.push((i, i + c.len_utf8()));
        }
    }
    out
}

const INSERTS: &[&str] = &[
    "(",
    ")",
    "⟨",
    "⟩",
    "{",
    "}",
    ".",
    ",",
    ":",
    "|",
    "=",
    "!",
    "?",
    "+",
    "−",
    "×",
    "0",
    "1",
    "-7",
    "∃",
    "ν",
    "@gpu",
    "all",
    "tabled",
    "once",
    "if",
    "then",
    "else",
    "spawn",
    "wait",
    "member",
    "pred",
    "proc",
    "table",
    "data",
    "Ext:",
    "x",
    "nil",
    "true",
    ":=",
    "(∃v:int)",
    "(νc:int, 1)",
    "\"s\"",
    "set(int)",
    "ch(int)",
    "fut(int)",
];

/// The places of the separators of a source text: `" . "` between actions (and `", "` in
/// KL1), and line ends.
fn separators(src: &str, sep: &str) -> Vec<usize> {
    src.match_indices(sep).map(|(i, _)| i).collect()
}

/// The types of the input that [`with_argument`] adds, each with a value. All of them hold a
/// type that holds itself: no program of the suites had such an input until 0.4.9, and the
/// question whether its predicate is a relation (§3.6) did not end.
const ADDED: [(&str, &str); 6] = [
    ("set(list(int))", "{[1, 2], []}"),
    ("set(list(string))", "{[\"a\"], [\"a\", \"b\"]}"),
    ("set(option(list(int)))", "{some([1]), none}"),
    ("set(pair(int, list(int)))", "{pair(1, [1])}"),
    ("list(set(int))", "[{1}, {}, {1}]"),
    ("option(list(rat))", "some([1/2, 1/2])"),
];

/// A program in which one predicate has a further input, the first: at its declaration, in its
/// clauses, which ignore it, and in its calls. `None` if the program declares no predicate.
fn with_argument(src: &str, rng: &mut EditRng) -> Option<String> {
    let toks = tokens(src);
    let word = |k: usize| toks.get(k).map_or("", |&(a, b)| &src[a..b]);
    // The declarations `pred p : …`, and in KL1 `:- pred p(…)`: the word, and the token after
    // which the type goes.
    let declared: Vec<(usize, usize)> = (0..toks.len())
        .filter(|&k| word(k) == "pred")
        .filter_map(|k| match word(k + 2) {
            "(" if k > 0 && word(k - 1) == "-" => Some((k + 1, k + 2)),
            ":" if word(k + 3) != ":" => Some((k + 1, k + 2)),
            _ => None,
        })
        .collect();
    if declared.is_empty() {
        return None;
    }
    let (name, after) = declared[rng.below(declared.len())];
    let (ty, value) = ADDED[rng.below(ADDED.len())];
    let kl1 = word(after) == "(";
    let mut out = String::new();
    let mut from = 0;
    for k in 0..toks.len() {
        let added = if k == after {
            if kl1 { format!("+{ty}, ") } else { format!(" +{ty} ×") }
        } else if k > 0 && k != name + 1 && word(k) == "(" && word(k - 1) == word(name) {
            let line = src[..toks[k - 1].0].rsplit('\n').next().unwrap_or("");
            let head = line.trim().is_empty() && (k < 2 || !matches!(word(k - 2), "," | "(" | "|"));
            if head { "_, ".into() } else { format!("{value}, ") }
        } else {
            continue;
        };
        out.push_str(&src[from..toks[k].1]);
        out.push_str(&added);
        from = toks[k].1;
    }
    out.push_str(&src[from..]);
    Some(out)
}

/// One random edit of a program, and what kind of edit it was. Token edits test the front
/// ends; edits of whole actions, clauses and literals keep many programs well typed, so
/// that the machines run them.
pub fn edit(src: &str, rng: &mut EditRng) -> (String, &'static str) {
    let toks = tokens(src);
    if toks.is_empty() {
        return (src.to_string(), "none");
    }
    let words: Vec<&str> = toks
        .iter()
        .map(|&(a, b)| &src[a..b])
        .filter(|w| w.chars().next().is_some_and(char::is_alphabetic))
        .collect();
    let (a, b) = toks[rng.below(toks.len())];
    let replace = |a: usize, b: usize, with: &str| format!("{}{with}{}", &src[..a], &src[b..]);
    // The pieces between two separators: actions of a sequence, or lines.
    let piece = |rng: &mut EditRng, sep: &str| -> Option<(usize, usize, usize)> {
        let at = separators(src, sep);
        if at.len() < 2 {
            return None;
        }
        let k = rng.below(at.len() - 1);
        let next = at.get(k + 2).copied();
        Some((
            at[k] + sep.len(),
            at[k + 1] + sep.len(),
            next.map_or(at[k + 1] + sep.len(), |n| n + sep.len()),
        ))
    };
    let sep = if src.contains(" . ") { " . " } else { ", " };
    match rng.below(27) {
        // An action of a sequence repeated, left out, or exchanged with the next one.
        0..=2 => match piece(rng, sep) {
            Some((from, to, _)) => {
                (format!("{}{}{}", &src[..to], &src[from..to], &src[to..]), "action repeated")
            }
            None => (src.to_string(), "none"),
        },
        3..=5 => match piece(rng, sep) {
            Some((from, to, _)) => (format!("{}{}", &src[..from], &src[to..]), "action left out"),
            None => (src.to_string(), "none"),
        },
        6 | 7 => match piece(rng, sep) {
            Some((from, to, after)) if after > to => (
                format!("{}{}{}{}", &src[..from], &src[to..after], &src[from..to], &src[after..]),
                "actions exchanged",
            ),
            _ => (src.to_string(), "none"),
        },
        // A line (a clause, a declaration) repeated, left out, or exchanged with the next.
        8 => match piece(rng, "\n") {
            Some((from, to, _)) => {
                (format!("{}{}{}", &src[..to], &src[from..to], &src[to..]), "line repeated")
            }
            None => (src.to_string(), "none"),
        },
        9 | 10 => match piece(rng, "\n") {
            Some((from, to, _)) => (format!("{}{}", &src[..from], &src[to..]), "line left out"),
            None => (src.to_string(), "none"),
        },
        11 => match piece(rng, "\n") {
            Some((from, to, after)) if after > to => (
                format!("{}{}{}{}", &src[..from], &src[to..after], &src[from..to], &src[after..]),
                "lines exchanged",
            ),
            _ => (src.to_string(), "none"),
        },
        // An integer literal changed.
        12 | 13 => {
            let ints: Vec<&(usize, usize)> =
                toks.iter().filter(|&&(a, b)| src[a..b].chars().all(|c| c.is_ascii_digit())).collect();
            if ints.is_empty() {
                return (src.to_string(), "none");
            }
            let &(a, b) = ints[rng.below(ints.len())];
            let n =
                ["0", "1", "2", "3", "7", "42", "9223372036854775807", "99999999999999999999"][rng.below(8)];
            (replace(a, b, n), "integer changed")
        }
        // Another word of the program in place of a word.
        14..=16 => {
            let at: Vec<&(usize, usize)> = toks
                .iter()
                .filter(|&&(a, _)| src[a..].chars().next().is_some_and(char::is_alphabetic))
                .collect();
            // A program that earlier edits have left without a word.
            if at.is_empty() {
                return (src.to_string(), "none");
            }
            let &(a, b) = at[rng.below(at.len())];
            (replace(a, b, words[rng.below(words.len())]), "word replaced")
        }
        // Some tokens left out.
        17 => {
            let k = rng.below(toks.len());
            let end = toks[(k + rng.below(3)).min(toks.len() - 1)].1;
            (format!("{}{}", &src[..toks[k].0], &src[end..]), "tokens left out")
        }
        // Some tokens repeated.
        18 => {
            let k = rng.below(toks.len());
            let end = toks[(k + rng.below(8)).min(toks.len() - 1)].1;
            let span = &src[toks[k].0..end];
            (format!("{}{span} {}", &src[..end], &src[end..]), "tokens repeated")
        }
        // Two tokens exchanged.
        19 => {
            let (c, d) = toks[rng.below(toks.len())];
            let swapped = if c < a && d <= a {
                format!("{}{}{}{}{}", &src[..c], &src[a..b], &src[d..a], &src[c..d], &src[b..])
            } else if b <= c {
                format!("{}{}{}{}{}", &src[..a], &src[c..d], &src[b..c], &src[a..b], &src[d..])
            } else {
                src.to_string()
            };
            (swapped, "tokens exchanged")
        }
        // A token inserted.
        20 | 21 => {
            (format!("{} {} {}", &src[..a], INSERTS[rng.below(INSERTS.len())], &src[a..]), "token inserted")
        }
        // A predicate with one input more.
        22..=24 => match with_argument(src, rng) {
            Some(text) => (text, "argument added"),
            None => (src.to_string(), "none"),
        },
        // Bytes that make no token.
        _ => {
            (replace(a, b, ["\u{0}", "\u{fffd}", "⟦", "`", "\\", "#", "€", "\u{301}"][rng.below(8)]), "bytes")
        }
    }
}
