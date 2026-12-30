//! The strings of terms: shared, and where the characters of a long one begin is known once somebody has asked for one of them.
//!
//! A string is held in UTF-8, in which characters take one to four bytes, and the built-ins count characters (§1.8). To find the i-th one means to
//! count from the front. A program that goes through a text with `string::code(S, I, C)` did that for each character (until `1.0.0-beta.16`): 17
//! seconds for 1.3 MB.

use std::borrow::Borrow;
use std::cmp::Ordering;
use std::hash::{Hash, Hasher};
use std::ops::Deref;
use std::sync::{Arc, OnceLock};

/// More bytes make a long string. In a short one counting is as fast as looking up.
const SHORT: usize = 256;

/// The place of every so many-th character of a long string is noted, if it is not ASCII.
const EVERY: usize = 128;

/// A string, shared: a copy counts one reference.
#[derive(Clone)]
pub struct Text(Held);

#[derive(Clone)]
enum Held {
    Short(Arc<str>),
    Long(Arc<Long>),
}

struct Long {
    text: Box<str>,
    /// Found when the first character is asked for: most strings are never taken apart.
    places: OnceLock<Places>,
}

enum Places {
    /// Every character is one byte.
    Bytes,
    /// Where the characters 0, `EVERY`, 2 · `EVERY`, … begin, and how many there are.
    Of { starts: Box<[usize]>, characters: usize },
}

impl Long {
    fn places(&self) -> &Places {
        self.places.get_or_init(|| {
            if self.text.is_ascii() {
                return Places::Bytes;
            }
            let (mut starts, mut characters) = (Vec::with_capacity(self.text.len() / EVERY + 1), 0);
            for (at, _) in self.text.char_indices() {
                if characters % EVERY == 0 {
                    starts.push(at);
                }
                characters += 1;
            }
            Places::Of { starts: starts.into(), characters }
        })
    }
}

impl Text {
    pub fn as_str(&self) -> &str {
        match &self.0 {
            Held::Short(text) => text,
            Held::Long(long) => &long.text,
        }
    }

    /// How many characters it has.
    pub fn characters(&self) -> usize {
        match &self.0 {
            Held::Short(text) => text.chars().count(),
            Held::Long(long) => match long.places() {
                Places::Bytes => long.text.len(),
                Places::Of { characters, .. } => *characters,
            },
        }
    }

    /// Where its `i`-th character begins, counted from 0; its end, if it has `i` of them. `None` if it has fewer.
    fn start(&self, i: usize) -> Option<usize> {
        let from = |text: &str, i: usize| {
            text.char_indices().map(|(at, _)| at).chain(std::iter::once(text.len())).nth(i)
        };
        match &self.0 {
            Held::Short(text) => from(text, i),
            Held::Long(long) => match long.places() {
                Places::Bytes => (i <= long.text.len()).then_some(i),
                Places::Of { characters, .. } if i >= *characters => {
                    (i == *characters).then_some(long.text.len())
                }
                Places::Of { starts, .. } => {
                    let start = starts[i / EVERY];
                    from(&long.text[start..], i % EVERY).map(|at| start + at)
                }
            },
        }
    }

    /// Its `i`-th character, counted from 0.
    pub fn character(&self, i: usize) -> Option<char> {
        self.as_str()[self.start(i)?..].chars().next()
    }

    /// Its `n` characters from the `i`-th on. `None` if it has fewer.
    pub fn slice(&self, i: usize, n: usize) -> Option<Text> {
        let (from, to) = (self.start(i)?, self.start(i.checked_add(n)?)?);
        Some(self.as_str()[from..to].into())
    }

    fn is(&self, other: &Text) -> bool {
        match (&self.0, &other.0) {
            (Held::Short(x), Held::Short(y)) => Arc::ptr_eq(x, y),
            (Held::Long(x), Held::Long(y)) => Arc::ptr_eq(x, y),
            _ => false,
        }
    }
}

impl From<&str> for Text {
    fn from(text: &str) -> Text {
        match text.len() {
            0..=SHORT => Text(Held::Short(text.into())),
            _ => Box::<str>::from(text).into(),
        }
    }
}

impl From<Box<str>> for Text {
    fn from(text: Box<str>) -> Text {
        match text.len() {
            0..=SHORT => Text(Held::Short(text.into())),
            _ => Text(Held::Long(Arc::new(Long { text, places: OnceLock::new() }))),
        }
    }
}

/// A short one is shared, not copied.
impl From<Arc<str>> for Text {
    fn from(text: Arc<str>) -> Text {
        match text.len() {
            0..=SHORT => Text(Held::Short(text)),
            _ => text.as_ref().into(),
        }
    }
}

impl From<String> for Text {
    fn from(text: String) -> Text {
        match text.len() {
            0..=SHORT => text.as_str().into(),
            _ => text.into_boxed_str().into(),
        }
    }
}

impl Deref for Text {
    type Target = str;

    fn deref(&self) -> &str {
        self.as_str()
    }
}

/// It is equal, ordered and hashed as what it says.
impl Borrow<str> for Text {
    fn borrow(&self) -> &str {
        self.as_str()
    }
}

impl AsRef<str> for Text {
    fn as_ref(&self) -> &str {
        self.as_str()
    }
}

impl PartialEq for Text {
    fn eq(&self, other: &Text) -> bool {
        self.is(other) || self.as_str() == other.as_str()
    }
}

impl Eq for Text {}

impl PartialOrd for Text {
    fn partial_cmp(&self, other: &Text) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for Text {
    fn cmp(&self, other: &Text) -> Ordering {
        if self.is(other) { Ordering::Equal } else { self.as_str().cmp(other.as_str()) }
    }
}

impl Hash for Text {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.as_str().hash(state);
    }
}

impl std::fmt::Debug for Text {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.as_str().fmt(f)
    }
}

impl std::fmt::Display for Text {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.as_str().fmt(f)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Strings of every length around the two thresholds, of characters with one byte only and with one to four.
    #[test]
    fn characters_are_those_that_counting_from_the_front_gives() {
        let characters = ['a', 'ß', '語', '🦀', 'z', '\u{301}', '\0'];
        let lengths = (0..12).chain(SHORT - 3..SHORT + 4).chain([EVERY * 3 - 1, EVERY * 3, 1000, 5000]);
        let mut long = 0;
        for length in lengths {
            // How often a character is not one byte: never, once in 97, mostly.
            for rare in [0, 97, 1] {
                let one = |i: usize| match rare {
                    0 => char::from(b'a' + (i % 26) as u8),
                    _ if i % rare == 0 => characters[(i / rare * 5 + i / 11) % characters.len()],
                    _ => 'x',
                };
                let all: Vec<char> = (0..length).map(one).collect();
                let text = Text::from(all.iter().collect::<String>());
                long += usize::from(matches!(text.0, Held::Long(_)));
                assert_eq!(text.characters(), length);
                let step = 1 + length / 700;
                for i in (0..length + 3).step_by(step).chain([length.saturating_sub(1), length]) {
                    assert_eq!(text.character(i), all.get(i).copied(), "character {i} of {length}");
                    for n in [
                        0,
                        1,
                        2,
                        EVERY,
                        SHORT + 1,
                        length,
                        length.saturating_sub(i),
                        length + 1 - i.min(length),
                    ] {
                        let expected = all.get(i..i + n).map(|part| part.iter().collect::<String>());
                        assert_eq!(
                            text.slice(i, n).as_deref(),
                            expected.as_deref(),
                            "{n} from {i} of {length}"
                        );
                    }
                }
                assert_eq!(text.slice(1, usize::MAX), None);
            }
        }
        assert!(long > 20, "{long}");
    }

    /// The last characters of a long text are found as fast as the first: from the front it would take five seconds at least here, and minutes
    /// without optimization, and as it is some milliseconds, and a tenth of a second.
    #[test]
    fn the_end_of_a_long_text_is_not_looked_for_from_the_front() {
        for one in ["queue ", "Grüße 🦀 "] {
            let part: Vec<char> = one.chars().collect();
            let times = 16_000_000 / part.len();
            let text = Text::from(one.repeat(times));
            let length = text.characters();
            assert_eq!(length, times * part.len());
            let started = std::time::Instant::now();
            assert!((length - 20_000..length).all(|i| text.character(i) == Some(part[i % part.len()])));
            let characters = started.elapsed();
            assert!(
                (times - 20_000..times)
                    .all(|i| text.slice(i * part.len(), part.len()).as_deref() == Some(one))
            );
            let slices = started.elapsed() - characters;
            assert!(characters.as_secs() < 2 && slices.as_secs() < 2, "{characters:?} {slices:?}");
        }
    }

    #[test]
    fn a_text_is_equal_ordered_and_hashed_as_what_it_says() {
        use std::collections::HashSet;
        let words = ["", "a", "b", "ab", &"a".repeat(SHORT), &"a".repeat(SHORT + 1), &"é".repeat(SHORT)];
        for x in words {
            for y in words {
                let (s, t) = (Text::from(x), Text::from(y.to_string()));
                assert_eq!((s == t, s.cmp(&t)), (x == y, x.cmp(y)), "{x} {y}");
            }
        }
        let texts: HashSet<Text> = words.into_iter().map(Text::from).collect();
        assert!(words.iter().all(|word| texts.contains(*word)) && !texts.contains("c"));
    }
}
