use crate::Error;
use std::cmp::Ordering;
use std::collections::BTreeSet;
use std::fmt;
use std::hash::{Hash, Hasher};
use std::str::FromStr;
use streamlog_core::{Ctor, Number, Symbol, Term, canon_cmp};

/// A value that crosses the boundary between a program and its host.
///
/// It is an integer or a rational of any size, a string, a set, or a constructor with its arguments: lists and
/// pairs are constructors of the language's own types. How it is stored is not shown. There are four ways in and
/// out:
///
/// - **Rust's own types**, with `From` and `TryFrom`: integers, `String` and `&str`, `Vec<T>` for lists,
///   `BTreeSet<T>` for sets, `(A, B)` for `pair`;
/// - **text**, as a program writes it: `to_string`, and [`Program::read`](crate::Program::read);
/// - **JSON**, as `streamlog run --io json` reads and writes it: [`Program::to_json`](crate::Program::to_json) and
///   [`Program::read_json`](crate::Program::read_json);
/// - **piece by piece**: [`Value::view`], and [`Program::construct`](crate::Program::construct).
///
/// A copy costs next to nothing, whatever the size. Values of one type are ordered as the specification orders
/// them (`≺`, §1.2). A constructor belongs to the program that declares it, and so does a value with one in it.
///
/// ```
/// use std::collections::BTreeSet;
/// use streamlog_host::Value;
///
/// let list = Value::from(vec![1, 2, 3]);
/// assert_eq!(list.to_string(), "cons(1,cons(2,cons(3,nil)))");
/// assert_eq!(Vec::<i64>::try_from(&list)?, [1, 2, 3]);
///
/// let set = Value::from(BTreeSet::from(["b", "a"]));
/// assert_eq!(set.to_string(), r#"{"a","b"}"#);
/// # Ok::<(), streamlog_host::Error>(())
/// ```
#[derive(Clone, PartialEq, Eq)]
pub struct Value(pub(crate) Term);

/// What a [`Value`] is.
#[derive(Clone, Debug)]
#[non_exhaustive]
pub enum View<'a> {
    /// An integer. An integer of type `rat` is one too.
    Integer(Integer),
    /// A rational that is no integer: its numerator, and its denominator, which is greater than 1.
    Rational(Integer, Integer),
    /// A string.
    Text(&'a str),
    /// A set: its elements in their order (`≺`).
    Set(Items<'a>),
    /// A constructor and its arguments, none for a constant.
    Constructor(&'a str, Items<'a>),
}

impl Value {
    /// The rational `numerator / denominator`; `None` if the denominator is zero.
    pub fn ratio(numerator: impl Into<Integer>, denominator: impl Into<Integer>) -> Option<Value> {
        let number = Number::make(&numerator.into().0, &denominator.into().0)?;
        Some(Value(match number {
            Number::Int(n) => Term::Int(n),
            Number::Rat(r) => Term::Rat(r.into()),
        }))
    }

    /// Looks into the value.
    ///
    /// ```
    /// use streamlog_host::{Value, View};
    ///
    /// let pair = Value::from(("one", 1));
    /// match pair.view() {
    ///     View::Constructor("pair", items) => assert_eq!(items.len(), 2),
    ///     other => panic!("{other:?}"),
    /// }
    /// ```
    pub fn view(&self) -> View<'_> {
        match &self.0 {
            Term::Int(n) => View::Integer(Integer(n.clone())),
            Term::Rat(r) => View::Rational(Integer(r.num().clone()), Integer(r.den().clone())),
            Term::Str(s) => View::Text(s),
            Term::Set(items) => View::Set(Items(items.iter())),
            Term::Ctor(c, args) => View::Constructor(c.name.as_str(), Items(args.iter())),
            // No value that crosses the boundary has channels, futures or variables (§3.2).
            other => unreachable!("`{other}` is no value of the boundary"),
        }
    }

    fn wrong(&self, wanted: &str) -> Error {
        // Not the whole of a large value.
        let text = self.to_string();
        let shown: String = text.chars().take(80).collect();
        let more = if shown.len() < text.len() { "…" } else { "" };
        Error::WrongValue(format!("`{shown}{more}` is not {wanted}"))
    }

    /// The elements of a list.
    fn elements(&self) -> Result<Vec<Value>, Error> {
        let (mut at, mut out) = (&self.0, Vec::new());
        loop {
            match at {
                Term::Ctor(c, args) if c.name.as_str() == "cons" && args.len() == 2 => {
                    out.push(Value(args[0].clone()));
                    at = &args[1];
                }
                Term::Ctor(c, args) if c.name.as_str() == "nil" && args.is_empty() => return Ok(out),
                _ => return Err(self.wrong("a list")),
            }
        }
    }
}

/// The canonical order of the specification (`≺`, §1.2). Values of different types have some order.
impl Ord for Value {
    fn cmp(&self, other: &Value) -> Ordering {
        canon_cmp(&self.0, &other.0)
    }
}

impl PartialOrd for Value {
    fn partial_cmp(&self, other: &Value) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Hash for Value {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.0.hash(state);
    }
}

/// As a program writes it: canonical, and without spaces outside its strings.
impl fmt::Display for Value {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(&self.0, f)
    }
}

impl fmt::Debug for Value {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Value({self})")
    }
}

/// The elements of a set, or the arguments of a constructor.
#[derive(Clone)]
pub struct Items<'a>(std::slice::Iter<'a, Term>);

impl Iterator for Items<'_> {
    type Item = Value;

    fn next(&mut self) -> Option<Value> {
        self.0.next().cloned().map(Value)
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        self.0.size_hint()
    }
}

impl DoubleEndedIterator for Items<'_> {
    fn next_back(&mut self) -> Option<Value> {
        self.0.next_back().cloned().map(Value)
    }
}

impl ExactSizeIterator for Items<'_> {}

impl fmt::Debug for Items<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_list().entries(self.clone()).finish()
    }
}

/// An integer of any size.
///
/// ```
/// use streamlog_host::Integer;
///
/// let large: Integer = "123456789012345678901234567890".parse()?;
/// assert_eq!(large.to_i64(), None);
/// assert_eq!(Integer::from(7).to_i64(), Some(7));
/// # Ok::<(), streamlog_host::Error>(())
/// ```
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Integer(streamlog_core::Integer);

impl Integer {
    /// The number, if 64 bits hold it.
    pub fn to_i64(&self) -> Option<i64> {
        match self.0.small() {
            Some(n) => Some(n),
            None => self.0.to_string().parse().ok(),
        }
    }
}

impl fmt::Display for Integer {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(&self.0, f)
    }
}

impl fmt::Debug for Integer {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(&self.0, f)
    }
}

impl FromStr for Integer {
    type Err = Error;

    fn from_str(text: &str) -> Result<Integer, Error> {
        let wrong = || Error::WrongValue(format!("`{text}` is not an integer"));
        streamlog_core::Integer::parse(text).map(Integer).ok_or_else(wrong)
    }
}

impl From<Integer> for Value {
    fn from(n: Integer) -> Value {
        Value(Term::Int(n.0))
    }
}

impl TryFrom<&Value> for Integer {
    type Error = Error;

    fn try_from(value: &Value) -> Result<Integer, Error> {
        match &value.0 {
            Term::Int(n) => Ok(Integer(n.clone())),
            _ => Err(value.wrong("an integer")),
        }
    }
}

macro_rules! integers {
    ($($t:ty)*) => {$(
        impl From<$t> for Integer {
            fn from(n: $t) -> Integer {
                match i64::try_from(n) {
                    Ok(n) => Integer(n.into()),
                    Err(_) => n.to_string().parse().expect("the digits of a number"),
                }
            }
        }

        impl From<$t> for Value {
            fn from(n: $t) -> Value {
                Integer::from(n).into()
            }
        }

        impl TryFrom<&Value> for $t {
            type Error = Error;

            fn try_from(value: &Value) -> Result<$t, Error> {
                let n = Integer::try_from(value)?;
                let there = match n.0.small() {
                    Some(n) => n.try_into().ok(),
                    None => n.to_string().parse().ok(),
                };
                there.ok_or_else(|| value.wrong(concat!("an integer that `", stringify!($t), "` holds")))
            }
        }
    )*};
}

integers!(i8 i16 i32 i64 i128 isize u8 u16 u32 u64 u128 usize);

impl From<&str> for Value {
    fn from(text: &str) -> Value {
        Value(Term::Str(text.into()))
    }
}

impl From<String> for Value {
    fn from(text: String) -> Value {
        Value(Term::Str(text.into()))
    }
}

impl TryFrom<&Value> for String {
    type Error = Error;

    fn try_from(value: &Value) -> Result<String, Error> {
        match &value.0 {
            Term::Str(s) => Ok(s.to_string()),
            _ => Err(value.wrong("a string")),
        }
    }
}

/// A copy, for a function that takes `impl Into<Value>`.
impl From<&Value> for Value {
    fn from(value: &Value) -> Value {
        value.clone()
    }
}

/// A list.
impl<T: Into<Value>> From<Vec<T>> for Value {
    fn from(items: Vec<T>) -> Value {
        // From the end, as `streamlog_core::list` does, with the names looked up once.
        let cons = Ctor { name: Symbol::new("cons"), idx: 1 };
        Value(items.into_iter().rev().fold(streamlog_core::nil(), |rest, item| {
            Term::Ctor(cons.clone(), vec![item.into().0, rest].into())
        }))
    }
}

/// A set.
impl<T: Into<Value>> From<BTreeSet<T>> for Value {
    fn from(items: BTreeSet<T>) -> Value {
        Value(Term::set(items.into_iter().map(|item| item.into().0).collect()))
    }
}

/// `pair(a,b)`.
impl<A: Into<Value>, B: Into<Value>> From<(A, B)> for Value {
    fn from((a, b): (A, B)) -> Value {
        // The first and only constructor of its type (`streamlog_core::prelude`).
        let pair = Ctor { name: Symbol::new("pair"), idx: 0 };
        Value(Term::Ctor(pair, vec![a.into().0, b.into().0].into()))
    }
}

impl<T> TryFrom<&Value> for Vec<T>
where
    T: TryFrom<Value>,
    Error: From<T::Error>,
{
    type Error = Error;

    fn try_from(value: &Value) -> Result<Vec<T>, Error> {
        value.elements()?.into_iter().map(|item| Ok(T::try_from(item)?)).collect()
    }
}

impl<T> TryFrom<&Value> for BTreeSet<T>
where
    T: TryFrom<Value> + Ord,
    Error: From<T::Error>,
{
    type Error = Error;

    fn try_from(value: &Value) -> Result<BTreeSet<T>, Error> {
        match &value.0 {
            Term::Set(items) => items.iter().map(|item| Ok(T::try_from(Value(item.clone()))?)).collect(),
            _ => Err(value.wrong("a set")),
        }
    }
}

impl<A, B> TryFrom<&Value> for (A, B)
where
    A: TryFrom<Value>,
    B: TryFrom<Value>,
    Error: From<A::Error> + From<B::Error>,
{
    type Error = Error;

    fn try_from(value: &Value) -> Result<(A, B), Error> {
        match &value.0 {
            Term::Ctor(c, args) if c.name.as_str() == "pair" && args.len() == 2 => {
                Ok((A::try_from(Value(args[0].clone()))?, B::try_from(Value(args[1].clone()))?))
            }
            _ => Err(value.wrong("a pair")),
        }
    }
}

macro_rules! owned {
    ($([$($p:tt)*] $t:ty)*) => {$(
        impl<$($p)*> TryFrom<Value> for $t
        where
            $t: for<'a> TryFrom<&'a Value, Error = Error>,
        {
            type Error = Error;

            fn try_from(value: Value) -> Result<$t, Error> {
                <$t>::try_from(&value)
            }
        }
    )*};
}

owned! {
    [] Integer [] String
    [] i8 [] i16 [] i32 [] i64 [] i128 [] isize [] u8 [] u16 [] u32 [] u64 [] u128 [] usize
    [T] Vec<T> [T: Ord] BTreeSet<T> [A, B] (A, B)
}
