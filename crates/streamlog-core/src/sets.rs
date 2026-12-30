//! The elements of a set value, and the operations that take their arguments along.
//!
//! A set value never changes while somebody can see it. Two things keep a program that changes a set in small steps from
//! copying it each time:
//!
//! - *Nobody else holds it.* Most of the sets that a program changes are of no use to it afterwards: it builds a set one
//!   element after the other, or a round gives the next one a set with one element more. Whoever calls an operation with the
//!   only reference to a set hands over its elements with it, and the result is made of them ([`Arc::try_unwrap`]).
//! - *Pieces.* If somebody else holds the set, a task, a message, or the bulk engine, which compares it with the next one, both sets share
//!   what is the same. A set of more than [`WHOLE`] elements is cut into pieces when it is changed for the first time, and from then on
//!   a change makes one piece anew. Whoever compares two such sets passes by the pieces that they share.
//!
//! Sharing between versions and pieces that are cut and joined are inspired by persistent data structures and by the B-tree (`docs/credits.md`).
//!
//! How a set is cut is nobody's business: the same elements in other pieces are the same value, in the same place of every order and with the same
//! hash. A set that is made at once, the answers of a query or a literal, is in one piece however large it is.
//!
//! A weak reference ([`WeakElems`]) holds nothing: it finds the set gone, and the result is another allocation, so that nobody who
//! remembers a set by its place takes the result for it.
//!
//! None of the operations is inlined: `Builtin::complete`, which calls them, also does all arithmetic that is not done in a few
//! instructions, and would pay for their frame.

use crate::term::{Term, canon_cmp};
use std::cmp::Ordering;
use std::sync::{Arc, Weak};

/// Up to so many elements a set stays in one piece when it is changed. With `--cfg small_pieces` nearly every set that a program
/// changes is cut: so the whole suite looks at sets in pieces (`docs/building.md`).
const WHOLE: usize = if cfg!(small_pieces) { 8 } else { 512 };

/// How many elements the pieces have into which a set is cut. A piece grows to twice as many before it is cut again.
const PIECE: usize = if cfg!(small_pieces) { 4 } else { 256 };

/// Up to so many elements are put into a set in one piece, or taken out of it, one by one, each time moving those behind it.
const FEW: usize = 16;

/// The elements of a set value: ascending in `≺`, without duplicates.
#[derive(Clone, Default)]
pub struct Elems(Arc<Body>);

/// A reference to the elements of a set value that does not hold them.
#[derive(Clone, Debug, Default)]
pub struct WeakElems(Weak<Body>);

enum Body {
    Whole(Vec<Term>),
    Cut(Cut),
}

/// Some of the elements, which several sets may have.
type Piece = Arc<Vec<Term>>;

/// Pieces of which none is empty, and for each where the next one begins.
#[derive(Clone, Default)]
struct Cut {
    pieces: Vec<Piece>,
    ends: Vec<usize>,
}

impl Default for Body {
    fn default() -> Body {
        Body::Whole(Vec::new())
    }
}

impl std::fmt::Debug for Body {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Body::Whole(elems) => write!(f, "{} elements", elems.len()),
            Body::Cut(cut) => write!(f, "{} elements in {} pieces", cut.len(), cut.pieces.len()),
        }
    }
}

impl Body {
    /// The elements of a set in one piece.
    fn whole(&self) -> &[Term] {
        match self {
            Body::Whole(elems) => elems,
            Body::Cut(_) => unreachable!("the set is in one piece"),
        }
    }
}

/// Where the value is among the elements, or where it belongs.
fn place(elems: &[Term], v: &Term) -> Result<usize, usize> {
    elems.binary_search_by(|e| canon_cmp(e, v))
}

/// Whether to look for each of `few` elements among `many` takes fewer steps than to go through both.
fn is_small(few: usize, many: usize) -> bool {
    few.saturating_mul(many.checked_ilog2().unwrap_or(0) as usize + 2) < many
}

/// Whether to put `few` elements into pieces of `many`, or to take them out, one by one, takes fewer steps than to go through all.
fn by_pieces(few: usize, many: usize) -> bool {
    many > WHOLE && few.saturating_mul(2 * PIECE) <= many
}

impl Cut {
    fn len(&self) -> usize {
        self.ends.last().copied().unwrap_or(0)
    }

    /// The pieces of a large set in one, without a copy.
    fn of(elems: Vec<Term>) -> Cut {
        let mut cut = Cut::default();
        let mut rest = elems.into_iter();
        while rest.len() > 0 {
            // The last two share what is left, so that none is small.
            let size = if rest.len() < 2 * PIECE { rest.len().div_ceil(2).max(PIECE / 2) } else { PIECE };
            cut.push(Arc::new(rest.by_ref().take(size).collect()));
        }
        cut
    }

    /// The elements in one piece.
    fn joined(self) -> Vec<Term> {
        let mut elems = Vec::with_capacity(self.len());
        for piece in self.pieces {
            match Arc::try_unwrap(piece) {
                Ok(piece) => elems.extend(piece),
                Err(held) => elems.extend_from_slice(&held),
            }
        }
        elems
    }

    fn push(&mut self, piece: Piece) {
        self.ends.push(self.len() + piece.len());
        self.pieces.push(piece);
    }

    /// The piece that has the element with this number, and its number there.
    fn at(&self, i: usize) -> (usize, usize) {
        let piece = self.ends.partition_point(|end| *end <= i);
        (piece, i - if piece == 0 { 0 } else { self.ends[piece - 1] })
    }

    /// Where the value is among the elements, or where it belongs.
    fn find(&self, v: &Term) -> Result<usize, usize> {
        let after = self.pieces.partition_point(|piece| canon_cmp(&piece[0], v) != Ordering::Greater);
        let Some(piece) = after.checked_sub(1) else { return Err(0) };
        let begin = self.ends[piece] - self.pieces[piece].len();
        place(&self.pieces[piece], v).map(|at| begin + at).map_err(|at| begin + at)
    }

    /// Puts the value before the element with this number, or behind the last one.
    fn insert(&mut self, i: usize, v: Term) {
        let (piece, at) = match self.at(i) {
            (piece, _) if piece == self.pieces.len() => (piece - 1, self.pieces[piece - 1].len()),
            within => within,
        };
        let elems = own(&mut self.pieces[piece], 1);
        elems.insert(at, v);
        let rest = (elems.len() > 2 * PIECE).then(|| elems.split_off(elems.len() / 2));
        self.ends[piece..].iter_mut().for_each(|end| *end += 1);
        if let Some(rest) = rest {
            self.ends.insert(piece, self.ends[piece] - rest.len());
            self.pieces.insert(piece + 1, Arc::new(rest));
        }
    }

    fn remove(&mut self, i: usize) {
        let (piece, at) = self.at(i);
        let elems = own(&mut self.pieces[piece], 0);
        drop(elems.remove(at));
        let left = elems.len();
        self.ends[piece..].iter_mut().for_each(|end| *end -= 1);
        // A small piece goes into the one before it or behind it, unless that is large.
        let size = |i: usize| self.pieces.get(i).map_or(usize::MAX, |p| p.len());
        let first = if piece > 0 && size(piece - 1) <= size(piece + 1) { piece - 1 } else { piece };
        if left == 0 {
            self.pieces.remove(piece);
            self.ends.remove(piece);
        } else if left < PIECE / 4 && size(first).saturating_add(size(first + 1)) <= PIECE {
            let second = self.pieces.remove(first + 1);
            self.ends.remove(first);
            own(&mut self.pieces[first], second.len()).extend_from_slice(&second);
        }
    }
}

/// The elements of a piece to be changed, with room for some more: a copy if another set has it too.
fn own(piece: &mut Piece, more: usize) -> &mut Vec<Term> {
    if Arc::get_mut(piece).is_none() {
        let mut elems = Vec::with_capacity(piece.len() + more);
        elems.extend_from_slice(piece);
        *piece = Arc::new(elems);
    }
    Arc::get_mut(piece).expect("nobody else has the copy")
}

impl From<Vec<Term>> for Elems {
    /// The set of these elements, which ascend in `≺` without duplicates.
    fn from(elems: Vec<Term>) -> Elems {
        Elems(Arc::new(Body::Whole(elems)))
    }
}

impl From<Cut> for Elems {
    /// A set that has become small is in one piece again.
    fn from(cut: Cut) -> Elems {
        Elems(Arc::new(if cut.len() < WHOLE / 2 { Body::Whole(cut.joined()) } else { Body::Cut(cut) }))
    }
}

impl Elems {
    pub fn len(&self) -> usize {
        match &*self.0 {
            Body::Whole(elems) => elems.len(),
            Body::Cut(cut) => cut.len(),
        }
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    pub fn iter(&self) -> Terms<'_> {
        match &*self.0 {
            Body::Whole(elems) => Terms::from(&elems[..]),
            Body::Cut(cut) => {
                Terms { left: cut.len(), begin: [].iter(), pieces: cut.pieces.iter(), end: [].iter() }
            }
        }
    }

    /// The element with this number.
    #[inline(never)]
    pub fn get(&self, i: usize) -> Option<&Term> {
        match &*self.0 {
            Body::Whole(elems) => elems.get(i),
            Body::Cut(cut) if i < cut.len() => {
                let (piece, at) = cut.at(i);
                cut.pieces[piece].get(at)
            }
            Body::Cut(_) => None,
        }
    }

    pub fn first(&self) -> Option<&Term> {
        self.get(0)
    }

    pub fn last(&self) -> Option<&Term> {
        self.get(self.len().checked_sub(1)?)
    }

    /// The elements in the stretches that lie together in memory, in order.
    pub fn stretches(&self) -> impl DoubleEndedIterator<Item = &[Term]> {
        let (whole, pieces) = match &*self.0 {
            Body::Whole(elems) => (Some(&elems[..]), &[][..]),
            Body::Cut(cut) => (None, &cut.pieces[..]),
        };
        whole.into_iter().chain(pieces.iter().map(|piece| &piece[..]))
    }

    /// Whether these are the same elements in memory, and so equal.
    pub fn same(&self, other: &Elems) -> bool {
        Arc::ptr_eq(&self.0, &other.0)
    }

    /// Where the elements are kept: another place for every set that is there at the same time, but for its copies.
    pub fn address(&self) -> usize {
        Arc::as_ptr(&self.0) as usize
    }

    pub fn downgrade(&self) -> WeakElems {
        WeakElems(Arc::downgrade(&self.0))
    }

    /// The same elements at a place of their own: who holds them does not hold this set.
    pub fn apart(&self) -> Elems {
        match &*self.0 {
            Body::Whole(elems) => elems.clone().into(),
            Body::Cut(cut) => cut.clone().into(),
        }
    }

    /// The same set, with its pieces ready to be shared if it is large.
    pub fn in_pieces(self) -> Elems {
        if self.len() >= WHOLE && !self.is_cut() { self.cut().into() } else { self }
    }

    /// How many references there are to this set.
    pub fn holders(&self) -> usize {
        Arc::strong_count(&self.0)
    }

    /// Whether somebody else holds this set.
    pub fn has_other_owners(&self) -> bool {
        self.holders() > 1
    }

    /// The stretches of the elements that go when this reference does.
    pub(crate) fn unshared(&mut self) -> impl Iterator<Item = &mut [Term]> {
        let (whole, pieces) = match Arc::get_mut(&mut self.0) {
            Some(Body::Whole(elems)) => (Some(&mut elems[..]), &mut [][..]),
            Some(Body::Cut(cut)) => (None, &mut cut.pieces[..]),
            None => (None, &mut [][..]),
        };
        whole.into_iter().chain(pieces.iter_mut().filter_map(|piece| Some(&mut Arc::get_mut(piece)?[..])))
    }

    /// Whether `f` holds of one of the elements that go when this reference does.
    #[inline(never)]
    pub(crate) fn any_unshared(&self, f: impl Fn(&Term) -> bool) -> bool {
        // In this order: of a large set that somebody else has, too, no element is looked at.
        !self.has_other_owners()
            && match &*self.0 {
                Body::Whole(elems) => elems.iter().any(f),
                Body::Cut(cut) => {
                    cut.pieces.iter().any(|piece| Arc::strong_count(piece) == 1 && piece.iter().any(&f))
                }
            }
    }

    /// The elements, if they are in one piece.
    pub fn whole(&self) -> Option<&[Term]> {
        match &*self.0 {
            Body::Whole(elems) => Some(elems),
            Body::Cut(_) => None,
        }
    }

    /// Whether other sets may have some of the elements, though nobody else has this one.
    pub(crate) fn is_cut(&self) -> bool {
        matches!(&*self.0, Body::Cut(_))
    }

    /// Where the value is among the elements, or where it belongs.
    pub fn find(&self, v: &Term) -> Result<usize, usize> {
        match &*self.0 {
            Body::Whole(elems) => place(elems, v),
            Body::Cut(cut) => cut.find(v),
        }
    }

    /// The elements in pieces, to be changed.
    fn cut(self) -> Cut {
        match Arc::try_unwrap(self.0) {
            Ok(Body::Whole(elems)) => Cut::of(elems),
            Ok(Body::Cut(cut)) => cut,
            Err(held) => match &*held {
                Body::Whole(elems) => Cut::of(elems.clone()),
                Body::Cut(cut) => cut.clone(),
            },
        }
    }

    /// The elements in one piece, to be changed; or, if somebody else has them there, those.
    fn joined(self) -> Result<Vec<Term>, Arc<Body>> {
        match Arc::try_unwrap(self.0) {
            Ok(Body::Whole(elems)) => Ok(elems),
            Ok(Body::Cut(cut)) => Ok(cut.joined()),
            Err(held) => match &*held {
                Body::Whole(_) => Err(held),
                Body::Cut(cut) => Ok(cut.clone().joined()),
            },
        }
    }
}

/// A way through the elements of a set, from piece to piece.
struct Way<'a> {
    now: &'a [Term],
    pieces: &'a [Piece],
}

impl<'a> Way<'a> {
    fn through(elems: &'a Elems) -> Way<'a> {
        match &*elems.0 {
            Body::Whole(elems) => Way { now: elems, pieces: &[] },
            Body::Cut(cut) => Way { now: &[], pieces: &cut.pieces },
        }
    }

    /// Goes on by so many elements of the piece.
    fn pass(&mut self, n: usize) -> &'a [Term] {
        let (passed, rest) = self.now.split_at(n);
        self.now = rest;
        passed
    }

    /// Goes past the pieces that begin here on both ways, and on to the next piece on each that is at the end of one.
    fn go_on(&mut self, other: &mut Way<'a>) {
        if self.now.is_empty() && other.now.is_empty() {
            let shared = self.pieces.iter().zip(other.pieces).take_while(|(a, b)| Arc::ptr_eq(a, b)).count();
            (self.pieces, other.pieces) = (&self.pieces[shared..], &other.pieces[shared..]);
        }
        for way in [self, other] {
            if let (true, [first, rest @ ..]) = (way.now.is_empty(), way.pieces) {
                (way.now, way.pieces) = (first, rest);
            }
        }
    }
}

/// Two sequences of terms beside each other.
pub(crate) type Beside<'a> = (&'a [Term], &'a [Term]);

/// The elements of two sets beside each other, as many as the smaller one has, in stretches of equal length, without the pieces that both share; and
/// what follows there, of which one side is empty.
pub(crate) fn beside<'a>(xs: &'a Elems, ys: &'a Elems) -> (Vec<Beside<'a>>, Beside<'a>) {
    let mut found = Vec::new();
    let (mut left, mut right) = (Way::through(xs), Way::through(ys));
    loop {
        left.go_on(&mut right);
        let n = left.now.len().min(right.now.len());
        if n == 0 {
            return (found, (left.now, right.now));
        }
        found.push((left.pass(n), right.pass(n)));
    }
}

/// What two sets do not have in common.
#[derive(Debug, Default, PartialEq)]
pub struct Difference {
    pub gone: Vec<Term>,
    pub come: Vec<Term>,
}

/// What of the set `old` is not in `new`, and what is new there; `None` if that is more than `most` elements. Both ascend.
/// The pieces that both share are passed by.
pub fn difference(old: &Elems, new: &Elems, most: usize) -> Option<Difference> {
    let mut found = Difference::default();
    if old.same(new) {
        return Some(found);
    }
    if old.len().abs_diff(new.len()) > most {
        return None;
    }
    let (mut left, mut right) = (Way::through(old), Way::through(new));
    loop {
        left.go_on(&mut right);
        // Long stretches are the same.
        let alike = left.now.iter().zip(right.now).take_while(|(a, b)| is(a, b)).count();
        if alike > 0 {
            left.pass(alike);
            right.pass(alike);
            continue;
        }
        match (left.now.first(), right.now.first()) {
            (None, None) => return Some(found),
            (Some(a), b) if b.is_none_or(|b| canon_cmp(a, b) == Ordering::Less) => {
                found.gone.extend_from_slice(left.pass(1))
            }
            _ => found.come.extend_from_slice(right.pass(1)),
        }
        if found.gone.len() + found.come.len() > most {
            return None;
        }
    }
}

/// Whether two values are equal, which is mostly seen by where they are: the sets of a program that changes one share
/// their elements.
fn is(a: &Term, b: &Term) -> bool {
    match (a, b) {
        (Term::Ctor(c, xs), Term::Ctor(d, ys)) if xs.same(ys) => c == d,
        (Term::Str(x), Term::Str(y)) => Arc::ptr_eq(x, y) || x == y,
        (Term::Int(x), Term::Int(y)) => x == y,
        _ => a == b,
    }
}

impl PartialEq for Elems {
    fn eq(&self, other: &Elems) -> bool {
        self.same(other) || self.len() == other.len() && beside(self, other).0.iter().all(|(xs, ys)| xs == ys)
    }
}

impl Eq for Elems {}

impl std::fmt::Debug for Elems {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_list().entries(self.iter()).finish()
    }
}

impl WeakElems {
    pub fn upgrade(&self) -> Option<Elems> {
        self.0.upgrade().map(Elems)
    }

    /// Whether anybody still holds the set.
    pub fn is_held(&self) -> bool {
        self.0.strong_count() > 0
    }

    /// Whether this is a reference to that very set.
    pub fn is_of(&self, elems: &Elems) -> bool {
        std::ptr::eq(self.0.as_ptr(), Arc::as_ptr(&elems.0))
    }
}

/// The elements of a set, or other terms that lie together.
#[derive(Clone)]
pub struct Terms<'a> {
    left: usize,
    begin: std::slice::Iter<'a, Term>,
    pieces: std::slice::Iter<'a, Piece>,
    end: std::slice::Iter<'a, Term>,
}

impl<'a> From<&'a [Term]> for Terms<'a> {
    fn from(terms: &'a [Term]) -> Terms<'a> {
        Terms { left: terms.len(), begin: terms.iter(), pieces: [].iter(), end: [].iter() }
    }
}

impl<'a> Iterator for Terms<'a> {
    type Item = &'a Term;

    fn next(&mut self) -> Option<&'a Term> {
        loop {
            if let Some(t) = self.begin.next() {
                self.left -= 1;
                return Some(t);
            }
            match self.pieces.next() {
                Some(piece) => self.begin = piece.iter(),
                None if self.end.len() == 0 => return None,
                None => self.begin = std::mem::take(&mut self.end),
            }
        }
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        (self.left, Some(self.left))
    }
}

impl DoubleEndedIterator for Terms<'_> {
    fn next_back(&mut self) -> Option<Self::Item> {
        loop {
            if let Some(t) = self.end.next_back() {
                self.left -= 1;
                return Some(t);
            }
            match self.pieces.next_back() {
                Some(piece) => self.end = piece.iter(),
                None if self.begin.len() == 0 => return None,
                None => self.end = std::mem::take(&mut self.begin),
            }
        }
    }
}

impl ExactSizeIterator for Terms<'_> {}

impl<'a> IntoIterator for &'a Elems {
    type Item = &'a Term;
    type IntoIter = Terms<'a>;

    fn into_iter(self) -> Terms<'a> {
        self.iter()
    }
}

/// The set without `gone`, and with `come`.
pub fn changed(set: Elems, gone: Elems, come: Elems) -> Elems {
    let rest = if gone.is_empty() { set } else { diff(set, &gone) };
    if come.is_empty() { rest } else { union(rest, come) }
}

/// `{v} ∪ set`
#[inline(never)]
pub fn insert(v: Term, set: Elems) -> Elems {
    let Err(at) = set.find(&v) else { return set };
    if set.len() >= WHOLE || set.is_cut() {
        let mut cut = set.cut();
        cut.insert(at, v);
        return cut.into();
    }
    match set.joined() {
        Ok(mut elems) => {
            elems.insert(at, v);
            elems.into()
        }
        Err(held) => {
            let (before, after) = held.whole().split_at(at);
            let mut elems = Vec::with_capacity(before.len() + 1 + after.len());
            elems.extend_from_slice(before);
            elems.push(v);
            elems.extend_from_slice(after);
            elems.into()
        }
    }
}

/// `x ∪ y`
#[inline(never)]
pub fn union(x: Elems, y: Elems) -> Elems {
    // Equal elements are one value, so it is the same from which set one is taken.
    let (large, small) = if x.len() < y.len() { (y, x) } else { (x, y) };
    if !is_small(small.len(), large.len()) {
        return merge(&large, &small, [true, true, true]).into();
    }
    // Where each new element belongs among the old ones.
    let new: Vec<(usize, &Term)> = small.iter().filter_map(|v| Some((large.find(v).err()?, v))).collect();
    if new.is_empty() {
        return large;
    }
    let size = large.len() + new.len();
    // One by one the last one first: the places of the others stay what they are.
    if by_pieces(new.len(), large.len()) {
        let mut cut = large.cut();
        new.iter().rev().for_each(|(at, v)| cut.insert(*at, (*v).clone()));
        return cut.into();
    }
    match large.joined() {
        Ok(mut elems) if new.len() <= FEW => {
            elems.reserve(new.len());
            new.iter().rev().for_each(|(at, v)| elems.insert(*at, (*v).clone()));
            elems.into()
        }
        Ok(elems) => {
            let (mut out, mut from) = (Vec::with_capacity(size), 0);
            let mut old = elems.into_iter();
            for (at, v) in new {
                out.extend(old.by_ref().take(at - from));
                out.push(v.clone());
                from = at;
            }
            out.extend(old);
            out.into()
        }
        Err(held) => {
            let large = held.whole();
            let (mut out, mut from) = (Vec::with_capacity(size), 0);
            for (at, v) in new {
                out.extend_from_slice(&large[from..at]);
                out.push(v.clone());
                from = at;
            }
            out.extend_from_slice(&large[from..]);
            out.into()
        }
    }
}

/// `x \ y`
#[inline(never)]
pub fn diff(x: Elems, y: &Elems) -> Elems {
    if !is_small(y.len(), x.len()) {
        return merge(&x, y, [true, false, false]).into();
    }
    // Where the elements that go are.
    let gone: Vec<usize> = y.iter().filter_map(|v| x.find(v).ok()).collect();
    if gone.is_empty() {
        return x;
    }
    if by_pieces(gone.len(), x.len()) {
        let mut cut = x.cut();
        gone.iter().rev().for_each(|at| cut.remove(*at));
        return cut.into();
    }
    match x.joined() {
        Ok(mut elems) if gone.len() <= FEW => {
            gone.iter().rev().for_each(|at| drop(elems.remove(*at)));
            elems.into()
        }
        Ok(mut elems) => {
            let (mut at, mut next) = (0, gone.iter().peekable());
            elems.retain(|_| {
                at += 1;
                next.next_if(|gone| **gone + 1 == at).is_none()
            });
            elems.into()
        }
        Err(held) => {
            let x = held.whole();
            let (mut out, mut from) = (Vec::with_capacity(x.len() - gone.len()), 0);
            for at in gone {
                out.extend_from_slice(&x[from..at]);
                from = at + 1;
            }
            out.extend_from_slice(&x[from..]);
            out.into()
        }
    }
}

/// One pass over two sets: keeps the elements only in the first, those in both, and those only in the second, as the
/// flags say. The result is ascending and has no duplicates, so it is a set value as it stands (§1.3).
#[inline(never)]
pub fn merge(x: &Elems, y: &Elems, keep: [bool; 3]) -> Vec<Term> {
    match (&*x.0, &*y.0) {
        (Body::Whole(x), Body::Whole(y)) => merged(x.iter(), y.iter(), keep),
        _ => merged(x.iter(), y.iter(), keep),
    }
}

fn merged<'a>(
    mut xs: impl Iterator<Item = &'a Term>,
    mut ys: impl Iterator<Item = &'a Term>,
    [left, both, right]: [bool; 3],
) -> Vec<Term> {
    let (mut a, mut b) = (xs.next(), ys.next());
    let mut out = Vec::new();
    while let (Some(x), Some(y)) = (a, b) {
        let order = canon_cmp(x, y);
        let (keep, v) = match order {
            Ordering::Less => (left, x),
            Ordering::Greater => (right, y),
            Ordering::Equal => (both, x),
        };
        if keep {
            out.push(v.clone());
        }
        if order != Ordering::Greater {
            a = xs.next();
        }
        if order != Ordering::Less {
            b = ys.next();
        }
    }
    if left {
        out.extend(a.into_iter().chain(xs).cloned());
    }
    if right {
        out.extend(b.into_iter().chain(ys).cloned());
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeSet;

    /// Numbers from a small state (xorshift).
    struct Numbers(u64);

    impl Numbers {
        fn below(&mut self, n: u64) -> u64 {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            self.0 % n
        }

        fn set(&mut self, size: u64, range: u64) -> BTreeSet<i64> {
            (0..size).map(|_| self.below(range) as i64).collect()
        }
    }

    /// An element with something below it, or an integer: ascending as the numbers do.
    fn element(n: i64, deep: bool) -> Term {
        if deep {
            Term::Tup(vec![Term::int(n), Term::Str(format!("e{n}").into())].into())
        } else {
            Term::int(n)
        }
    }

    fn elements(set: &BTreeSet<i64>, deep: bool) -> Elems {
        Elems::from(set.iter().map(|n| element(*n, deep)).collect::<Vec<_>>())
    }

    /// The same elements in pieces of any size.
    fn cut_anyhow(set: &Elems, numbers: &mut Numbers) -> Elems {
        let (mut cut, mut rest) = (Cut::default(), &set.iter().cloned().collect::<Vec<_>>()[..]);
        while !rest.is_empty() {
            let (piece, others) =
                rest.split_at((1 + numbers.below(PIECE as u64 + PIECE as u64 / 4) as usize).min(rest.len()));
            cut.push(Arc::new(piece.to_vec()));
            rest = others;
        }
        Elems(Arc::new(Body::Cut(cut)))
    }

    /// What must hold of every set, however it was made.
    fn is_sound(set: &Elems) {
        if let Body::Cut(cut) = &*set.0 {
            let mut end = 0;
            assert_eq!(cut.pieces.len(), cut.ends.len());
            for (piece, wanted) in cut.pieces.iter().zip(&cut.ends) {
                assert!(!piece.is_empty() && piece.len() <= 2 * PIECE, "a piece of {}", piece.len());
                end += piece.len();
                assert_eq!(end, *wanted);
            }
        }
        let elems: Vec<&Term> = set.iter().collect();
        assert_eq!(elems.len(), set.len());
        assert!(elems.windows(2).all(|two| canon_cmp(two[0], two[1]) == Ordering::Less));
        assert!(elems.iter().enumerate().all(|(i, e)| set.get(i) == Some(e) && set.find(e) == Ok(i)));
        assert_eq!(
            (set.get(elems.len()), set.first(), set.last()),
            (None, elems.first().copied(), elems.last().copied())
        );
        assert!(set.iter().rev().eq(elems.iter().rev().copied()));
        assert!(set.stretches().flatten().eq(elems));
    }

    fn hash(t: &Term) -> u64 {
        use std::hash::{DefaultHasher, Hash, Hasher};
        let mut hasher = DefaultHasher::new();
        t.hash(&mut hasher);
        hasher.finish()
    }

    /// Every operation gives what it gives on sets of numbers, whether the caller hands over the only reference, keeps one, or
    /// somebody remembers the set, and in whatever pieces the sets are; and a set that somebody else holds stays what it is.
    #[test]
    fn the_operations_are_those_on_sets_and_change_nothing_that_is_held() {
        let mut numbers = Numbers(0x9E37_79B9_7F4A_7C15);
        let mut results = [0; 3];
        for round in 0..3000u64 {
            let deep = round % 3 == 0;
            let size = [3, 40, 400, 3000][(round % 11 % 4) as usize];
            let (a, b) = (numbers.set(size, 2 * size), numbers.set(1 + round % 29, 2 * size));
            // The large one comes first or second.
            let (a, b) = if round % 5 == 4 { (b, a) } else { (a, b) };
            let one = numbers.below(2 * size) as i64;
            let ops: [(&str, BTreeSet<i64>); 3] = [
                ("insert", a.iter().copied().chain([one]).collect()),
                ("union", a.union(&b).copied().collect()),
                ("diff", a.difference(&b).copied().collect()),
            ];
            for (i, (name, wanted)) in ops.iter().enumerate() {
                for held in ["by nobody", "by another", "weakly", "in pieces"] {
                    let (mut x, mut y) = (elements(&a, deep), elements(&b, deep));
                    let others = x.apart();
                    if round % 2 == 0 {
                        (x, y) = (cut_anyhow(&x, &mut numbers), cut_anyhow(&y, &mut numbers));
                    }
                    let before = x.iter().next().map(std::ptr::from_ref);
                    let (strong, weak, pieces) = match held {
                        "by another" => (Some((x.clone(), y.clone())), None, None),
                        "weakly" => (None, Some(x.downgrade()), None),
                        "in pieces" => (None, None, Some((x.apart(), y.apart()))),
                        _ => (None, None, None),
                    };
                    let place = x.address();
                    let result = match *name {
                        "insert" => insert(element(one, deep), x),
                        "union" => union(x, y),
                        _ => diff(x, &y),
                    };
                    let what = format!("round {round}: {name}, held {held}");
                    assert_eq!(result, elements(wanted, deep), "{what}");
                    is_sound(&result);
                    if let Some((x, y)) = strong.or(pieces) {
                        assert_eq!((&x, &y), (&others, &elements(&b, deep)), "{what}");
                        is_sound(&x);
                    }
                    if let Some(weak) = weak {
                        // It finds the set as it was, or nothing; and nothing else is in its place.
                        match weak.upgrade() {
                            Some(x) => assert_eq!(x, others, "{what}"),
                            None => assert_ne!(result.address(), place, "{what}"),
                        }
                    }
                    // Without another owner the elements mostly stay where they are; to add some they may need more room.
                    let after = result.iter().next().map(std::ptr::from_ref);
                    results[i] += usize::from(held == "by nobody" && after == before);
                }
            }
        }
        let [inserted, united, less] = results;
        assert!(inserted > 500 && united > 20 && less > 500, "{results:?} sets stayed where they were");
    }

    /// However two sets are cut: they are equal, less or greater as their elements say, equal ones have the same hash, and what
    /// they do not have in common is found.
    #[test]
    fn nobody_sees_how_a_set_is_cut() {
        let mut numbers = Numbers(0xD1B5_4A32_D192_ED03);
        let mut same = 0;
        for round in 0..2000u64 {
            let (deep, size) = (round % 3 == 0, [5, 60, 900][(round % 3) as usize]);
            let a = numbers.set(size, 3 * size);
            let mut b = a.clone();
            for _ in 0..numbers.below(4) {
                let n = numbers.below(3 * size) as i64;
                if !b.remove(&n) {
                    b.insert(n);
                }
            }
            let (whole, other) = (elements(&a, deep), elements(&b, deep));
            let x = cut_anyhow(&whole, &mut numbers);
            // Made from the first one step by step, so that they share pieces; or cut by itself.
            let y = if round % 2 == 0 {
                let less = elements(&a.difference(&b).copied().collect(), deep);
                b.difference(&a).fold(diff(x.clone(), &less), |y, n| insert(element(*n, deep), y))
            } else {
                cut_anyhow(&other, &mut numbers)
            };
            is_sound(&y);
            let order = a.iter().cmp(b.iter());
            let gone: Vec<Term> = a.difference(&b).map(|n| element(*n, deep)).collect();
            let come: Vec<Term> = b.difference(&a).map(|n| element(*n, deep)).collect();
            let all = gone.len() + come.len();
            for (x, y) in [(&x, &y), (&whole, &y), (&x, &other), (&whole, &other)] {
                assert_eq!(x == y, a == b, "round {round}");
                let found = difference(x, y, all).expect("no more than that");
                assert_eq!((&found.gone, &found.come), (&gone, &come), "round {round}");
                assert!(all == 0 || difference(x, y, all - 1).is_none(), "round {round}");
                let (s, t) = (Term::Set(x.clone()), Term::Set(y.clone()));
                assert_eq!((s == t, canon_cmp(&s, &t), s.cmp(&t)), (a == b, order, order), "round {round}");
                assert!(a != b || hash(&s) == hash(&t), "round {round}");
                // The same as parts of other terms, with something behind them.
                let pair = |s: &Term, n| Term::Tup(vec![s.clone(), Term::int(n)].into());
                assert_eq!(
                    canon_cmp(&pair(&s, 1), &pair(&t, 2)),
                    order.then(Ordering::Less),
                    "round {round}"
                );
                assert_eq!(
                    canon_cmp(&pair(&s, 2), &pair(&t, 1)),
                    order.then(Ordering::Greater),
                    "round {round}"
                );
                assert!(pair(&s, 1) != pair(&t, 2));
            }
            same += usize::from(a == b);
        }
        assert!((100..1900).contains(&same), "{same} pairs were equal");
    }

    /// A set that is changed while another one like it is held: a change copies a piece and no more.
    #[test]
    fn a_change_of_a_large_set_leaves_the_other_pieces_where_they_are() {
        let mut numbers = Numbers(77);
        let mut set = elements(&(0..100_000).collect(), true);
        set = insert(element(-1, true), set);
        for round in 0..500 {
            let last = set.clone();
            let n = numbers.below(100_000) as i64;
            set = if round % 2 == 0 {
                insert(Term::Tup(vec![Term::int(n), Term::Str("f".into())].into()), set)
            } else {
                diff(set, &vec![last.get(n as usize).unwrap().clone()].into())
            };
            assert_eq!(set.len().abs_diff(last.len()), 1);
            let places = |s: &Elems| s.stretches().map(<[Term]>::as_ptr).collect::<BTreeSet<_>>();
            let new = places(&set).difference(&places(&last)).count();
            assert!((1..=2).contains(&new), "{new} pieces were made");
            let found = difference(&last, &set, 1).unwrap();
            assert_eq!(found.gone.len() + found.come.len(), 1);
        }
        is_sound(&set);
    }

    /// Element by element to nothing, and up again: never a piece without elements, and a small set is in one piece.
    #[test]
    fn a_set_becomes_small_and_large_again() {
        let mut numbers = Numbers(3);
        let mut left: BTreeSet<i64> = (0..3000).collect();
        let mut set = elements(&left, false);
        while let Some(n) = left.iter().nth(numbers.below(left.len().max(1) as u64) as usize).copied() {
            left.remove(&n);
            set = diff(set, &vec![Term::int(n)].into());
            if left.len() % 50 == 0 {
                is_sound(&set);
            }
        }
        assert!(set.is_empty() && !set.is_cut());
        for n in 0..3000 {
            set = insert(Term::int(n * 7919 % 3001), set);
            assert!(set.is_cut() || set.len() <= WHOLE + 1);
        }
        is_sound(&set);
        assert_eq!(set.len(), 3000);
    }

    /// A list of half a million elements in a set that was changed is released without recursion, whoever lets go of it last.
    #[test]
    fn a_long_list_in_a_piece_is_released() {
        let list = |n: i64| crate::builtin::list(&(0..n).map(Term::int).collect::<Vec<_>>());
        for held in [false, true] {
            let first: Elems = (0..2000).map(Term::int).chain([list(500_000)]).collect::<Vec<_>>().into();
            let second = insert(Term::Str("s".into()), if held { first.clone() } else { first });
            assert!(second.is_cut());
            let third = insert(Term::Str("t".into()), second.clone());
            drop(Term::Set(second));
            drop(Term::Tup(vec![Term::Set(third)].into()));
        }
    }

    /// A set in the pieces given.
    fn of_pieces(pieces: Vec<Vec<Term>>) -> Elems {
        let mut cut = Cut::default();
        pieces.into_iter().for_each(|piece| cut.push(Arc::new(piece)));
        Elems(Arc::new(Body::Cut(cut)))
    }

    /// One element more or less where a piece ends or begins, and the pieces around it are the same in both sets.
    #[test]
    fn a_change_at_the_border_of_a_piece_is_seen() {
        let old: BTreeSet<i64> = (0..1500).map(|n| 2 * n).collect();
        let set = insert(Term::int(-2), elements(&old, false)).apart();
        let old: BTreeSet<i64> = old.into_iter().chain([-2]).collect();
        let borders: Vec<i64> = set
            .stretches()
            .flat_map(|piece| [&piece[0], &piece[piece.len() - 1]])
            .map(|t| if let Term::Int(n) = t { n.small().unwrap() } else { unreachable!() })
            .collect();
        assert!(borders.len() > 8);
        for n in borders {
            let others = [n - 1, n + 1].map(|n| {
                let new: BTreeSet<i64> = old.iter().copied().chain([n]).collect();
                (insert(Term::int(n), set.clone()), new)
            });
            let new: BTreeSet<i64> = old.iter().copied().filter(|m| *m != n).collect();
            for (other, new) in
                others.into_iter().chain([(diff(set.clone(), &vec![Term::int(n)].into()), new)])
            {
                is_sound(&other);
                let (s, t) = (Term::Set(set.clone()), Term::Set(other.clone()));
                assert_eq!((canon_cmp(&s, &t), canon_cmp(&t, &s)), (old.cmp(&new), new.cmp(&old)), "{n}");
                assert!(s != t && other == elements(&new, false));
                let found = difference(&set, &other, 1).expect("one element");
                assert_eq!(
                    found.gone,
                    old.difference(&new).copied().map(Term::int).collect::<Vec<_>>(),
                    "{n}"
                );
                assert_eq!(
                    found.come,
                    new.difference(&old).copied().map(Term::int).collect::<Vec<_>>(),
                    "{n}"
                );
            }
        }
    }

    /// A piece of one element beside large ones, into which it does not go, and the element is taken out.
    #[test]
    fn a_piece_that_becomes_empty_goes() {
        let ints = |from: i64, n: i64| (from..from + n).map(Term::int).collect::<Vec<_>>();
        for alone in [0, 1, 2] {
            let size = (PIECE + PIECE / 2) as i64;
            let mut pieces = vec![ints(0, size), ints(1000, size)];
            let n = [-5, 500, 5000][alone];
            pieces.insert(alone, ints(n, 1));
            let set = diff(of_pieces(pieces), &ints(n, 1).into());
            is_sound(&set);
            assert_eq!((set.len(), set.stretches().count()), (2 * size as usize, 2));
        }
    }

    /// The elements are taken from both ends in any order.
    #[test]
    fn the_elements_come_from_both_ends() {
        let mut numbers = Numbers(11);
        for _ in 0..200 {
            let set = cut_anyhow(&elements(&(0..900).collect(), false), &mut numbers);
            let (mut left, mut all) = (0..900, set.iter());
            while !left.is_empty() {
                assert_eq!(all.len(), left.len());
                // Mostly from one end, so that this one goes on into the last piece of the other.
                let (wanted, found) = if numbers.below(900) < left.end as u64 {
                    (left.next_back(), all.next_back())
                } else {
                    (left.next(), all.next())
                };
                assert_eq!(found, wanted.map(Term::int).as_ref());
            }
            assert_eq!((all.next(), all.next_back()), (None, None));
        }
    }

    #[test]
    fn a_weak_reference_is_one_to_a_set_and_not_to_its_like() {
        let set = elements(&(0..2000).collect(), false);
        for set in [insert(Term::int(-1), set.clone()), set] {
            let (weak, like) = (set.downgrade(), set.apart());
            assert!(weak.is_of(&set) && weak.is_of(&set.clone()) && !weak.is_of(&like) && like == set);
            assert!(weak.is_held() && weak.upgrade().is_some_and(|there| there.same(&set)));
            drop(set);
            assert!(!weak.is_held() && weak.upgrade().is_none());
        }
    }

    /// Cut sets in cut sets, deeper than the stack is.
    #[test]
    fn sets_may_be_nested_as_deep_as_memory_allows() {
        let nested = || {
            (0..200_000).fold(Term::int(0), |t, _| Term::Set(of_pieces(vec![vec![Term::int(1)], vec![t]])))
        };
        let (one, two) = (nested(), nested());
        assert!(one == two && canon_cmp(&one, &two) == Ordering::Equal && hash(&one) == hash(&two));
        assert!(!one.any_subterm(true, |t| matches!(t, Term::Var(_))));
    }

    /// A long comparison remembers which pieces it has compared with which: a piece that was equal to one may differ from another.
    #[test]
    fn a_piece_is_compared_with_each_that_stands_beside_it() {
        let filler =
            || Term::Tup((0..3000).map(|n| Term::Tup(vec![Term::int(n)].into())).collect::<Vec<_>>().into());
        let piece = |last: i64| -> Vec<Term> { (0..200).chain([last]).map(Term::int).collect() };
        let shared = Arc::new(piece(300));
        let with = |piece: &Piece| {
            let mut cut = Cut::default();
            cut.push(piece.clone());
            Term::Set(Elems(Arc::new(Body::Cut(cut))))
        };
        // Two sets that share the piece, and one set twice.
        let one = with(&shared);
        let lefts = [vec![filler(), with(&shared), with(&shared)], vec![filler(), one.clone(), one]];
        for left in lefts.map(|parts| Term::Tup(parts.into())) {
            for (last, order) in [(300, Ordering::Equal), (299, Ordering::Greater), (301, Ordering::Less)] {
                let others = [300, last].map(|last| with(&Arc::new(piece(last))));
                let right = Term::Tup([filler()].into_iter().chain(others).collect::<Vec<_>>().into());
                assert_eq!((left == right, canon_cmp(&left, &right)), (order.is_eq(), order), "{last}");
            }
        }
    }

    /// Sets in sets, each level twice, the second time with one element more: they share the pieces, so as a tree the value has more
    /// leaves than anybody can visit.
    #[test]
    fn shared_pieces_are_gone_into_once() {
        let nested = || {
            (0..60).fold(Term::int(0), |inner, _| {
                // Nobody else holds what is in the pieces.
                let elems =
                    (0..700).map(Term::int).chain([Term::Tup(vec![inner].into())]).collect::<Vec<_>>();
                let first = insert(Term::int(-1), elems.into());
                let second = insert(Term::int(-2), first.clone());
                Term::Tup(vec![Term::Set(first), Term::Set(second)].into())
            })
        };
        let begun = std::time::Instant::now();
        let (one, two) = (nested(), nested());
        assert!(!one.any_subterm(true, |t| matches!(t, Term::Var(_))));
        assert_eq!((one == two, canon_cmp(&one, &two)), (true, Ordering::Equal));
        assert!(begun.elapsed().as_secs() < 5, "{:?}", begun.elapsed());
    }
}
