//! A quick hash for tables of millions of constants.

use std::hash::{BuildHasher, Hasher, RandomState};

/// The hashes of one table. Every table has a seed of its own that nobody knows, so nobody can
/// write a file whose constants all fall on one place.
#[derive(Clone, Copy, Debug)]
pub struct Seed(u64, u64);

impl Default for Seed {
    fn default() -> Seed {
        let random = RandomState::new();
        Seed(random.hash_one(0u8), random.hash_one(1u8))
    }
}

impl BuildHasher for Seed {
    type Hasher = Mix;
    fn build_hasher(&self) -> Mix {
        Mix { state: self.0, key: self.1 }
    }
}

/// A hash that multiplies and folds, sixteen bytes at a time. Both factors hold something that
/// is not known outside, so no input makes a product that forgets what came before it.
#[derive(Clone, Copy, Debug)]
pub struct Mix {
    state: u64,
    key: u64,
}

impl Mix {
    fn fold(&mut self, a: u64, b: u64) {
        let product = u128::from(self.state ^ a) * u128::from(self.key ^ b);
        self.state = product as u64 ^ (product >> 64) as u64;
    }
}

impl Hasher for Mix {
    fn write(&mut self, bytes: &[u8]) {
        let word = |b: &[u8]| match b.first_chunk::<8>() {
            Some(bytes) => u64::from_le_bytes(*bytes),
            None => b.iter().rev().fold(0, |w, b| w << 8 | u64::from(*b)),
        };
        let mut chunks = bytes.chunks_exact(16);
        for chunk in &mut chunks {
            let (a, b) = chunk.split_at(8);
            self.fold(word(a), word(b));
        }
        let rest = chunks.remainder();
        let (a, b) = rest.split_at(rest.len().min(8));
        self.fold(word(a), word(b) ^ (bytes.len() as u64) << 56);
    }

    fn write_i64(&mut self, n: i64) {
        self.fold(n as u64, 0);
    }

    fn finish(&self) -> u64 {
        let mut last = *self;
        last.fold(0x9E37_79B9_7F4A_7C15, 0xD6E8_FEB8_6659_FD93);
        last.state
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::HashSet;

    /// Constants as files hold them, and as somebody might choose them: hardly two hashes agree in
    /// their upper or in their lower 32 bits.
    #[test]
    fn hashes_are_spread() {
        let seed = Seed::default();
        let names = (0..50_000).map(|i| seed.hash_one(format!("http://example.org/resource/{i}")));
        let zeros = (0..1_000).map(|n| seed.hash_one("\0".repeat(n)));
        let numbers = (0..50_000i64).map(|n| seed.hash_one(n << 40));
        for hashes in [names.collect::<Vec<u64>>(), zeros.collect(), numbers.collect()] {
            for part in [|h: &u64| h >> 32, |h: &u64| h & 0xFFFF_FFFF] {
                let distinct: HashSet<u64> = hashes.iter().map(part).collect();
                assert!(distinct.len() + 20 > hashes.len(), "{} of {}", distinct.len(), hashes.len());
            }
        }
    }
}
