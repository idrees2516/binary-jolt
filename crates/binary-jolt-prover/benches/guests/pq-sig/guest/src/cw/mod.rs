//! Commonware's signature and consensus artifacts as guest statements: Ed25519 verification
//! with ZIP215 semantics under the `union_unique` namespace framing, SLH-DSA-SHA2-128s —
//! the hash-based scheme commonware's `Verifier` pins — under the same framing, and Simplex
//! finalization certificates over an Ed25519 roster under the `N3f1` fault model.
//!
//! The byte conventions follow the pq-sig guests: the public input holds the public claims,
//! the advice holds the untrusted signatures, both end with the [`END`] marker, and the
//! statement returns Keccak-256 of the claims.

pub mod ed25519;
pub mod field;
pub mod point;
pub mod scalar;
pub mod sha512;
pub mod simplex;
pub mod slh;

use crate::keccak::{KECCAK_PAD, Sponge, out_byte, zeroed};

/// The final marker of the public input and the advice, the pq-sig guests' `END`.
pub use crate::END;

/// A byte cursor over a whole input's bytes, for parsing the framed statements.
pub struct Cursor<'a> {
    bytes: &'a [u8],
    at: usize,
}

impl<'a> Cursor<'a> {
    /// A cursor at the start of `bytes`.
    pub fn new(bytes: &'a [u8]) -> Self {
        Cursor { bytes, at: 0 }
    }

    /// The bytes still unread.
    pub fn remaining(&self) -> usize {
        self.bytes.len() - self.at
    }

    /// Takes `n` bytes, or `None` past the end.
    pub fn take(&mut self, n: usize) -> Option<&'a [u8]> {
        let end = self.at.checked_add(n)?;
        let slice = self.bytes.get(self.at..end)?;
        self.at = end;
        Some(slice)
    }

    /// Takes one byte.
    pub fn byte(&mut self) -> Option<u8> {
        self.take(1).map(|one| one[0])
    }

    /// Takes eight bytes, little endian.
    pub fn u64le(&mut self) -> Option<u64> {
        let chunk = self.take(8)?;
        let mut w = [0u8; 8];
        w.copy_from_slice(chunk);
        Some(u64::from_le_bytes(w))
    }

    /// Decodes the commonware codec's varint: seven bits per byte, continuation bit `0x80`,
    /// at most ten bytes.
    pub fn varint(&mut self) -> Option<u64> {
        let mut value: u64 = 0;
        for k in 0..10 {
            let byte = self.byte()?;
            value |= u64::from(byte & 0x7f) << (7 * k);
            if byte & 0x80 == 0 {
                return Some(value);
            }
        }
        None
    }

    /// Requires the zero terminator byte and the `END` marker after it.
    pub fn finish(&mut self) -> Option<()> {
        if self.byte()? != 0 {
            return None;
        }
        if self.u64le()? != END {
            return None;
        }
        Some(())
    }
}

/// Keccak-256 of `bytes`, whole bytes absorbed through the sponge.
pub fn keccak256(bytes: &[u8]) -> [u8; 32] {
    let mut state = zeroed();
    {
        let mut sponge = Sponge::new(&mut state);
        sponge.push_slice(bytes);
        sponge.finish(KECCAK_PAD);
    }
    let mut out = [0u8; 32];
    for k in 0..32 {
        out[k] = out_byte(&state, k);
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    #[cfg(not(target_os = "none"))]
    use alloc::format;
    #[cfg(not(target_os = "none"))]
    use alloc::string::String;
    #[cfg(not(target_os = "none"))]
    use alloc::string::ToString;

    #[test]
    fn keccak_matches_the_reference_crate() {
        // The guest's sponge is the same permutation the host `keccak256` crate runs, the
        // arbiter the whole pq-sig pipeline checks against.
        for message in [
            &b""[..],
            b"abc",
            b"the quick brown fox",
            &[0u8; 135],
            &[7u8; 136],
            &[7u8; 137],
        ] {
            assert_eq!(
                keccak256(message),
                ::keccak256::hash(message),
                "message length {}",
                message.len()
            );
        }
    }

    #[test]
    fn cursor_varints() {
        let bytes = [0x00, 0xac, 0x02, 0x80, 0x80, 0x01];
        let mut cursor = Cursor::new(&bytes);
        assert_eq!(cursor.varint(), Some(0));
        assert_eq!(cursor.varint(), Some(300));
        assert_eq!(cursor.varint(), Some(16384));
        assert_eq!(cursor.remaining(), 0);
        assert_eq!(cursor.varint(), None);
    }
}
