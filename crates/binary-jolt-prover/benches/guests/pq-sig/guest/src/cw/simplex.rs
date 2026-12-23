//! The Simplex consensus certificate as a guest statement, the commonware artifact a light
//! client or bridge proves: a `2f+1` quorum of an Ed25519 roster finalized the subject
//! `(epoch, view, parent, payload)` under the `_FINALIZE` namespace.
//!
//! Public claims: `varint(n) || roster_digest[32] || varint(epoch) || varint(view) ||
//! varint(parent) || payload[32] || varint(len(ns)) || ns || 0 || END`.
//! The roster digest is Keccak-256 of the roster's public keys concatenated.
//!
//! Advice: `n x 32B` roster keys, `ceil(n/8)` bitmap bytes, `varint(q) || q x 64B`
//! signatures, `END`. The bitmap marks the signing participants; the signatures follow in
//! signer order, exactly the commonware individual certificate's shape.
//!
//! The statement allocates nothing: fixed buffers on the stack, the roster hashed streaming
//! from the advice's bytes, and every signature verified in place at its offset.

use super::ed25519::verify_namespaced as verify;
use super::{Cursor, keccak256};
use crate::keccak::{Input, KECCAK_PAD, Sponge, zeroed};

/// The largest roster the statement takes: 512 validators keep the advice under 50 KiB.
pub const MAX_ROSTER: u64 = 512;

/// The longest base namespace the statement takes, keeping the framed subject in one buffer.
pub const MAX_NAMESPACE: usize = 96;

/// The fault model's quorum, commonware's `N3f1`: `n - f` with `f = (n - 1) / 3`, which for
/// `n = 3f+1` is `2f+1`.
pub fn quorum(n: u64) -> u64 {
    n - (n - 1) / 3
}

/// The `_FINALIZE` namespace of a base namespace: the commonware `union`.
pub fn finalize_namespace(namespace: &[u8]) -> [u8; MAX_NAMESPACE + 9] {
    let mut ns = [0u8; MAX_NAMESPACE + 9];
    ns[..namespace.len()].copy_from_slice(namespace);
    let suffix = b"_FINALIZE";
    ns[namespace.len()..namespace.len() + suffix.len()].copy_from_slice(suffix);
    ns
}

/// Writes the varint of `value` at `at` of the buffer, returning the bytes written.
fn write_varint(mut value: u64, buffer: &mut [u8], at: usize) -> Option<usize> {
    let mut wrote = 0;
    loop {
        if at + wrote >= buffer.len() {
            return None;
        }
        let mut byte = (value & 0x7f) as u8;
        value >>= 7;
        if value != 0 {
            byte |= 0x80;
        }
        buffer[at + wrote] = byte;
        wrote += 1;
        if value == 0 {
            return Some(wrote);
        }
    }
}

/// The certificate statement: verifies the quorum, the roster digest and every signature, and
/// returns Keccak-256 of the claims. `None` is the run's failure.
pub fn finalization_certificate(claims: &Input<'_>, advice: &Input<'_>) -> Option<[u8; 32]> {
    // The public claims.
    let claim_bytes = claims.bytes();
    let mut claim_cursor = Cursor::new(claim_bytes);
    let n = claim_cursor.varint()?;
    if n == 0 || n > MAX_ROSTER {
        return None;
    }
    let roster_digest: [u8; 32] = claim_cursor.take(32)?.try_into().ok()?;
    let epoch = claim_cursor.varint()?;
    let view = claim_cursor.varint()?;
    let parent = claim_cursor.varint()?;
    let payload: [u8; 32] = claim_cursor.take(32)?.try_into().ok()?;
    let ns_len = claim_cursor.varint()? as usize;
    if ns_len == 0 || ns_len > MAX_NAMESPACE {
        return None;
    }
    let namespace = claim_cursor.take(ns_len)?;
    let claims_end = claim_cursor.at;
    claim_cursor.finish()?;

    // The untrusted advice: the roster, the bitmap and the signatures, all at known offsets.
    let advice_bytes = advice.bytes();
    let mut advice_cursor = Cursor::new(advice_bytes);
    let roster_offset = advice_cursor.at;
    if advice_cursor.take((n as usize) * 32).is_none() {
        return None;
    }
    let bitmap_len = n.div_ceil(8) as usize;
    let bitmap_offset = advice_cursor.at;
    if advice_cursor.take(bitmap_len).is_none() {
        return None;
    }
    let q = advice_cursor.varint()?;
    if q == 0 || q > n {
        return None;
    }
    let signatures_offset = advice_cursor.at;
    if advice_cursor.take((q as usize) * 64).is_none() {
        return None;
    }
    if advice_cursor.u64le()? != super::END {
        return None;
    }

    // The roster digest binds the advice's roster to the claims, hashed streaming.
    {
        let mut state = zeroed();
        {
            let mut sponge = Sponge::new(&mut state);
            sponge.push_slice(&advice_bytes[roster_offset..roster_offset + (n as usize) * 32]);
            sponge.finish(KECCAK_PAD);
        }
        let mut digest = [0u8; 32];
        for k in 0..32 {
            digest[k] = crate::keccak::out_byte(&state, k);
        }
        if digest != roster_digest {
            return None;
        }
    }

    // The bitmap's weight must match the signature count and reach the quorum. A set bit
    // beyond the roster is rejected outright, as commonware's participant lookup would be.
    let bitmap = &advice_bytes[bitmap_offset..bitmap_offset + bitmap_len];
    let mut count = 0u64;
    for bit in 0..(bitmap_len as u64) * 8 {
        let set = bitmap[(bit / 8) as usize] >> (bit % 8) & 1 == 1;
        if set {
            if bit >= n {
                return None;
            }
            count += 1;
        }
    }
    if count != q || count < quorum(n) {
        return None;
    }

    // The subject message: `varint(epoch) || varint(view) || varint(parent) || payload`, the
    // commonware `Proposal::encode()`.
    let mut subject = [0u8; 62];
    let mut at = 0;
    for value in [epoch, view, parent] {
        at += write_varint(value, &mut subject, at)?;
    }
    subject[at..at + 32].copy_from_slice(&payload);
    at += 32;
    let subject = &subject[..at];

    // Every set participant's signature verifies over the framed subject: the commonware
    // `union_unique(namespace, subject)` framing.
    let namespace_full = finalize_namespace(namespace);
    let namespace_full = &namespace_full[..ns_len + 9];
    let mut sig = 0usize;
    for participant in 0..n {
        let signed = bitmap[(participant / 8) as usize] >> (participant % 8) & 1 == 1;
        if !signed {
            continue;
        }
        let public: [u8; 32] = advice_bytes[roster_offset + (participant as usize) * 32
            ..roster_offset + (participant as usize + 1) * 32]
            .try_into()
            .ok()?;
        let signature: [u8; 64] = advice_bytes
            [signatures_offset + sig * 64..signatures_offset + (sig + 1) * 64]
            .try_into()
            .ok()?;
        if !super::ed25519::verify_namespaced(&public, namespace_full, subject, &signature) {
            return None;
        }
        sig += 1;
    }
    Some(keccak256(&claim_bytes[..claims_end]))
}

/// The batch Ed25519 statement: `count` raw signature verifications, claims first and
/// signatures in advice, each under no namespace.
///
/// Public claims: `varint(count) || (pk[32] || varint(len(msg)) || msg) * count || 0 || END`.
/// Advice: `count x 64B` signatures, `END`.
pub fn ed25519_batch(claims: &Input<'_>, advice: &Input<'_>) -> Option<[u8; 32]> {
    // The public claims, parsed once to find their extent.
    let claim_bytes = claims.bytes();
    let advice_bytes = advice.bytes();
    let mut claim_cursor = Cursor::new(claim_bytes);
    let count = claim_cursor.varint()?;
    if count == 0 || count > 1024 {
        return None;
    }
    let ns_len = claim_cursor.varint()? as usize;
    if ns_len == 0 || ns_len > MAX_NAMESPACE {
        return None;
    }
    let namespace = claim_cursor.take(ns_len)?;
    for _ in 0..count {
        claim_cursor.take(32)?;
        let msg_len = claim_cursor.varint()? as usize;
        claim_cursor.take(msg_len)?;
    }
    let claims_end = claim_cursor.at;
    claim_cursor.finish()?;

    // The advice: `count` signatures and the END marker.
    let mut advice_cursor = Cursor::new(advice_bytes);
    if advice_cursor.take((count as usize) * 64).is_none() {
        return None;
    }
    if advice_cursor.u64le()? != super::END {
        return None;
    }

    // Every signature verifies over its claim's message under the namespace, reparsed forward
    // from the claims: the commonware `union_unique` framing.
    let mut at = varint_width(count) + varint_width(ns_len as u64) + ns_len;
    for k in 0..count as usize {
        let public: [u8; 32] = claim_bytes[at..at + 32].try_into().ok()?;
        at += 32;
        let (msg_len, width) = read_varint(claim_bytes, at)?;
        let message = claim_bytes.get(at + width..at + width + msg_len)?;
        at += width + msg_len;
        let signature: [u8; 64] = advice_bytes[k * 64..(k + 1) * 64].try_into().ok()?;
        if !verify(&public, namespace, message, &signature) {
            return None;
        }
    }
    Some(keccak256(&claim_bytes[..claims_end]))
}

/// The width of the varint of `value`, one byte per seven bits.
fn varint_width(mut value: u64) -> usize {
    let mut width = 1;
    while value >= 128 {
        value >>= 7;
        width += 1;
    }
    width
}

/// Reads the varint at `at`, returning its value and width.
fn read_varint(bytes: &[u8], at: usize) -> Option<(usize, usize)> {
    let mut value: u64 = 0;
    for k in 0..10 {
        let byte = *bytes.get(at + k)?;
        value |= u64::from(byte & 0x7f) << (7 * k);
        if byte & 0x80 == 0 {
            return Some((value as usize, k + 1));
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;
    #[cfg(not(target_os = "none"))]
    use alloc::vec;
    #[cfg(not(target_os = "none"))]
    use alloc::vec::Vec;

    #[test]
    fn quorum_sizes() {
        // N3f1: 4 validators need 3, 7 need 5, 100 need 67.
        assert_eq!(quorum(4), 3);
        assert_eq!(quorum(7), 5);
        assert_eq!(quorum(100), 67);
        assert_eq!(quorum(1), 1);
    }

    #[test]
    fn varint_widths() {
        assert_eq!(varint_width(0), 1);
        assert_eq!(varint_width(127), 1);
        assert_eq!(varint_width(128), 2);
        assert_eq!(varint_width(300), 2);
        assert_eq!(varint_width(16383), 3 - 1);
    }

    #[test]
    fn namespace_suffix() {
        let namespace = finalize_namespace(b"bridge");
        assert_eq!(&namespace[..6], b"bridge");
        assert_eq!(&namespace[6..15], b"_FINALIZE");
    }

    #[test]
    fn read_varint_roundtrip() {
        let bytes = [0xac, 0x02, 0x80, 0x80, 0x01, 0x00];
        assert_eq!(read_varint(&bytes, 0), Some((300, 2)));
        assert_eq!(read_varint(&bytes, 2), Some((16384, 3)));
        assert_eq!(read_varint(&bytes, 5), Some((0, 1)));
    }
}
