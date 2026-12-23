//! Commonware's SLH-DSA-SHA2-128s batch verification as a guest statement: the
//! hash-based signature scheme the commonware `Verifier` trait pins, verified
//! under the `union_unique` namespace framing — the same byte sequence the
//! commonware `Signer`/`Verifier` pair signs and checks: `varint(len(ns)) || ns
//! || msg` — with pure SLH-DSA's empty-context prefix folded into `H_msg`.
//!
//! Public claims: `varint(count) || varint(ns_len) || ns || count × (vk[64] ||
//! varint(len) || msg) || 0 || END`. Untrusted advice: `count` signatures of
//! 7856 bytes, each whole words, and `END`. A batch verifier returns
//! Keccak-256 of the claims it checked, or `None` — one failed signature, one
//! malformed stream, one unsorted or oversized parse.

use super::{keccak256, Cursor, END};
use crate::keccak::Input;
use crate::slh::sha2::verify_parts;
use crate::slh::shake::{PK, SIGNATURE, SIGNATURE_WORDS};

/// The longest namespace the statement takes, keeping the framing bounded.
pub const MAX_NAMESPACE: usize = 96;

/// The longest message the statement takes, so one claim cannot unbound the stream.
pub const MAX_MESSAGE: usize = 64;

/// The count bound, the same cap the Ed25519 batch statement takes.
pub const MAX_BATCH: u64 = 1024;

/// Writes the varint of `value` at `at` of the buffer, returning the bytes written.
fn write_varint(mut value: u64, buffer: &mut [u8], at: usize) -> Option<usize> {
    let mut wrote = 0;
    loop {
        if wrote >= 10 || at + wrote >= buffer.len() {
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

/// The width of the varint of `value`, one byte per seven bits.
fn varint_width(mut value: u64) -> usize {
    let mut width = 1;
    while value >= 128 {
        value >>= 7;
        width += 1;
    }
    width
}

/// The batch verification: every signature verifies over its claim's message under the
/// namespace, the commonware `union_unique` framing, and the digest binds the claims.
pub fn slh_batch(claims: &Input<'_>, advice: &Input<'_>) -> Option<[u8; 32]> {
    // The public claims, parsed once to find their extent.
    let claim_bytes = claims.bytes();
    let advice_bytes = advice.bytes();
    let mut claim_cursor = Cursor::new(claim_bytes);
    let count = claim_cursor.varint()?;
    if count == 0 || count > MAX_BATCH {
        return None;
    }
    let ns_len = claim_cursor.varint()? as usize;
    if ns_len == 0 || ns_len > MAX_NAMESPACE {
        return None;
    }
    let namespace = claim_cursor.take(ns_len)?;
    for _ in 0..count {
        claim_cursor.take(PK)?;
        let msg_len = claim_cursor.varint()? as usize;
        if msg_len == 0 || msg_len > MAX_MESSAGE {
            return None;
        }
        claim_cursor.take(msg_len)?;
    }
    let claims_end = claim_cursor.at;
    claim_cursor.finish()?;

    // The advice: `count` signatures, each whole words, and the END marker.
    let signature_bytes = count as usize * SIGNATURE;
    if !advice.holds(0, signature_bytes) {
        return None;
    }
    let mut advice_cursor = Cursor::new(advice_bytes);
    if advice_cursor.take(signature_bytes).is_none() {
        return None;
    }
    if advice_cursor.u64le()? != END {
        return None;
    }

    // The framing of the namespace, materialized once: `varint(len(ns)) || ns`.
    let mut framed_ns = [0u8; 10 + MAX_NAMESPACE];
    let width = write_varint(ns_len as u64, &mut framed_ns, 0)?;
    framed_ns[width..width + ns_len].copy_from_slice(namespace);

    // Every signature verifies over its claim's message under the namespace, reparsed
    // forward from the claims: the commonware `union_unique` framing, hashed unjoined.
    let mut at = varint_width(count) + varint_width(ns_len as u64) + ns_len;
    for k in 0..count as usize {
        let vk = at;
        at += PK;
        let (msg_len, width) = read_varint(claim_bytes, at)?;
        let message = claim_bytes.get(at + width..at + width + msg_len)?;
        at += width + msg_len;
        let sig: &[u64; SIGNATURE_WORDS] = advice.array::<SIGNATURE_WORDS>(k * SIGNATURE_WORDS)?;
        if !verify_parts(claims, vk, &[&framed_ns[..width + ns_len], message], sig) {
            return None;
        }
    }
    Some(keccak256(&claim_bytes[..claims_end]))
}

#[cfg(test)]
mod tests {
    use super::*;
    #[cfg(not(target_os = "none"))]
    use alloc::vec::Vec;
    #[cfg(not(target_os = "none"))]
    use alloc::vec;
    use crate::keccak::padded_words;

    fn run(claims: &[u8], advice: &[u8]) -> Option<[u8; 32]> {
        let claim_words = padded_words(claims);
        let advice_words = padded_words(advice);
        slh_batch(
            &Input::new(&claim_words, claims.len()).expect("padded claims"),
            &Input::new(&advice_words, advice.len()).expect("padded advice"),
        )
    }

    #[cfg(not(target_os = "none"))]
    fn signed(ns: &[u8], msg: &[u8]) -> (Vec<u8>, Vec<u8>) {
        use slh_dsa::signature::{Keypair, Signer};
        use slh_dsa::{Sha2_128s, SigningKey};
        let key = SigningKey::<Sha2_128s>::slh_keygen_internal(&[5; 16], &[6; 16], &[7; 16]);
        // The commonware framing: the signature is over `union_unique(ns, msg)`.
        let framing: Vec<u8> = [write_varint_test(ns.len()), ns.to_vec(), msg.to_vec()].concat();
        let signature = key.sign(&framing).to_vec();
        let claims: Vec<u8> = [
            write_varint_test(1),
            write_varint_test(ns.len()),
            ns.to_vec(),
            key.verifying_key().to_bytes().to_vec(),
            write_varint_test(msg.len()),
            msg.to_vec(),
            vec![0],
            END.to_le_bytes().to_vec(),
        ]
        .concat();
        let advice = [signature.as_slice(), &END.to_le_bytes()].concat();
        (claims, advice)
    }

    #[cfg(not(target_os = "none"))]
    fn write_varint_test(mut value: usize) -> Vec<u8> {
        let mut out = Vec::new();
        loop {
            let mut byte = (value & 0x7f) as u8;
            value >>= 7;
            if value != 0 {
                byte |= 0x80;
            }
            out.push(byte);
            if value == 0 {
                return out;
            }
        }
    }

    #[cfg(not(target_os = "none"))]
    #[test]
    fn batch_verifies_under_the_framing() {
        for (ns, msg) in [
            (&b"cw-batch"[..], &b"commonware slh-dsa"[..]),
            (&b"n"[..], &[0u8; 64]),
        ] {
            let (claims, advice) = signed(ns, msg);
            assert_eq!(
                run(&claims, &advice),
                Some(::keccak256::hash(&claims[..claims.len() - 9])),
                "ns {} msg {}",
                ns.len(),
                msg.len()
            );
        }
    }

    #[cfg(not(target_os = "none"))]
    #[test]
    fn batch_rejects_mutations() {
        let (claims, advice) = signed(b"cw-batch", b"reject me");
        assert!(run(&claims, &advice).is_some());
        // One flipped bit in every claim byte and every twelfth advice byte: each must fail.
        for at in 0..claims.len() - 8 {
            let mut flipped = claims.clone();
            flipped[at] ^= 1;
            assert!(run(&flipped, &advice).is_none(), "claim byte {at}");
        }
        for at in (0..advice.len() - 8).step_by(12) {
            let mut flipped = advice.clone();
            flipped[at] ^= 1;
            assert!(run(&claims, &flipped).is_none(), "advice byte {at}");
        }
    }
}
