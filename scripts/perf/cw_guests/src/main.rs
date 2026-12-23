//! Writes the commonware guests' public input, untrusted advice and expected digest, signing
//! with the real commonware `ed25519` and SLH-DSA implementations from the monorepo clone, and
//! cross-checking the guest statement on the host before writing.
//!
//! `cw-fixtures OUT_DIR` writes `OUT_DIR/cw-simplex-cert/{input,advice,expected}.bin` (a
//! 3-of-4 Simplex finalization certificate over a deterministic subject),
//! `OUT_DIR/cw-ed25519/{input,advice,expected}.bin` (a batch of raw Ed25519 verifications) and
//! `OUT_DIR/cw-slh-dsa/{input,advice,expected}.bin` (a commonware SLH-DSA-SHA2-128s signature,
//! the hash-based scheme, verified under the `union_unique` framing).

use commonware_cryptography::{ed25519, Signer as _};
use commonware_cryptography_slh_dsa::{PrivateKey as SlhPrivateKey, SlhDsaSha2_128s};
use commonware_math::algebra::Random as _;
use pq_sig_guest::cw::{keccak256, simplex, slh};
use pq_sig_guest::keccak::{Input, padded_words};

/// The number of validators: 3f+1 with f = 1, so the certificate needs 3 signatures.
const ROSTER: usize = 4;
/// The deterministic subject: epoch 5, view 2, parent 1, a fixed payload digest.
const EPOCH: u64 = 5;
const VIEW: u64 = 2;
const PARENT: u64 = 1;
/// The base namespace commonware's simplex derives `_FINALIZE` from.
const NAMESPACE: &[u8] = b"cw-guest";

fn varint(mut value: u64, out: &mut Vec<u8>) {
    loop {
        let mut byte = (value & 0x7f) as u8;
        value >>= 7;
        if value != 0 {
            byte |= 0x80;
        }
        out.push(byte);
        if value == 0 {
            return;
        }
    }
}

/// The deterministic validator key at index `i`, commonware's seed-derived Ed25519 key.
fn validator(i: u64) -> ed25519::PrivateKey {
    // `PrivateKey::from_seed(i)`: the same derivation the commonware certificate tests use.
    ed25519::PrivateKey::from_seed(i)
}

fn main() {
    let out = std::env::args().nth(1).expect("usage: cw-fixtures OUT_DIR");
    std::fs::create_dir_all(&out).expect("create the output directory");

    // The Simplex finalization certificate: a 3-of-4 quorum over the subject.
    let keys: Vec<_> = (0..ROSTER as u64).map(validator).collect();
    let publics: Vec<_> = keys.iter().map(|k| k.public_key()).collect();
    let mut roster = Vec::new();
    for public in &publics {
        roster.extend_from_slice(public.as_ref());
    }
    let roster_digest = keccak256(&roster);

    // The subject: `varint(epoch) || varint(view) || varint(parent) || payload`, the commonware
    // `Proposal::encode()`.
    let payload: [u8; 32] = core::array::from_fn(|k| (0xA5 ^ (k as u8)).wrapping_mul(31).wrapping_add(7));
    let mut subject = Vec::new();
    varint(EPOCH, &mut subject);
    varint(VIEW, &mut subject);
    varint(PARENT, &mut subject);
    subject.extend_from_slice(&payload);

    // The signatures: the first three validators sign `union_unique(base || "_FINALIZE", subject)`.
    let namespace: Vec<u8> = [NAMESPACE, b"_FINALIZE"].concat();
    let signers = 0..simplex::quorum(ROSTER as u64) as usize;
    let mut signatures = Vec::new();
    for k in signers {
        let signature = keys[k].sign(&namespace, &subject);
        signatures.extend_from_slice(signature.as_ref());
    }

    // The public claims.
    let mut claims = Vec::new();
    varint(ROSTER as u64, &mut claims);
    claims.extend_from_slice(&roster_digest);
    varint(EPOCH, &mut claims);
    varint(VIEW, &mut claims);
    varint(PARENT, &mut claims);
    claims.extend_from_slice(&payload);
    varint(NAMESPACE.len() as u64, &mut claims);
    claims.extend_from_slice(NAMESPACE);
    claims.push(0);
    claims.extend_from_slice(&pq_sig_guest::END.to_le_bytes());

    // The advice: roster keys, the bitmap of the first three signers, the count and the
    // signatures.
    let mut advice = roster;
    let mut bitmap = vec![0u8; ROSTER.div_ceil(8)];
    for k in 0..3 {
        bitmap[k / 8] |= 1 << (k % 8);
    }
    advice.extend_from_slice(&bitmap);
    varint(3, &mut advice);
    advice.extend_from_slice(&signatures);
    advice.extend_from_slice(&pq_sig_guest::END.to_le_bytes());

    let expected = keccak256(&claims[..claims.len() - 9]);
    write(
        format!("{out}/cw-simplex-cert"),
        &claims,
        &advice,
        expected,
        simplex::finalization_certificate,
    );

    // The batch statement: every validator signs a message under the `cw-batch` namespace.
    let messages: Vec<Vec<u8>> = (0..ROSTER)
        .map(|k| core::iter::repeat(0xC0 + k as u8).take(32 + 23 * k).collect())
        .collect();
    let mut batch_claims = Vec::new();
    varint(ROSTER as u64, &mut batch_claims);
    varint(b"cw-batch".len() as u64, &mut batch_claims);
    batch_claims.extend_from_slice(b"cw-batch");
    for (public, message) in publics.iter().zip(messages.iter()) {
        batch_claims.extend_from_slice(public.as_ref());
        varint(message.len() as u64, &mut batch_claims);
        batch_claims.extend_from_slice(message);
    }
    batch_claims.push(0);
    batch_claims.extend_from_slice(&pq_sig_guest::END.to_le_bytes());
    let mut batch_advice = Vec::new();
    for (k, message) in messages.iter().enumerate() {
        let signature = keys[k].sign(b"cw-batch", message);
        batch_advice.extend_from_slice(signature.as_ref());
    }
    batch_advice.extend_from_slice(&pq_sig_guest::END.to_le_bytes());
    let batch_expected = keccak256(&batch_claims[..batch_claims.len() - 9]);
    write(
        format!("{out}/cw-ed25519"),
        &batch_claims,
        &batch_advice,
        batch_expected,
        simplex::ed25519_batch,
    );

    // The SLH-DSA batch: one commonware SLH-DSA-SHA2-128s signature — the hash-based scheme —
    // under the `cw-slh` namespace, `union_unique`-framed by commonware's own `Signer`.
    let mut rng = commonware_utils::test_rng();
    let slh_signer = SlhPrivateKey::<SlhDsaSha2_128s>::random(&mut rng);
    let slh_public = slh_signer.public_key();
    let slh_message: Vec<u8> = (0..40u8).map(|k| 0x5A ^ k).collect();
    let slh_signature = slh_signer.sign(b"cw-slh", &slh_message);
    let mut slh_claims = Vec::new();
    varint(1, &mut slh_claims);
    varint(b"cw-slh".len() as u64, &mut slh_claims);
    slh_claims.extend_from_slice(b"cw-slh");
    slh_claims.extend_from_slice(slh_public.as_ref());
    varint(slh_message.len() as u64, &mut slh_claims);
    slh_claims.extend_from_slice(&slh_message);
    slh_claims.push(0);
    slh_claims.extend_from_slice(&pq_sig_guest::END.to_le_bytes());
    let mut slh_advice = Vec::new();
    slh_advice.extend_from_slice(slh_signature.as_ref());
    slh_advice.extend_from_slice(&pq_sig_guest::END.to_le_bytes());
    let slh_expected = keccak256(&slh_claims[..slh_claims.len() - 9]);
    write(
        format!("{out}/cw-slh-dsa"),
        &slh_claims,
        &slh_advice,
        slh_expected,
        slh::slh_batch,
    );
}

/// Writes the three files after checking the guest's statement accepts them, the same
/// discipline the pq-sig inputs crate keeps.
fn write(
    dir: String,
    input: &[u8],
    advice: &[u8],
    expected: [u8; 32],
    statement: fn(&Input<'_>, &Input<'_>) -> Option<[u8; 32]>,
) {
    let input_words = padded_words(input);
    let advice_words = padded_words(advice);
    let verdict = statement(
        &Input::new(&input_words, input.len()).expect("padded input"),
        &Input::new(&advice_words, advice.len()).expect("padded advice"),
    );
    if verdict != Some(expected) {
        panic!(
            "the guest's statement disagrees: {:?} != {:?}",
            verdict, expected
        );
    }
    std::fs::create_dir_all(&dir).expect("create the guest directory");
    std::fs::write(format!("{dir}/input.bin"), input).expect("write the input");
    std::fs::write(format!("{dir}/advice.bin"), advice).expect("write the advice");
    std::fs::write(format!("{dir}/expected.bin"), expected).expect("write the digest");
    println!(
        "{}: {} public input bytes, {} advice bytes, digest {}",
        dir,
        input.len(),
        advice.len(),
        expected.iter().map(|b| format!("{b:02x}")).collect::<String>()
    );
}
