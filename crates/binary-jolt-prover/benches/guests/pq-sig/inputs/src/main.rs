//! Writes a `lean-agg` or SLH-DSA public input, untrusted advice, and expected digest.
//!
//! `pq-sig-inputs XMSS SPHINCS OUT_DIR` writes `OUT_DIR/input.bin` (public claims + `END`),
//! `OUT_DIR/advice.bin` (untrusted signatures + `END`), and `OUT_DIR/expected.bin` (32-byte digest).
//! The signers are leanVM's (`crates/aggregation/src/signers_cache.rs` at the pinned commit): leanXMSS signer `k`
//! has its own key, pruned to 16 leaf indices from `FIRST_LEAF`, and signs one shared message at leaf index
//! `FIRST_LEAF + k % 16`; leanSPHINCS signer `k` has its own key and message. The claims are sorted as leanVM's
//! `aggregate` sorts them.

use claims::AggregateClaims;
use lean_sphincs::{
    LeanSphincsPublicKey, LeanSphincsSignature, MESSAGE_LEN as SPHINCS_MESSAGE_LEN,
    Message as SphincsMessage, SecretKey,
};
use lean_xmss::{
    LeafIndex, LeanXmssExpandedSecretKey, LeanXmssPublicKey, LeanXmssSignature,
    Message as XmssMessage, SECRET_KEY_LEN,
};
use pq_sig_guest::keccak::{Input, padded_words};
use pq_sig_guest::quasi::{self, COHORT_187, Profile, STRIPED_70};
use pq_sig_guest::quasi::cohorts::{self as multi, Cohorts};
use pq_sig_guest::quasi::ternary::{self as ternary_mod, Ternary};
use pq_sig_guest::slh::MESSAGE_LEN;
use pq_sig_guest::{END, aggregate_inputs};
use rand::{Rng, SeedableRng, rngs::StdRng};
use rayon::prelude::*;
use slh_dsa::signature::{Keypair, Signer};
use slh_dsa::{ParameterSet, Sha2_128s, Shake128s, SigningKey, VerifyingKeyLen};
use std::{
    error::Error,
    path::{Path, PathBuf},
};
use typenum::Unsigned;

const MESSAGE_IDS: u32 = 16;
const FIRST_LEAF: LeafIndex = 0xB2D0_5EF8;

fn xmss_signer(k: usize) -> (LeanXmssPublicKey, XmssMessage, LeanXmssSignature) {
    let mut seed = [10; SECRET_KEY_LEN];
    seed[..8].copy_from_slice(&(k as u64).to_le_bytes());
    let key = LeanXmssExpandedSecretKey::pruned(&seed, FIRST_LEAF..=FIRST_LEAF + MESSAGE_IDS - 1)
        .expect("a range of leaf indices");
    let message = core::array::from_fn(|i| (i * 5 + 1) as u8);
    let leaf = FIRST_LEAF + k as u32 % MESSAGE_IDS;
    (
        key.public_key(),
        message,
        lean_xmss::sign(&key, &message, leaf),
    )
}

fn sphincs_signer(k: usize) -> (LeanSphincsPublicKey, SphincsMessage, LeanSphincsSignature) {
    let secret: SecretKey = StdRng::seed_from_u64(0x5F1A_C500 ^ k as u64).random();
    let mut message = [0xC5; SPHINCS_MESSAGE_LEN];
    message[..8].copy_from_slice(&(k as u64).to_le_bytes());
    (
        lean_sphincs::key_gen(&secret),
        message,
        lean_sphincs::sign(&secret, &message),
    )
}

fn main() -> Result<(), Box<dyn Error>> {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match args.as_slice() {
        [scheme, count, out] if scheme == "slh-dsa-shake-128s" => slh_dsa_batch::<Shake128s>(
            count.parse()?,
            out.into(),
            pq_sig_guest::slh::verify_batch_shake_128s,
        ),
        [scheme, count, out] if scheme == "slh-dsa-sha2-128s" => slh_dsa_batch::<Sha2_128s>(
            count.parse()?,
            out.into(),
            pq_sig_guest::slh::verify_batch_sha2_128s,
        ),
        [scheme, out] if scheme == "quasi-strip-70" => {
            quasi(&STRIPED_70, out.into())
        }
        [scheme, out] if scheme == "quasi-cohort-187" => {
            quasi(&COHORT_187, out.into())
        }
        [scheme, out] if scheme == "quasi-ternary-243" => {
            quasi_ternary(&ternary_mod::TERNARY_243, out.into())
        }
        [scheme, out] if scheme == "quasi-cohorts-374" => quasi_cohorts(&multi::COHORTS_374, out.into()),
        [scheme, out] if scheme == "quasi-cohorts-561" => quasi_cohorts(&multi::COHORTS_561, out.into()),
        [xmss, sphincs, out] => lean_agg(xmss.parse()?, sphincs.parse()?, out.into()),
        _ => Err("usage: pq-sig-inputs (XMSS SPHINCS | slh-dsa-shake-128s COUNT | slh-dsa-sha2-128s COUNT | quasi-strip-70 | quasi-cohort-187 | quasi-ternary-243 | quasi-cohorts-374 | quasi-cohorts-561) OUT_DIR".into()),
    }
}

/// `count` SLH-DSA signers, signer `k` with its own key from seed `k` and its own 32-byte message, each signing
/// deterministically (FIPS 205 pure, empty context). `guest` is the guest's batch verifier.
fn slh_dsa_batch<P: ParameterSet>(
    count: usize,
    out: PathBuf,
    guest: fn(&Input<'_>, &Input<'_>) -> Option<[u8; 32]>,
) -> Result<(), Box<dyn Error>> {
    let signers: Vec<_> = (0..count)
        .into_par_iter()
        .map(|k| {
            let seeds: [u8; 48] = StdRng::seed_from_u64(0x51D5_A000 ^ k as u64).random();
            let n = <P as VerifyingKeyLen>::VkLen::USIZE / 2;
            let key = SigningKey::<P>::slh_keygen_internal(
                &seeds[..n],
                &seeds[16..16 + n],
                &seeds[32..32 + n],
            );
            let mut message = [0x5A; MESSAGE_LEN];
            message[..8].copy_from_slice(&(k as u64).to_le_bytes());
            let signature = key.sign(&message).to_vec();
            (key.verifying_key().to_bytes().to_vec(), message, signature)
        })
        .collect();
    let mut input = (count as u64).to_le_bytes().to_vec();
    for (vk, message, _) in &signers {
        input.extend(vk);
        input.extend(message);
    }
    let expected = keccak256::hash(&input);
    input.resize(input.len().next_multiple_of(8), 0);
    input.extend(END.to_le_bytes());
    let mut advice: Vec<u8> = signers
        .iter()
        .flat_map(|(_, _, signature)| signature.iter().copied())
        .collect();
    advice.resize(advice.len().next_multiple_of(8), 0);
    advice.extend(END.to_le_bytes());
    let verdict = guest(&view(&input), &view(&advice));
    write(&out, &input, &advice, expected, verdict)
}

fn lean_agg(xmss: usize, sphincs: usize, out: PathBuf) -> Result<(), Box<dyn Error>> {
    let mut xmss: Vec<_> = (0..xmss).into_par_iter().map(xmss_signer).collect();
    let mut sphincs: Vec<_> = (0..sphincs).into_par_iter().map(sphincs_signer).collect();
    xmss.sort_by_key(|(pk, message, _)| (*pk, *message));
    sphincs.sort_by_key(|(pk, message, _)| (*pk, *message));
    let claims = AggregateClaims {
        lean_xmss: xmss
            .iter()
            .map(|(pk, message, _)| (*pk, *message))
            .collect(),
        lean_sphincs: sphincs
            .iter()
            .map(|(pk, message, _)| (*pk, *message))
            .collect(),
        da_commitment: None,
    };
    let claims = claims.to_bytes();
    let expected = keccak256::hash(&claims);
    let xmss: Vec<_> = xmss
        .iter()
        .map(|(_, _, signature)| signature.to_bytes())
        .collect();
    let sphincs: Vec<_> = sphincs
        .iter()
        .map(|(_, _, signature)| signature.to_bytes())
        .collect();
    let (input, advice) = aggregate_inputs(
        &claims,
        &xmss.iter().map(|s| &s[..]).collect::<Vec<_>>(),
        &sphincs.iter().map(|s| &s[..]).collect::<Vec<_>>(),
    );
    let verdict = pq_sig_guest::aggregate(&view(&input), &view(&advice));
    write(&out, &input, &advice, expected, verdict)
}

/// One QUASI qAttest for the profile: a deterministic statement, one leanQOTS signer per party (seed
/// `Trunc_20(Keccak-256("QUASI-party" ‖ party))`), and the first `2f + 1` parties as the quorum. The guest's
/// verifier must agree with the host on the digest.
fn quasi(profile: &Profile, out: PathBuf) -> Result<(), Box<dyn Error>> {
    use pq_sig_guest::quasi::qots::Signer;

    let mut statement = vec![0x7A; profile.m()];
    statement[..8].copy_from_slice(&0x51AD_51AD_u64.to_le_bytes());
    let keys: Vec<_> = (0..profile.n)
            .map(|party| {
            let mut message = b"QUASI-party".to_vec();
            message.extend_from_slice(&(party as u64).to_le_bytes());
            let digest = keccak256::hash(&message);
            Signer::new(&digest[..20], profile.d())
        })
        .collect();
    let quorum: Vec<usize> = (0..profile.quorum()).collect();
    let (input, advice) = quasi::attest_inputs(profile, &statement, &keys, &quorum);
    let expected = keccak256::hash(&input[..input.len() - 8]);
    let verdict = pq_sig_guest::quasi::attest(&view(&input), &view(&advice), profile);
    write(&out, &input, &advice, expected, verdict)
}

/// One Construction 3 qAttest for the profile: a deterministic statement, one leanQOTS signer per
/// party (seed `Trunc_20(Keccak-256("QUASI-party" ‖ party))`, `d` chains), and the first `2f + 1`
/// parties as the quorum. The guest's verifier must agree with the host on the digest.
fn quasi_ternary(profile: &Ternary, out: PathBuf) -> Result<(), Box<dyn Error>> {
    use pq_sig_guest::quasi::qots::Signer;

    let mut statement = vec![0x7A; profile.m];
    statement[..8].copy_from_slice(&0x51AD_51AD_u64.to_le_bytes());
    let keys: Vec<_> = (0..profile.n())
        .map(|party| {
            let mut message = b"QUASI-party".to_vec();
            message.extend_from_slice(&(party as u64).to_le_bytes());
            let digest = keccak256::hash(&message);
            Signer::new(&digest[..20], profile.d())
        })
        .collect();
    let quorum: Vec<usize> = (0..profile.quorum()).collect();
    let (input, advice) = ternary_mod::attest_inputs(profile, &statement, &keys, &quorum);
    let expected = keccak256::hash(&input[..input.len() - 8]);
    let verdict = ternary_mod::attest_ternary_243(&view(&input), &view(&advice));
    write(&out, &input, &advice, expected, verdict)
}

/// One multi-cohort qAttest for the profile: a deterministic statement, one leanQOTS signer per
/// party (seed `Trunc_20(Keccak-256("QUASI-party" ‖ party))`, `d = 1`), and the first `2f + 1`
/// parties as the quorum. The guest's verifier must agree with the host on the digest.
fn quasi_cohorts(profile: &Cohorts, out: PathBuf) -> Result<(), Box<dyn Error>> {
    use pq_sig_guest::quasi::qots::Signer;

    let mut statement = vec![0x7A; profile.m];
    statement[..8].copy_from_slice(&0x51AD_51AD_u64.to_le_bytes());
    let keys: Vec<_> = (0..profile.n)
        .map(|party| {
            let mut message = b"QUASI-party".to_vec();
            message.extend_from_slice(&(party as u64).to_le_bytes());
            let digest = keccak256::hash(&message);
            Signer::new(&digest[..20], 1)
        })
        .collect();
    let quorum: Vec<usize> = (0..profile.quorum()).collect();
    let (input, advice) = multi::attest_inputs(profile, &statement, &keys, &quorum);
    let expected = keccak256::hash(&input[..input.len() - 8]);
    let verdict = if profile.n == 374 {
        multi::attest_cohorts_374(&view(&input), &view(&advice))
    } else {
        multi::attest_cohorts_561(&view(&input), &view(&advice))
    };
    write(&out, &input, &advice, expected, verdict)
}

/// `input` as the guest reads it.
fn view(input: &[u8]) -> Input<'static> {
    let words = Vec::leak(padded_words(input));
    Input::new(words, input.len()).expect("padded")
}

fn write(
    out: &Path,
    input: &[u8],
    advice: &[u8],
    expected: [u8; 32],
    verdict: Option<[u8; 32]>,
) -> Result<(), Box<dyn Error>> {
    if verdict != Some(expected) {
        return Err("the guest's verifier disagrees with the claims on the host".into());
    }
    std::fs::create_dir_all(out)?;
    std::fs::write(out.join("input.bin"), input)?;
    std::fs::write(out.join("advice.bin"), advice)?;
    std::fs::write(out.join("expected.bin"), expected)?;
    eprintln!(
        "{} public input bytes, {} advice bytes, digest {}",
        input.len(),
        advice.len(),
        expected
            .iter()
            .map(|b| format!("{b:02x}"))
            .collect::<String>()
    );
    Ok(())
}
