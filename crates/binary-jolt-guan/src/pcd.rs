//! The proof-carrying-data composition of the Guan IVC compiler.
//!
//! The chain's every increment is one [`StepStatement`]; the scheduler's
//! every fold turns two adjacent frontier entries into one parent, and
//! the fold algebra pins the parent's claim to its children:
//!
//! - the leaf claim of a statement — a pure function of the lane, the
//!   step and the io digest,
//! - the fold challenge — a pure function of the two children's
//!   segments, heights and claims, and
//! - the parent claim — a pure function of the two child claims and the
//!   challenge, all Blake3 cascades.
//!
//! Each fold emits a [`FoldReceipt`] pinning every input and output of
//! the fold — the challenge's derivation included — so a receipt, and
//! the whole tree of them, verifies standalone: that is the PCD
//! property. A [`ChainMaterial`] — one frontier entry's leaves,
//! receipts and admissions — crosses a trust boundary as a
//! [`PcdMessage`], verifies on its own, and continues inside another
//! chain (see [`crate::driver`]'s adoption).
//!
//! The challenges are localized on purpose: a fold's challenge does not
//! depend on the chain's history, only on the fold's own inputs, which is
//! what lets any subtree be verified without the origin chain. The
//! sequential side — the chain's public digest binding the whole log in
//! order — is the [`crate::transcript`] cascade driven through the same
//! walk by [`crate::driver`]'s verify.
//!
//! # Security
//!
//! The fold algebra is a Blake3 hash cascade: receipts bind their inputs
//! collision-resistently in the random-oracle model; no QROM analysis is
//! claimed. The reference leaf attestation binds the statement's fields —
//! it does not prove the io relation: on the deterministic lane the
//! verifier recomputes the statements from the source, and on the
//! streaming lane the io relation's soundness is the caller's per-step
//! proof. Every artifact and receipt carries its
//! [`SecurityBasis`] annotation.

use crate::error::VerifierError;
use crate::scheduler::{IntervalScheduler, MergeEvent, MergePolicy, Segment};
use crate::transcript::Transcript;
use crate::witness::{StepSource, WitnessLane};

/// The digest width throughout the composition.
pub const DIGEST_BYTES: usize = 32;

/// The security-basis annotation of a proof artifact — the guardrail that
/// no artifact's assumption stays implicit.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SecurityBasis {
    /// Exact bookkeeping: identities tested as laws, no assumption.
    ExactBookkeeping,
    /// Fiat–Shamir over Blake3 in the random-oracle model.
    FiatShamirRom,
}

impl SecurityBasis {
    /// The basis's label.
    #[must_use]
    pub fn label(self) -> &'static str {
        match self {
            Self::ExactBookkeeping => "exact-bookkeeping",
            Self::FiatShamirRom => "fiat-shamir-rom",
        }
    }

    /// The codec's discriminant.
    #[must_use]
    pub fn discriminant(self) -> u8 {
        match self {
            Self::ExactBookkeeping => 0,
            Self::FiatShamirRom => 1,
        }
    }
}

/// One increment's public statement: its step index and io digest.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct StepStatement {
    /// The step the statement belongs to.
    pub step: u64,
    /// The statement's io digest.
    pub io_digest: [u8; DIGEST_BYTES],
}

/// The fold algebra's leaf claim: `H("guan-leaf", lane, step, io)`.
#[must_use]
pub fn leaf_claim(lane: WitnessLane, statement: &StepStatement) -> [u8; DIGEST_BYTES] {
    let mut hasher = blake3::Hasher::new();
    let _ = hasher
        .update(b"guan-leaf-v1")
        .update(&[lane.discriminant() as u8])
        .update(&statement.step.to_le_bytes())
        .update(&statement.io_digest);
    let digest = hasher.finalize();
    let mut claim = [0u8; DIGEST_BYTES];
    claim.copy_from_slice(digest.as_bytes());
    claim
}

/// The fold algebra's challenge: a pure function of the two children's
/// segments and claims.
#[must_use]
pub fn fold_challenge(
    left: &Segment,
    left_claim: &[u8; DIGEST_BYTES],
    right: &Segment,
    right_claim: &[u8; DIGEST_BYTES],
) -> [u8; DIGEST_BYTES] {
    let mut hasher = blake3::Hasher::new();
    let _ = hasher
        .update(b"guan-fold-challenge-v1")
        .update(&left.height.to_le_bytes())
        .update(&left.start.to_le_bytes())
        .update(&left.end.to_le_bytes())
        .update(left_claim)
        .update(&right.height.to_le_bytes())
        .update(&right.start.to_le_bytes())
        .update(&right.end.to_le_bytes())
        .update(right_claim);
    let digest = hasher.finalize();
    let mut challenge = [0u8; DIGEST_BYTES];
    challenge.copy_from_slice(digest.as_bytes());
    challenge
}

/// The fold algebra's parent claim: `H("guan-fold", left, right,
/// challenge)`.
#[must_use]
pub fn fold_claim(
    left_claim: &[u8; DIGEST_BYTES],
    right_claim: &[u8; DIGEST_BYTES],
    challenge: &[u8; DIGEST_BYTES],
) -> [u8; DIGEST_BYTES] {
    let mut hasher = blake3::Hasher::new();
    let _ = hasher
        .update(b"guan-fold-claim-v1")
        .update(left_claim)
        .update(right_claim)
        .update(challenge);
    let digest = hasher.finalize();
    let mut claim = [0u8; DIGEST_BYTES];
    claim.copy_from_slice(digest.as_bytes());
    claim
}

/// One fold's receipt: every input and output of the fold, pinned.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct FoldReceipt {
    /// The parent's height.
    pub height: u32,
    /// The left child's first step.
    pub left_start: u64,
    /// The left child's end.
    pub left_end: u64,
    /// The left child's claim.
    pub left_claim: [u8; DIGEST_BYTES],
    /// The right child's first step.
    pub right_start: u64,
    /// The right child's end.
    pub right_end: u64,
    /// The right child's claim.
    pub right_claim: [u8; DIGEST_BYTES],
    /// The fold's challenge.
    pub challenge: [u8; DIGEST_BYTES],
    /// The parent's claim.
    pub parent_claim: [u8; DIGEST_BYTES],
    /// The receipt's security-basis annotation.
    pub basis: SecurityBasis,
}

impl FoldReceipt {
    /// The receipt's parent segment.
    #[must_use]
    pub fn parent_segment(&self) -> Segment {
        Segment {
            start: self.left_start,
            end: self.right_end,
            height: self.height,
        }
    }
}

/// One frontier entry: the open segment and its accumulated claim.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct FrontierEntry {
    /// The entry's segment.
    pub segment: Segment,
    /// The entry's claim.
    pub claim: [u8; DIGEST_BYTES],
}

/// One adoption: a [`ChainMaterial`] that continues the chain, taken at
/// the own-leaf count it arrived.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Admission {
    /// The chain's own-leaf count when the adoption arrived — the walk's
    /// marker for when the admission's material enters the replay.
    pub preceding_leaves: u64,
    /// The adopted material.
    pub material: Box<ChainMaterial>,
}

/// A chain's material: the leaves pushed, the folds emitted, the
/// admissions taken, the merge policy the chain ran, and the frontier
/// standing — everything a verifier needs to replay the chain's
/// composition, standalone.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ChainMaterial {
    /// The lane the chain ran.
    pub lane: WitnessLane,
    /// The merge policy the chain ran — the scheduler's replay form.
    pub policy: MergePolicy,
    /// The chain's first step.
    pub origin: u64,
    /// The chain's own leaves, in push order.
    pub leaves: Vec<StepStatement>,
    /// The chain's own folds, in emission order.
    pub receipts: Vec<FoldReceipt>,
    /// The chain's admissions, in arrival order.
    pub admissions: Vec<Admission>,
    /// The frontier standing, bottom (largest) first.
    pub frontier: Vec<FrontierEntry>,
}

impl ChainMaterial {
    /// The step the material's frontier ends at.
    #[must_use]
    pub fn covered_end(&self) -> u64 {
        match self.frontier.last() {
            Some(entry) => entry.segment.end,
            None => self.origin,
        }
    }

    /// The material's admission nesting depth: one for a flat material,
    /// one above its deepest admission otherwise. The codec carries at
    /// most [`crate::codec::MAX_ADMISSION_DEPTH`] levels, so a relay
    /// rolls its chains over before the depth reaches the bound.
    #[must_use]
    pub fn admission_depth(&self) -> u32 {
        self.admissions
            .iter()
            .map(|admission| admission.material.admission_depth())
            .max()
            .map_or(1, |deepest| deepest + 1)
    }
}

/// A [`ChainMaterial`] of exactly one completed segment — the
/// proof-carrying data unit that crosses trust boundaries: the segment's
/// claim is the data, the leaves, receipts and admissions inside are the
/// proof that carries it.
pub type PcdMessage = ChainMaterial;

/// Absorb one receipt into the sequential transcript, canonically.
pub fn absorb_receipt(transcript: &mut Transcript, receipt: &FoldReceipt) {
    transcript.absorb_u64(b"receipt-height", u64::from(receipt.height));
    transcript.absorb_u64(b"receipt-left-start", receipt.left_start);
    transcript.absorb_u64(b"receipt-left-end", receipt.left_end);
    transcript.absorb_digest(b"receipt-left-claim", &receipt.left_claim);
    transcript.absorb_u64(b"receipt-right-start", receipt.right_start);
    transcript.absorb_u64(b"receipt-right-end", receipt.right_end);
    transcript.absorb_digest(b"receipt-right-claim", &receipt.right_claim);
    transcript.absorb_digest(b"receipt-challenge", &receipt.challenge);
    transcript.absorb_digest(b"receipt-parent-claim", &receipt.parent_claim);
}

/// Absorb the frontier into the sequential transcript, canonically,
/// bottom-first.
pub fn absorb_frontier(transcript: &mut Transcript, frontier: &[FrontierEntry]) {
    for entry in frontier {
        transcript.absorb_u64(b"frontier-start", entry.segment.start);
        transcript.absorb_u64(b"frontier-end", entry.segment.end);
        transcript.absorb_u64(b"frontier-height", u64::from(entry.segment.height));
        transcript.absorb_digest(b"frontier-claim", &entry.claim);
    }
}

/// Verify one message standalone — the PCD unit crossing a boundary —
/// and return its segment's claim.
///
/// The deterministic lane recomputes the statements from `source` when it
/// is given; the streaming lane takes the statements as the input's own
/// claims.
///
/// # Errors
/// Any [`VerifierError`] the walk finds: a bad receipt, a leaf that does
/// not continue the interval, a source disagreement, a shape mismatch.
pub fn verify_message(
    message: &PcdMessage,
    source: Option<&dyn StepSource>,
) -> Result<[u8; DIGEST_BYTES], VerifierError> {
    if message.frontier.len() != 1 {
        return Err(VerifierError::Shape);
    }
    let frontier = walk_material(message, source, None)?;
    match frontier.first() {
        Some(entry) => Ok(entry.claim),
        None => Err(VerifierError::Shape),
    }
}

/// The walk: replay one material's composition — every leaf push, every
/// fold, every admission — verifying each receipt's pins against the
/// frontier the replay builds, recomputing statements from `source` when
/// it is given, and absorbing into `transcript` when it is given. The
/// returned frontier is the replay's; the caller checks it against the
/// material's.
///
/// # Errors
/// Any [`VerifierError`] the replay finds.
pub fn walk_material(
    material: &ChainMaterial,
    source: Option<&dyn StepSource>,
    mut transcript: Option<&mut Transcript>,
) -> Result<Vec<FrontierEntry>, VerifierError> {
    let mut scheduler = IntervalScheduler::resume_with_policy(material.origin, material.policy);
    let mut frontier: Vec<FrontierEntry> = Vec::new();
    let mut leaf_index: usize = 0;
    let mut receipt_index: usize = 0;
    let mut admission_index: usize = 0;
    let mut own_leaves: u64 = 0;
    let end = material.covered_end();

    while scheduler.covered() < end {
        let admission_due = material
            .admissions
            .get(admission_index)
            .is_some_and(|admission| admission.preceding_leaves == own_leaves);
        if admission_due {
            let admission = &material.admissions[admission_index];
            let adopted = &admission.material;
            if adopted.lane != material.lane {
                return Err(VerifierError::LaneMismatch);
            }
            let adopted_frontier = walk_material(adopted, source, None)?;
            let entry = match adopted_frontier.first() {
                Some(entry) => entry.clone(),
                None => return Err(VerifierError::Shape),
            };
            if adopted.frontier.len() != 1 {
                return Err(VerifierError::Shape);
            }
            if let Some(t) = transcript.as_deref_mut() {
                t.absorb_u64(b"admission-start", entry.segment.start);
                t.absorb_u64(b"admission-end", entry.segment.end);
                t.absorb_u64(b"admission-height", u64::from(entry.segment.height));
                t.absorb_digest(b"admission-claim", &entry.claim);
            }
            let events = scheduler
                .push_open(entry.segment)
                .map_err(|_| VerifierError::Shape)?;
            // The adopted entry joins the walk's frontier in lockstep
            // with the scheduler's stack, exactly as the driver's adopt
            // pushed it.
            frontier.push(entry);
            apply_events(
                &events,
                &mut frontier,
                material,
                &mut receipt_index,
                &mut transcript,
            )?;
            admission_index += 1;
        } else {
            let leaf = match material.leaves.get(leaf_index) {
                Some(leaf) => *leaf,
                None => return Err(VerifierError::Shape),
            };
            if leaf.step != scheduler.covered() {
                return Err(VerifierError::StepOrder);
            }
            if let Some(given) = source {
                let recomputed = given.statement_at(leaf.step);
                if recomputed.io_digest != leaf.io_digest || recomputed.step != leaf.step {
                    return Err(VerifierError::LeafMismatch);
                }
            }
            let claim = leaf_claim(material.lane, &leaf);
            if let Some(t) = transcript.as_deref_mut() {
                t.absorb_u64(b"leaf-step", leaf.step);
                t.absorb_digest(b"leaf-io", &leaf.io_digest);
                t.absorb_digest(b"leaf-claim", &claim);
            }
            frontier.push(FrontierEntry {
                segment: Segment {
                    start: leaf.step,
                    end: leaf.step + 1,
                    height: 0,
                },
                claim,
            });
            let events = scheduler.push_leaf();
            apply_events(
                &events,
                &mut frontier,
                material,
                &mut receipt_index,
                &mut transcript,
            )?;
            leaf_index += 1;
            own_leaves += 1;
        }
    }

    if leaf_index != material.leaves.len() || admission_index != material.admissions.len() {
        return Err(VerifierError::Shape);
    }

    if !frontiers_match_segments(&frontier, &material.frontier) {
        // The one divergence the walk permits: the chain finished with a
        // root's flush, whose skewed folds the replay closes now.
        if material.frontier.len() == 1 {
            let events = scheduler.flush_to_root();
            apply_events(
                &events,
                &mut frontier,
                material,
                &mut receipt_index,
                &mut transcript,
            )?;
        }
    }
    // Only now are the receipts fully consumed: the flush's own come
    // last in the stream.
    if receipt_index != material.receipts.len() {
        return Err(VerifierError::ReceiptCount);
    }
    if frontier != material.frontier {
        return Err(VerifierError::FrontierMismatch);
    }
    Ok(frontier)
}

/// Replay one batch of scheduler events against the walk's frontier,
/// consuming and verifying the receipts the events emitted.
fn apply_events(
    events: &[MergeEvent],
    frontier: &mut Vec<FrontierEntry>,
    material: &ChainMaterial,
    receipt_index: &mut usize,
    transcript: &mut Option<&mut Transcript>,
) -> Result<(), VerifierError> {
    for event in events {
        if frontier.len() < 2 {
            return Err(VerifierError::Shape);
        }
        let right = frontier.pop();
        let left = frontier.pop();
        let (left, right) = match (left, right) {
            (Some(left), Some(right)) => (left, right),
            _ => return Err(VerifierError::Shape),
        };
        if left.segment != event.left || right.segment != event.right {
            return Err(VerifierError::ReceiptMismatch);
        }
        let receipt = match material.receipts.get(*receipt_index) {
            Some(receipt) => receipt,
            None => return Err(VerifierError::ReceiptCount),
        };
        *receipt_index += 1;
        if receipt.basis != SecurityBasis::FiatShamirRom {
            return Err(VerifierError::BasisMismatch);
        }
        if receipt.height != event.parent.height
            || receipt.left_start != left.segment.start
            || receipt.left_end != left.segment.end
            || receipt.left_claim != left.claim
            || receipt.right_start != right.segment.start
            || receipt.right_end != right.segment.end
            || receipt.right_claim != right.claim
        {
            return Err(VerifierError::ReceiptMismatch);
        }
        let challenge = fold_challenge(&event.left, &left.claim, &event.right, &right.claim);
        if receipt.challenge != challenge {
            return Err(VerifierError::ReceiptChallenge);
        }
        let parent_claim = fold_claim(&left.claim, &right.claim, &challenge);
        if receipt.parent_claim != parent_claim {
            return Err(VerifierError::ReceiptParent);
        }
        if let Some(t) = transcript.as_deref_mut() {
            absorb_receipt(t, receipt);
        }
        frontier.push(FrontierEntry {
            segment: event.parent,
            claim: receipt.parent_claim,
        });
    }
    Ok(())
}

/// Whether the replayed frontier's segments equal the material's, in
/// order.
fn frontiers_match_segments(replayed: &[FrontierEntry], material: &[FrontierEntry]) -> bool {
    replayed.len() == material.len()
        && replayed
            .iter()
            .zip(material.iter())
            .all(|(one, other)| one.segment == other.segment)
}

#[cfg(test)]
mod tests {
    #![expect(clippy::unwrap_used, reason = "a test fails by panicking")]

    use super::{leaf_claim, verify_message, walk_material, ChainMaterial, FrontierEntry};
    use crate::witness::{SeededDigestSource, StepSource, WitnessLane};

    /// One material of a pure push chain, for the standalone laws.
    fn pure_chain(steps: u64, seed: [u8; 32]) -> ChainMaterial {
        let source = SeededDigestSource::new(seed);
        let mut frontier: Vec<FrontierEntry> = Vec::new();
        let mut receipts = Vec::new();
        let mut scheduler = crate::scheduler::IntervalScheduler::new();
        for step in 0..steps {
            let statement = source.statement_at(step);
            let claim = leaf_claim(WitnessLane::Deterministic, &statement);
            frontier.push(FrontierEntry {
                segment: crate::scheduler::Segment {
                    start: step,
                    end: step + 1,
                    height: 0,
                },
                claim,
            });
            for event in scheduler.push_leaf() {
                let right = frontier.pop().unwrap();
                let left = frontier.pop().unwrap();
                let challenge =
                    super::fold_challenge(&event.left, &left.claim, &event.right, &right.claim);
                let parent_claim = super::fold_claim(&left.claim, &right.claim, &challenge);
                receipts.push(super::FoldReceipt {
                    height: event.parent.height,
                    left_start: event.left.start,
                    left_end: event.left.end,
                    left_claim: left.claim,
                    right_start: event.right.start,
                    right_end: event.right.end,
                    right_claim: right.claim,
                    challenge,
                    parent_claim,
                    basis: super::SecurityBasis::FiatShamirRom,
                });
                frontier.push(FrontierEntry {
                    segment: event.parent,
                    claim: parent_claim,
                });
            }
        }
        ChainMaterial {
            lane: WitnessLane::Deterministic,
            policy: crate::scheduler::MergePolicy::Eager,
            origin: 0,
            leaves: (0..steps).map(|step| source.statement_at(step)).collect(),
            receipts,
            admissions: Vec::new(),
            frontier,
        }
    }

    #[test]
    fn a_pure_chain_walks_and_verifies() {
        let material = pure_chain(10, [3u8; 32]);
        let source = SeededDigestSource::new([3u8; 32]);
        let frontier = walk_material(&material, Some(&source), None).map_err(|e| e.to_string());
        assert!(frontier.is_ok());
        let frontier = frontier.unwrap();
        assert_eq!(frontier, material.frontier);
        // Standalone verification of the first frontier entry's material —
        // ten pushes leave [0, 8) and [8, 10) open; the first entry's
        // eight leaves ride seven receipts.
        let message = ChainMaterial {
            lane: material.lane,
            policy: material.policy,
            origin: 0,
            leaves: material.leaves[..8].to_vec(),
            receipts: material.receipts[..7].to_vec(),
            admissions: Vec::new(),
            frontier: vec![material.frontier[0].clone()],
        };
        let claim = verify_message(&message, Some(&source));
        assert!(claim.is_ok());
        assert_eq!(claim.unwrap(), material.frontier[0].claim);
    }

    #[test]
    fn a_tampered_leaf_is_caught_by_the_recompute() {
        let material = pure_chain(8, [5u8; 32]);
        let source = SeededDigestSource::new([5u8; 32]);
        let mut tampered = material.clone();
        tampered.leaves[3].io_digest[0] ^= 0x80;
        let walked = walk_material(&tampered, Some(&source), None);
        assert_eq!(
            walked.err(),
            Some(crate::error::VerifierError::LeafMismatch)
        );
    }

    #[test]
    fn a_tampered_receipt_is_rejected() {
        let material = pure_chain(8, [5u8; 32]);
        let mut tampered = material.clone();
        tampered.receipts[0].parent_claim[0] ^= 1;
        let walked = walk_material(&tampered, None, None);
        assert_eq!(
            walked.err(),
            Some(crate::error::VerifierError::ReceiptParent)
        );
        let mut other = material.clone();
        other.receipts[0].basis = super::SecurityBasis::ExactBookkeeping;
        let basis_walk = walk_material(&other, None, None);
        assert_eq!(
            basis_walk.err(),
            Some(crate::error::VerifierError::BasisMismatch)
        );
    }

    #[test]
    fn a_truncated_receipt_log_is_rejected() {
        let material = pure_chain(8, [5u8; 32]);
        let mut short = material.clone();
        short.receipts.truncate(2);
        let walked = walk_material(&short, None, None);
        assert_eq!(
            walked.err(),
            Some(crate::error::VerifierError::ReceiptCount)
        );
    }
}

/// The fold digest chain: the Blake3 root over the receipts' canonical
/// fields in fold order — the digest that lets an artifact carry the
/// chain's frontier instead of its whole linear receipt log.
///
/// Every receipt pins its folds' claims collision-resistently; the chain
/// root pins the whole fold log the same way, so a verifier that holds
/// the root (32 bytes) and the frontier's receipts (the `⌊log₂ n⌋ + 1`
/// standing segments) can check any claimed receipt against the root
/// without the artifact ever carrying all `n − 1` of them — the
/// logarithmic artifact the linear `IvcArtifact` format still carries
/// today, the format change the codec's versioning carries next.
///
/// The chain hashes the domain label, the receipt count, then every
/// receipt's fields in order: the parent height, both children's
/// step ranges and claims, the fold challenge, the parent claim, and
/// the security basis's label.
#[must_use]
pub fn fold_digest_chain(receipts: &[FoldReceipt]) -> [u8; DIGEST_BYTES] {
    let mut hasher = blake3::Hasher::new();
    hasher.update(b"binary-jolt-guan/fold-chain/v1");
    hasher.update(&(receipts.len() as u64).to_le_bytes());
    for receipt in receipts {
        hasher.update(&receipt.height.to_le_bytes());
        hasher.update(&receipt.left_start.to_le_bytes());
        hasher.update(&receipt.left_end.to_le_bytes());
        hasher.update(&receipt.left_claim);
        hasher.update(&receipt.right_start.to_le_bytes());
        hasher.update(&receipt.right_end.to_le_bytes());
        hasher.update(&receipt.right_claim);
        hasher.update(&receipt.challenge);
        hasher.update(&receipt.parent_claim);
        hasher.update(receipt.basis.label().as_bytes());
    }
    let mut out = [0_u8; DIGEST_BYTES];
    out.copy_from_slice(hasher.finalize().as_bytes());
    out
}

#[cfg(test)]
mod fold_digest_tests {
    #![expect(clippy::unwrap_used, reason = "a test fails by panicking")]

    use super::{fold_digest_chain, FoldReceipt, SecurityBasis};

    fn receipt(index: u64) -> FoldReceipt {
        FoldReceipt {
            height: 1 + u32::try_from(index % 7).unwrap(),
            left_start: index * 10,
            left_end: index * 10 + 8,
            left_claim: [index as u8; 32],
            right_start: index * 10 + 8,
            right_end: index * 10 + 16,
            right_claim: [(index + 1) as u8; 32],
            challenge: [(index + 2) as u8; 32],
            parent_claim: [(index + 3) as u8; 32],
            basis: SecurityBasis::FiatShamirRom,
        }
    }

    #[test]
    fn the_chain_is_deterministic() {
        let receipts: Vec<_> = (0..8).map(receipt).collect();
        assert_eq!(
            fold_digest_chain(&receipts),
            fold_digest_chain(&receipts)
        );
    }

    #[test]
    fn the_chain_binds_the_order_and_every_field() {
        let receipts: Vec<_> = (0..8).map(receipt).collect();
        let root = fold_digest_chain(&receipts);

        // Swapping two receipts changes the chain.
        let mut swapped = receipts.clone();
        swapped.swap(0, 7);
        assert_ne!(root, fold_digest_chain(&swapped));

        // Flipping one claim byte changes the chain.
        let mut tampered = receipts;
        tampered[3].parent_claim[0] ^= 1;
        assert_ne!(root, fold_digest_chain(&tampered));

        // A different basis label changes the chain.
        let mut other: Vec<_> = (0..8).map(receipt).collect();
        other[5].basis = SecurityBasis::ExactBookkeeping;
        assert_ne!(root, fold_digest_chain(&other));
    }

    #[test]
    fn the_empty_chain_and_single_receipts_differ() {
        let one: Vec<_> = (0..1).map(receipt).collect();
        let two: Vec<_> = (0..2).map(receipt).collect();
        let empty_root = fold_digest_chain(&[]);
        assert_ne!(empty_root, fold_digest_chain(&one));
        assert_ne!(fold_digest_chain(&one), fold_digest_chain(&two));
    }
}
