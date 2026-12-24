//! The artifact codec: canonical bytes for finished proofs, and the leak
//! scan every encoding passes.
//!
//! The codec is the only encoding path in the crate — there is no serde
//! dependency at all, so nothing host-side can serialize itself by
//! accident. [`encode_artifact`] writes the artifact canonically —
//! little-endian, length-prefixed, a fixed field order — and scans the
//! bytes for the host material's canary before returning them; an
//! artifact that would carry host-only material never leaves the prover.
//! [`decode_artifact`] parses with bounds checks only: every
//! length-prefixed read must fit in the remaining bytes, and the
//! admission nesting depth is capped, so no input allocates beyond its
//! own size.

use crate::driver::IvcArtifact;
use crate::error::{ProveError, VerifierError};
use crate::host::HostLeakGuard;
use crate::pcd::{
    Admission, ChainMaterial, FoldReceipt, FrontierEntry, SecurityBasis, StepStatement,
    DIGEST_BYTES,
};
use crate::scheduler::Segment;
use crate::witness::WitnessLane;

/// The codec's magic.
pub const ARTIFACT_MAGIC: &[u8; 8] = b"GUANIVC1";
/// The codec's format version.
pub const ARTIFACT_VERSION: u32 = 1;
/// The deepest admission nesting the codec carries — a decode guard
/// against stack blowup, and the encode side's own bound.
pub const MAX_ADMISSION_DEPTH: u32 = 64;

/// Encode an artifact canonically, then scan it for host material.
///
/// # Errors
/// [`ProveError::HostLeak`] when the canary matches inside the bytes;
/// [`ProveError::AdmissionDepth`] when the admission nesting exceeds the
/// codec's bound.
pub fn encode_artifact(
    artifact: &IvcArtifact,
    guard: &HostLeakGuard,
) -> Result<Vec<u8>, ProveError> {
    let mut out = Vec::new();
    out.extend_from_slice(ARTIFACT_MAGIC);
    out.extend_from_slice(&ARTIFACT_VERSION.to_le_bytes());
    encode_bytes(&mut out, &artifact.domain);
    out.push(u8::from(artifact.material.lane == WitnessLane::Streaming));
    match artifact.public_seed {
        Some(seed) => {
            out.push(1);
            out.extend_from_slice(&seed);
        }
        None => out.push(0),
    }
    out.extend_from_slice(&artifact.public_digest);
    out.push(artifact.basis.discriminant());
    encode_material(&mut out, &artifact.material, 0)?;
    guard.scan(&out).map_err(|_| ProveError::HostLeak)?;
    Ok(out)
}

/// Decode an artifact from canonical bytes.
///
/// # Errors
/// [`VerifierError::Codec`] for any malformed input: bad magic or
/// version, truncated fields, unknown discriminants, or a nesting depth
/// past the bound.
pub fn decode_artifact(bytes: &[u8]) -> Result<IvcArtifact, VerifierError> {
    let mut reader = Reader::new(bytes);
    let magic = reader.take(8).ok_or(VerifierError::Codec)?;
    if magic != ARTIFACT_MAGIC.as_slice() {
        return Err(VerifierError::Codec);
    }
    let version = reader.u32().ok_or(VerifierError::Codec)?;
    if version != ARTIFACT_VERSION {
        return Err(VerifierError::Codec);
    }
    let domain = reader.bytes().ok_or(VerifierError::Codec)?.to_vec();
    let lane_flag = reader.u8().ok_or(VerifierError::Codec)?;
    let lane = match lane_flag {
        0 => WitnessLane::Deterministic,
        1 => WitnessLane::Streaming,
        _ => return Err(VerifierError::Codec),
    };
    let seed_flag = reader.u8().ok_or(VerifierError::Codec)?;
    let public_seed = match seed_flag {
        0 => None,
        1 => {
            let raw = reader.take(DIGEST_BYTES).ok_or(VerifierError::Codec)?;
            let mut seed = [0u8; DIGEST_BYTES];
            seed.copy_from_slice(raw);
            Some(seed)
        }
        _ => return Err(VerifierError::Codec),
    };
    let public_digest = reader
        .take(DIGEST_BYTES)
        .ok_or(VerifierError::Codec)?
        .try_into()
        .map_err(|_| VerifierError::Codec)?;
    let basis_flag = reader.u8().ok_or(VerifierError::Codec)?;
    let basis = match basis_flag {
        0 => SecurityBasis::ExactBookkeeping,
        1 => SecurityBasis::FiatShamirRom,
        _ => return Err(VerifierError::Codec),
    };
    let material = decode_material(&mut reader, 0)?;
    // The header's lane and the material's own must agree.
    if material.lane != lane {
        return Err(VerifierError::Codec);
    }
    if !reader.is_empty() {
        return Err(VerifierError::Codec);
    }
    Ok(IvcArtifact {
        domain,
        public_seed,
        material,
        public_digest,
        basis,
    })
}

/// Encode one material, recursively through its admissions.
fn encode_material(out: &mut Vec<u8>, material: &ChainMaterial, depth: u32) -> Result<(), ProveError> {
    if depth > MAX_ADMISSION_DEPTH {
        return Err(ProveError::AdmissionDepth);
    }
    out.push(u8::from(material.lane == WitnessLane::Streaming));
    out.extend_from_slice(&material.origin.to_le_bytes());
    out.extend_from_slice(
        &u64::try_from(material.leaves.len())
            .unwrap_or(u64::MAX)
            .to_le_bytes(),
    );
    for leaf in &material.leaves {
        out.extend_from_slice(&leaf.step.to_le_bytes());
        out.extend_from_slice(&leaf.io_digest);
    }
    out.extend_from_slice(
        &u64::try_from(material.receipts.len())
            .unwrap_or(u64::MAX)
            .to_le_bytes(),
    );
    for receipt in &material.receipts {
        encode_receipt(out, receipt);
    }
    out.extend_from_slice(
        &u64::try_from(material.admissions.len())
            .unwrap_or(u64::MAX)
            .to_le_bytes(),
    );
    for admission in &material.admissions {
        out.extend_from_slice(&admission.preceding_leaves.to_le_bytes());
        encode_material(out, &admission.material, depth + 1)?;
    }
    out.extend_from_slice(
        &u64::try_from(material.frontier.len())
            .unwrap_or(u64::MAX)
            .to_le_bytes(),
    );
    for entry in &material.frontier {
        out.extend_from_slice(&entry.segment.start.to_le_bytes());
        out.extend_from_slice(&entry.segment.end.to_le_bytes());
        out.extend_from_slice(&entry.segment.height.to_le_bytes());
        out.extend_from_slice(&entry.claim);
    }
    Ok(())
}

/// Encode one receipt.
fn encode_receipt(out: &mut Vec<u8>, receipt: &FoldReceipt) {
    out.extend_from_slice(&receipt.height.to_le_bytes());
    out.extend_from_slice(&receipt.left_start.to_le_bytes());
    out.extend_from_slice(&receipt.left_end.to_le_bytes());
    out.extend_from_slice(&receipt.left_claim);
    out.extend_from_slice(&receipt.right_start.to_le_bytes());
    out.extend_from_slice(&receipt.right_end.to_le_bytes());
    out.extend_from_slice(&receipt.right_claim);
    out.extend_from_slice(&receipt.challenge);
    out.extend_from_slice(&receipt.parent_claim);
    out.push(receipt.basis.discriminant());
}

/// Decode one material, recursively, depth-capped.
fn decode_material(reader: &mut Reader<'_>, depth: u32) -> Result<ChainMaterial, VerifierError> {
    if depth > MAX_ADMISSION_DEPTH {
        return Err(VerifierError::Codec);
    }
    let lane_flag = reader.u8().ok_or(VerifierError::Codec)?;
    let lane = match lane_flag {
        0 => WitnessLane::Deterministic,
        1 => WitnessLane::Streaming,
        _ => return Err(VerifierError::Codec),
    };
    let origin = reader.u64().ok_or(VerifierError::Codec)?;
    let mut leaves = Vec::new();
    let leaf_count = reader.u64().ok_or(VerifierError::Codec)?;
    for _ in 0..leaf_count {
        let step = reader.u64().ok_or(VerifierError::Codec)?;
        let io_raw = reader.take(DIGEST_BYTES).ok_or(VerifierError::Codec)?;
        let io_digest: [u8; DIGEST_BYTES] =
            io_raw.try_into().map_err(|_| VerifierError::Codec)?;
        leaves.push(StepStatement { step, io_digest });
    }
    let mut receipts = Vec::new();
    let receipt_count = reader.u64().ok_or(VerifierError::Codec)?;
    for _ in 0..receipt_count {
        let height = reader.u32().ok_or(VerifierError::Codec)?;
        let left_start = reader.u64().ok_or(VerifierError::Codec)?;
        let left_end = reader.u64().ok_or(VerifierError::Codec)?;
        let left_claim = reader.digest().ok_or(VerifierError::Codec)?;
        let right_start = reader.u64().ok_or(VerifierError::Codec)?;
        let right_end = reader.u64().ok_or(VerifierError::Codec)?;
        let right_claim = reader.digest().ok_or(VerifierError::Codec)?;
        let challenge = reader.digest().ok_or(VerifierError::Codec)?;
        let parent_claim = reader.digest().ok_or(VerifierError::Codec)?;
        let basis_flag = reader.u8().ok_or(VerifierError::Codec)?;
        let basis = match basis_flag {
            0 => SecurityBasis::ExactBookkeeping,
            1 => SecurityBasis::FiatShamirRom,
            _ => return Err(VerifierError::Codec),
        };
        receipts.push(FoldReceipt {
            height,
            left_start,
            left_end,
            left_claim,
            right_start,
            right_end,
            right_claim,
            challenge,
            parent_claim,
            basis,
        });
    }
    let mut admissions = Vec::new();
    let admission_count = reader.u64().ok_or(VerifierError::Codec)?;
    for _ in 0..admission_count {
        let preceding_leaves = reader.u64().ok_or(VerifierError::Codec)?;
        let material = decode_material(reader, depth + 1)?;
        admissions.push(Admission {
            preceding_leaves,
            material: Box::new(material),
        });
    }
    let mut frontier = Vec::new();
    let frontier_count = reader.u64().ok_or(VerifierError::Codec)?;
    for _ in 0..frontier_count {
        let start = reader.u64().ok_or(VerifierError::Codec)?;
        let end = reader.u64().ok_or(VerifierError::Codec)?;
        let height = reader.u32().ok_or(VerifierError::Codec)?;
        let claim = reader.digest().ok_or(VerifierError::Codec)?;
        frontier.push(FrontierEntry {
            segment: Segment { start, end, height },
            claim,
        });
    }
    Ok(ChainMaterial {
        lane,
        origin,
        leaves,
        receipts,
        admissions,
        frontier,
    })
}

/// Encode a length-prefixed byte string.
fn encode_bytes(out: &mut Vec<u8>, bytes: &[u8]) {
    out.extend_from_slice(
        &u64::try_from(bytes.len())
            .unwrap_or(u64::MAX)
            .to_le_bytes(),
    );
    out.extend_from_slice(bytes);
}

/// A bounds-checked reader over the encoded bytes.
struct Reader<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> Reader<'a> {
    fn new(bytes: &'a [u8]) -> Self {
        Self { bytes, pos: 0 }
    }

    fn take(&mut self, len: usize) -> Option<&'a [u8]> {
        let end = self.pos.checked_add(len)?;
        let slice = self.bytes.get(self.pos..end)?;
        self.pos = end;
        Some(slice)
    }

    fn bytes(&mut self) -> Option<&'a [u8]> {
        let len = self.u64()? as usize;
        self.take(len)
    }

    fn u8(&mut self) -> Option<u8> {
        self.take(1).and_then(|raw| raw.first().copied())
    }

    fn u32(&mut self) -> Option<u32> {
        self.take(4).map(|raw| {
            let mut buffer = [0u8; 4];
            buffer.copy_from_slice(raw);
            u32::from_le_bytes(buffer)
        })
    }

    fn u64(&mut self) -> Option<u64> {
        self.take(8).map(|raw| {
            let mut buffer = [0u8; 8];
            buffer.copy_from_slice(raw);
            u64::from_le_bytes(buffer)
        })
    }

    fn digest(&mut self) -> Option<[u8; DIGEST_BYTES]> {
        self.take(DIGEST_BYTES)
            .and_then(|raw| raw.try_into().ok())
    }

    fn is_empty(&self) -> bool {
        self.pos >= self.bytes.len()
    }
}

#[cfg(test)]
mod tests {
    #![expect(
        clippy::unwrap_used,
        reason = "a test fails by panicking"
    )]

    use super::{decode_artifact, encode_artifact};
    use crate::host::{canary_from_seed, HostLeakGuard};
    use crate::witness::SeededDigestSource;

    #[test]
    fn an_artifact_round_trips_through_the_codec() {
        let source = SeededDigestSource::new([11u8; 32]);
        let mut chain = crate::driver::DeterministicIvc::new(
            b"codec-domain",
            source.seed(),
            canary_from_seed(9),
        );
        for _ in 0..13 {
            let _ = chain.push(&source).unwrap();
        }
        let artifact = chain.finish_rooted().unwrap();
        let guard = HostLeakGuard::new(canary_from_seed(9));
        let bytes = encode_artifact(&artifact, &guard).unwrap();
        let decoded = decode_artifact(&bytes).unwrap();
        assert_eq!(decoded, artifact);
    }

    #[test]
    fn garbage_is_rejected_not_panicked() {
        let bad = decode_artifact(&[0u8; 64]);
        assert!(bad.is_err());
        let truncated = decode_artifact(b"GUANIVC1");
        assert!(truncated.is_err());
    }
}
