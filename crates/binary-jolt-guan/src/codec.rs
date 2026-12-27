//! The artifact codec: canonical bytes for finished proofs, the size
//! counter over the same path, and the leak scan every encoding passes.
//!
//! The codec is the only encoding path in the crate — there is no serde
//! dependency at all, so nothing host-side can serialize itself by
//! accident. [`encode_artifact`] writes the artifact canonically —
//! little-endian, length-prefixed, a fixed field order, the chain's
//! merge policy pinned per material — and scans the bytes for the host
//! material's canary before returning them; an artifact that would
//! carry host-only material never leaves the prover.
//! [`artifact_encoded_size`] runs the same encoding path over a size
//! counter instead of a byte vector, so a proof's size is known at
//! widths the bytes themselves would not fit in memory.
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
use crate::scheduler::{MergePolicy, Segment};
use crate::witness::WitnessLane;

/// The codec's magic.
pub const ARTIFACT_MAGIC: &[u8; 8] = b"GUANIVC1";
/// The codec's format version: two since the material pins the merge
/// policy.
pub const ARTIFACT_VERSION: u32 = 2;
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
    write_artifact(&mut out, artifact)?;
    guard.scan(&out).map_err(|_| ProveError::HostLeak)?;
    Ok(out)
}

/// The artifact's canonical encoded size — the same path
/// [`encode_artifact`] walks, over a counter instead of the bytes.
///
/// # Errors
/// [`ProveError::AdmissionDepth`] when the admission nesting exceeds the
/// codec's bound.
pub fn artifact_encoded_size(artifact: &IvcArtifact) -> Result<u64, ProveError> {
    let mut counter = Counter { bytes: 0 };
    write_artifact(&mut counter, artifact)?;
    Ok(counter.bytes)
}

/// Write the whole artifact to a sink: the header, then the material.
fn write_artifact(sink: &mut dyn Sink, artifact: &IvcArtifact) -> Result<(), ProveError> {
    sink.write(ARTIFACT_MAGIC);
    sink.write(&ARTIFACT_VERSION.to_le_bytes());
    sink.write(
        &u64::try_from(artifact.domain.len())
            .unwrap_or(u64::MAX)
            .to_le_bytes(),
    );
    sink.write(&artifact.domain);
    sink.write(&[u8::from(artifact.material.lane == WitnessLane::Streaming)]);
    match artifact.public_seed {
        Some(seed) => {
            sink.write(&[1]);
            sink.write(&seed);
        }
        None => sink.write(&[0]),
    }
    sink.write(&artifact.public_digest);
    sink.write(&[artifact.basis.discriminant()]);
    write_material(sink, &artifact.material, 0)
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

/// Write one material, recursively through its admissions.
fn write_material(
    sink: &mut dyn Sink,
    material: &ChainMaterial,
    depth: u32,
) -> Result<(), ProveError> {
    if depth > MAX_ADMISSION_DEPTH {
        return Err(ProveError::AdmissionDepth);
    }
    write_policy(sink, material.policy);
    sink.write(&[u8::from(material.lane == WitnessLane::Streaming)]);
    sink.write(&material.origin.to_le_bytes());
    sink.write(
        &u64::try_from(material.leaves.len())
            .unwrap_or(u64::MAX)
            .to_le_bytes(),
    );
    for leaf in &material.leaves {
        sink.write(&leaf.step.to_le_bytes());
        sink.write(&leaf.io_digest);
    }
    sink.write(
        &u64::try_from(material.receipts.len())
            .unwrap_or(u64::MAX)
            .to_le_bytes(),
    );
    for receipt in &material.receipts {
        write_receipt(sink, receipt);
    }
    sink.write(
        &u64::try_from(material.admissions.len())
            .unwrap_or(u64::MAX)
            .to_le_bytes(),
    );
    for admission in &material.admissions {
        sink.write(&admission.preceding_leaves.to_le_bytes());
        write_material(sink, &admission.material, depth + 1)?;
    }
    sink.write(
        &u64::try_from(material.frontier.len())
            .unwrap_or(u64::MAX)
            .to_le_bytes(),
    );
    for entry in &material.frontier {
        sink.write(&entry.segment.start.to_le_bytes());
        sink.write(&entry.segment.end.to_le_bytes());
        sink.write(&entry.segment.height.to_le_bytes());
        sink.write(&entry.claim);
    }
    Ok(())
}

/// Write the merge policy: the discriminant, then the deferred cap.
fn write_policy(sink: &mut dyn Sink, policy: MergePolicy) {
    sink.write(&[policy.discriminant()]);
    if let MergePolicy::Deferred { max_open } = policy {
        sink.write(&(max_open as u32).to_le_bytes());
    }
}

/// Read the merge policy the material pins.
fn read_policy(reader: &mut Reader<'_>) -> Result<MergePolicy, VerifierError> {
    let flag = reader.u8().ok_or(VerifierError::Codec)?;
    match flag {
        0 => Ok(MergePolicy::Eager),
        1 => {
            let cap = reader.u32().ok_or(VerifierError::Codec)? as usize;
            Ok(MergePolicy::Deferred { max_open: cap })
        }
        _ => Err(VerifierError::Codec),
    }
}

/// Write one receipt.
fn write_receipt(sink: &mut dyn Sink, receipt: &FoldReceipt) {
    sink.write(&receipt.height.to_le_bytes());
    sink.write(&receipt.left_start.to_le_bytes());
    sink.write(&receipt.left_end.to_le_bytes());
    sink.write(&receipt.left_claim);
    sink.write(&receipt.right_start.to_le_bytes());
    sink.write(&receipt.right_end.to_le_bytes());
    sink.write(&receipt.right_claim);
    sink.write(&receipt.challenge);
    sink.write(&receipt.parent_claim);
    sink.write(&[receipt.basis.discriminant()]);
}

/// Decode one material, recursively, depth-capped.
fn decode_material(reader: &mut Reader<'_>, depth: u32) -> Result<ChainMaterial, VerifierError> {
    if depth > MAX_ADMISSION_DEPTH {
        return Err(VerifierError::Codec);
    }
    let policy = read_policy(reader)?;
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
        let io_digest: [u8; DIGEST_BYTES] = io_raw.try_into().map_err(|_| VerifierError::Codec)?;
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
        policy,
        origin,
        leaves,
        receipts,
        admissions,
        frontier,
    })
}

/// The encoding sink: the byte vector, or the size counter over the
/// same path.
trait Sink {
    /// Write the bytes to the sink.
    fn write(&mut self, bytes: &[u8]);
}

impl Sink for Vec<u8> {
    fn write(&mut self, bytes: &[u8]) {
        self.extend_from_slice(bytes);
    }
}

/// The size counter: the encoding's length without the bytes.
#[derive(Debug)]
struct Counter {
    /// The bytes written so far.
    bytes: u64,
}

impl Sink for Counter {
    fn write(&mut self, bytes: &[u8]) {
        self.bytes += u64::try_from(bytes.len()).unwrap_or(u64::MAX);
    }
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
        self.take(DIGEST_BYTES).and_then(|raw| raw.try_into().ok())
    }

    fn is_empty(&self) -> bool {
        self.pos >= self.bytes.len()
    }
}

#[cfg(test)]
mod tests {
    #![expect(clippy::unwrap_used, reason = "a test fails by panicking")]

    use super::{artifact_encoded_size, decode_artifact, encode_artifact};
    use crate::host::{canary_from_seed, HostLeakGuard};
    use crate::scheduler::MergePolicy;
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
    fn a_deferred_artifact_round_trips_and_pins_its_policy() {
        let source = SeededDigestSource::new([12u8; 32]);
        let mut chain = crate::driver::DeterministicIvc::new(
            b"codec-domain",
            source.seed(),
            canary_from_seed(9),
        )
        .with_policy(MergePolicy::Deferred { max_open: 4 });
        for _ in 0..37 {
            let _ = chain.push(&source).unwrap();
        }
        let artifact = chain.finish_rooted().unwrap();
        let guard = HostLeakGuard::new(canary_from_seed(9));
        let bytes = encode_artifact(&artifact, &guard).unwrap();
        let decoded = decode_artifact(&bytes).unwrap();
        assert_eq!(decoded, artifact);
        assert_eq!(
            decoded.material.policy,
            MergePolicy::Deferred { max_open: 4 }
        );
        // The artifact verifies through the deferred replay.
        let _ = crate::verify_deterministic(&decoded, &source).unwrap();
    }

    #[test]
    fn the_size_counter_agrees_with_the_bytes() {
        let source = SeededDigestSource::new([13u8; 32]);
        let mut chain = crate::driver::DeterministicIvc::new(
            b"codec-domain",
            source.seed(),
            canary_from_seed(9),
        );
        for _ in 0..20 {
            let _ = chain.push(&source).unwrap();
        }
        let artifact = chain.finish_rooted().unwrap();
        let guard = HostLeakGuard::new(canary_from_seed(9));
        let bytes = encode_artifact(&artifact, &guard).unwrap();
        let size = artifact_encoded_size(&artifact).unwrap();
        assert_eq!(size, u64::try_from(bytes.len()).unwrap());
    }

    #[test]
    fn garbage_is_rejected_not_panicked() {
        let bad = decode_artifact(&[0u8; 64]);
        assert!(bad.is_err());
        let truncated = decode_artifact(b"GUANIVC1");
        assert!(truncated.is_err());
        // The version byte of a stale artifact: rejected.
        let stale = decode_artifact(b"GUANIVC1\x01");
        assert!(stale.is_err());
    }
}
