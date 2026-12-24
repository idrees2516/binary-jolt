//! The batch-Boolean proving backend for the port-call queues.
//!
//! A queue collects the port calls a workload issues — SHA-256 compressions,
//! Keccak-f[1600] permutations, Merkle updates — and proves them as one flat
//! reduction per family: every call of a family is one instance of that
//! family's netlist, so repeated compressions, permutations and updates
//! amortize the protocol's per-run costs — the layer zero-checks' shared
//! weight tables, the single final sum-check, one opening per family —
//! across the whole queue instead of per call.
//!
//! The three families' segments ride one challenger in a fixed order, each
//! observing its own family head, so the queue's proof is one transcript the
//! verifier walks once. The queue's witness generation pads each family to
//! the batch dimension with the family's own honest padding — the
//! initial-value zero-block compression, the zero-state permutation, the
//! zero-children step — the same padding the single-family witnesses use.
//!
//! # Security
//!
//! The backend is a completeness- and soundness-critical composition without
//! a Fiat-Shamir analysis: the [`Challenger`] contract is the caller's, as
//! in the family reductions it sequences. Each family's proof opens its own
//! flat table; the caller authenticates every returned opening against its
//! commitment before accepting. The call counts bound into the queue head
//! are the statement's shape, not its data: the calls' own words ride the
//! committed boundary. No PCS is supplied.

use crate::flock::{prove_family, verify_family, Opening, Proof, SHA256_FAMILY};
use crate::keccak::{netlist as keccak_netlist, KeccakF1600, KECCAK_BOUNDARY_WORDS};
use crate::{ProveError, VerifierError};
use binary_jolt_sha256_gkr::merkle::{netlist_merkle_step, MerkleStep};
use binary_jolt_sha256_gkr::netlist::Netlist;
use binary_jolt_sha256_gkr::witness::{
    generate_honest, generate_honest_merkle, CompressInput, HonestWitness,
};

/// The transcript domain label of the queue head.
pub const QUEUE_DOMAIN: &[u8] = b"binary-jolt-flock-queue-v1";

/// The Keccak-f[1600] family's label.
pub const KECCAK_FAMILY: &[u8] = b"keccak-f1600";

/// The Merkle-step family's label.
pub const MERKLE_FAMILY: &[u8] = b"merkle-step";

/// The queue's netlist families, in transcript order.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Family {
    /// The SHA-256 compression family.
    Sha256Compression,
    /// The Keccak-f[1600] permutation family.
    KeccakF1600,
    /// The Merkle-step family.
    MerkleStep,
}

impl Family {
    /// The family's transcript label.
    #[must_use]
    pub const fn label(self) -> &'static [u8] {
        match self {
            Self::Sha256Compression => SHA256_FAMILY,
            Self::KeccakF1600 => KECCAK_FAMILY,
            Self::MerkleStep => MERKLE_FAMILY,
        }
    }

    /// The family's fixed netlist, built once per process and resident for
    /// every later call: the families' circuits are fixed, so the queue
    /// backend and the schedule never rebuild them.
    #[must_use]
    pub fn netlist(self) -> &'static Netlist {
        static SHA256: std::sync::OnceLock<Netlist> = std::sync::OnceLock::new();
        static KECCAK: std::sync::OnceLock<Netlist> = std::sync::OnceLock::new();
        static MERKLE: std::sync::OnceLock<Netlist> = std::sync::OnceLock::new();
        match self {
            Self::Sha256Compression => SHA256.get_or_init(binary_jolt_sha256_gkr::sha256::netlist),
            Self::KeccakF1600 => KECCAK.get_or_init(keccak_netlist),
            Self::MerkleStep => MERKLE.get_or_init(netlist_merkle_step),
        }
    }

    /// All families, in transcript order.
    pub const ALL: [Self; 3] = [Self::Sha256Compression, Self::KeccakF1600, Self::MerkleStep];
}

/// One queued port call.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PortCall {
    /// One SHA-256 compression: a chaining value and a block.
    Sha256 {
        /// The input chaining value.
        cv: [u32; 8],
        /// The message block, big-endian words.
        block: [u32; 16],
    },
    /// One Keccak-f[1600] permutation: the state to permute.
    KeccakF1600 {
        /// The input state, lane `x + 5y`.
        state: [u64; crate::keccak::LANES],
    },
    /// One Merkle update: the two child digests whose parent the step computes.
    MerkleStep {
        /// The left child digest.
        left: [u32; 8],
        /// The right child digest.
        right: [u32; 8],
    },
}

/// A queue of port calls awaiting one batch-Boolean proof.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct PortCallQueue {
    sha256: Vec<CompressInput>,
    keccak: Vec<KeccakF1600>,
    merkle: Vec<MerkleStep>,
}

impl PortCallQueue {
    /// An empty queue.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            sha256: Vec::new(),
            keccak: Vec::new(),
            merkle: Vec::new(),
        }
    }

    /// Enqueue one port call.
    pub fn push(&mut self, call: PortCall) {
        match call {
            PortCall::Sha256 { cv, block } => self.sha256.push(CompressInput { cv, block }),
            PortCall::KeccakF1600 { state } => self.keccak.push(KeccakF1600 { state }),
            PortCall::MerkleStep { left, right } => {
                self.merkle.push(MerkleStep { left, right });
            }
        }
    }

    /// The queue's SHA-256 compression calls.
    #[must_use]
    pub fn sha256_calls(&self) -> &[CompressInput] {
        &self.sha256
    }

    /// The queue's Keccak-f[1600] permutation calls.
    #[must_use]
    pub fn keccak_calls(&self) -> &[KeccakF1600] {
        &self.keccak
    }

    /// The queue's Merkle-step calls.
    #[must_use]
    pub fn merkle_calls(&self) -> &[MerkleStep] {
        &self.merkle
    }

    /// The queue's call count of one family.
    #[must_use]
    pub fn count(&self, family: Family) -> usize {
        match family {
            Family::Sha256Compression => self.sha256.len(),
            Family::KeccakF1600 => self.keccak.len(),
            Family::MerkleStep => self.merkle.len(),
        }
    }

    /// Every family with at least one call, in transcript order.
    #[must_use]
    pub fn families(&self) -> Vec<Family> {
        Family::ALL
            .into_iter()
            .filter(|family| self.count(*family) > 0)
            .collect()
    }

    /// The queue's total call count.
    #[must_use]
    pub fn total(&self) -> usize {
        Family::ALL
            .into_iter()
            .map(|family| self.count(family))
            .sum()
    }
}

/// The queue's honest witnesses: one boundary per family with calls.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct QueueWitness {
    sha256: Option<HonestWitness>,
    keccak: Option<HonestWitness>,
    merkle: Option<HonestWitness>,
}

impl QueueWitness {
    /// One family's witness, if the queue holds its calls.
    #[must_use]
    pub fn family_witness(&self, family: Family) -> Option<&HonestWitness> {
        match family {
            Family::Sha256Compression => self.sha256.as_ref(),
            Family::KeccakF1600 => self.keccak.as_ref(),
            Family::MerkleStep => self.merkle.as_ref(),
        }
    }

    /// Every family's row count, if present.
    #[must_use]
    pub fn rows(&self, family: Family) -> Option<usize> {
        self.family_witness(family)
            .map(|witness| witness.boundary.words.len())
    }
}

/// Map the sha256-gkr witness generation error onto the backend's: the same
/// shapes, the backend's own names.
pub(crate) fn witness_error(error: binary_jolt_sha256_gkr::ProveError) -> ProveError {
    match error {
        binary_jolt_sha256_gkr::ProveError::InputLength => ProveError::InputLength,
        binary_jolt_sha256_gkr::ProveError::Memory => ProveError::Memory,
        binary_jolt_sha256_gkr::ProveError::Shape => ProveError::Shape,
    }
}

/// Generate the queue's honest witnesses at one batch dimension: every
/// family with calls is padded to `2^log_batch` instances with its own
/// honest padding.
///
/// # Errors
/// Returns [`ProveError::InputLength`] when a family holds more calls than
/// the batch dimension admits.
pub fn generate_queue_witness(
    queue: &PortCallQueue,
    log_batch: usize,
) -> Result<QueueWitness, ProveError> {
    // The family witnesses carry the sha256-gkr crate's own generation
    // errors; the queue backend's are the same shapes.
    let n = 1usize << log_batch;
    let sha256 = if queue.sha256.is_empty() {
        None
    } else {
        if queue.sha256.len() > n {
            return Err(ProveError::InputLength);
        }
        Some(generate_honest(log_batch, &queue.sha256).map_err(witness_error)?)
    };
    let keccak = if queue.keccak.is_empty() {
        None
    } else {
        if queue.keccak.len() > n {
            return Err(ProveError::InputLength);
        }
        Some(generate_keccak_honest(log_batch, &queue.keccak)?)
    };
    let merkle = if queue.merkle.is_empty() {
        None
    } else {
        if queue.merkle.len() > n {
            return Err(ProveError::InputLength);
        }
        Some(generate_honest_merkle(log_batch, &queue.merkle).map_err(witness_error)?)
    };
    Ok(QueueWitness {
        sha256,
        keccak,
        merkle,
    })
}

/// Generate the honest Keccak-f[1600] boundary for a batch of
/// `2^log_instances` permutations: fifty words per row, the state's lanes as
/// low and high words.
///
/// The padding instances are the zero state's permutation, the padding the
/// protocol treats like any honest call.
///
/// # Errors
/// Returns [`ProveError::InputLength`] when more calls than instances are
/// supplied.
pub fn generate_keccak_honest(
    log_instances: usize,
    calls: &[KeccakF1600],
) -> Result<HonestWitness, ProveError> {
    let n = 1usize << log_instances;
    if calls.len() > n {
        return Err(ProveError::InputLength);
    }
    let mut rows = Vec::new();
    rows.try_reserve_exact(n).map_err(|_| ProveError::Memory)?;
    for i in 0..n {
        let state = calls
            .get(i)
            .map_or([0u64; crate::keccak::LANES], |call| call.state);
        let mut row = vec![0u32; KECCAK_BOUNDARY_WORDS];
        for (i, lane) in state.iter().enumerate() {
            row[2 * i] = *lane as u32;
            row[2 * i + 1] = (*lane >> 32) as u32;
        }
        rows.push(row);
    }
    Ok(HonestWitness {
        boundary: binary_jolt_sha256_gkr::witness::Boundary { words: rows },
    })
}

/// A queue proof: one flat reduction per family with calls.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct QueueProof {
    /// The family proofs, in transcript order.
    pub families: Vec<FamilyProof>,
}

/// One family's segment of a queue proof.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FamilyProof {
    /// The family.
    pub family: Family,
    /// The family's real call count.
    pub calls: usize,
    /// The family's flat reduction proof.
    pub proof: Proof,
}

/// One family's returned opening: authenticate it against the family's
/// committed flat table before accepting.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FamilyOpening {
    /// The family.
    pub family: Family,
    /// The opening the flat reduction returned.
    pub opening: Opening,
}

/// The queue head: both sides observe the domain and the three call counts.
fn observe_queue_head<T: crate::zerocheck::Challenger>(
    challenger: &mut T,
    queue: &PortCallQueue,
    log_batch: usize,
) {
    challenger.observe_bytes(QUEUE_DOMAIN);
    for family in Family::ALL {
        challenger.observe(&crate::F128::from_raw(
            u128::try_from(queue.count(family)).unwrap_or(u128::MAX),
        ));
    }
    challenger.observe(&crate::F128::from_raw(
        u128::try_from(log_batch).unwrap_or(u128::MAX),
    ));
}

/// Prove a whole queue: one flat reduction per family with calls, all on
/// one challenger.
///
/// Bind the commitment digests of every present family's flat tables to the
/// challenger before calling, in [`Family::ALL`] order; the openings the
/// queue's verifier returns are what the caller authenticates.
///
/// # Errors
/// Returns [`ProveError`] when a family's witness or reduction fails; a
/// vanishing failure means no proof exists.
pub fn prove_queue<T: crate::zerocheck::Challenger>(
    challenger: &mut T,
    queue: &PortCallQueue,
    log_batch: usize,
    witness: &QueueWitness,
) -> Result<QueueProof, ProveError> {
    observe_queue_head(challenger, queue, log_batch);
    let mut families = Vec::new();
    for family in Family::ALL {
        let Some(family_witness) = witness.family_witness(family) else {
            continue;
        };
        if queue.count(family) == 0 {
            return Err(ProveError::InputLength);
        }
        let net = family.netlist();
        let proof = prove_family(challenger, net, family.label(), log_batch, family_witness)?;
        families.push(FamilyProof {
            family,
            calls: queue.count(family),
            proof,
        });
    }
    Ok(QueueProof { families })
}

/// Verify a queue proof and return the families' openings.
///
/// The challenger must be the prover's, bound to the same commitment digests
/// in the same order.
///
/// # Errors
/// Returns [`VerifierError`] for a malformed proof, a family segment the
/// queue head does not admit, or any family's reduction failure.
pub fn verify_queue<T: crate::zerocheck::Challenger>(
    challenger: &mut T,
    queue: &PortCallQueue,
    log_batch: usize,
    proof: &QueueProof,
) -> Result<Vec<FamilyOpening>, VerifierError> {
    observe_queue_head(challenger, queue, log_batch);
    let mut openings = Vec::new();
    let mut segments = proof.families.iter();
    for family in Family::ALL {
        if queue.count(family) == 0 {
            continue;
        }
        let segment = segments.next();
        let Some(segment) = segment.filter(|segment| segment.family == family) else {
            return Err(VerifierError::MessageCount);
        };
        if segment.calls != queue.count(family) {
            return Err(VerifierError::MessageCount);
        }
        let net = family.netlist();
        let opening = verify_family(net, family.label(), log_batch, &segment.proof, challenger)?;
        openings.push(FamilyOpening { family, opening });
    }
    if segments.next().is_some() {
        return Err(VerifierError::MessageCount);
    }
    Ok(openings)
}
