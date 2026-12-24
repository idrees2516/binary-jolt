//! The memory-bounded batch schedule for the port-call queues.
//!
//! One flat reduction's peak residency is linear in the batch: the final
//! sum-check's weight table and folded flat table are the dominant terms,
//! so a queue far larger than the host's budget cannot ride one batch.
//! The schedule is the low-memory answer: a byte budget fixes the largest
//! batch dimension whose modelled peak fits, the queue splits into batches
//! of at most that dimension, and each batch's witness is generated, proved
//! and dropped before the next — the residency control itself. Every batch
//! is an ordinary flat reduction on one challenger, so the scheduled proof
//! is a list of family proofs the verifier walks in order.
//!
//! The peak model counts the allocations the prove path makes at its
//! widest: the weight table and the folded flat table of the final
//! sum-check, the instances' bits, the boundary rows and the zero-check
//! kernel's own tables at the widest layer. It is a host-side estimate —
//! allocator overhead is not counted — and the harness reports the
//! measured residency beside it.
//!
//! # Security
//!
//! The schedule changes no protocol: each batch is [`crate::flock`]'s own
//! reduction with its family head, on one challenger, and the receipt is
//! host-side bookkeeping — batch shapes and proofs, never witness material.
//! The composition's soundness is the sequence's: a challenger that has
//! observed every earlier batch's opening observes the next batch's
//! challenges.

use crate::flock::{prove_family, verify_family, Opening, Proof};
use crate::queue::{witness_error, Family, PortCallQueue};
use crate::{ProveError, VerifierError};

/// The transcript domain label of the schedule head.
pub const SCHEDULE_DOMAIN: &[u8] = b"binary-jolt-flock-schedule-v1";

/// A byte budget for one batch's peak residency.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct BatchBudget {
    /// The budget, in bytes.
    pub bytes: usize,
}

impl BatchBudget {
    /// A budget of `bytes` bytes.
    #[must_use]
    pub const fn new(bytes: usize) -> Self {
        Self { bytes }
    }

    /// The largest batch dimension, as a power of two's logarithm, whose
    /// modelled peak fits the budget.
    #[must_use]
    pub fn max_log_for(&self, net: &binary_jolt_sha256_gkr::netlist::Netlist) -> usize {
        max_log_for_budget(net, self.bytes)
    }
}

/// The modelled peak residency, in bytes, of one flat reduction of
/// `2^log_instances` instances over `net`: the wider of the zero-check
/// kernel's phase (the weight and the three lifted tables plus the packed
/// products at the widest layer) and the final sum-check's phase (the
/// weight table, the folded flat table and the pooled claims'
/// decompositions), both over the instances' bits and boundary rows. The
/// caller's own baseline — the process, the witness, the resident
/// netlists — is not the model's and the harness reports it beside the
/// measurement.
#[must_use]
pub fn peak_model(net: &binary_jolt_sha256_gkr::netlist::Netlist, log_instances: usize) -> usize {
    let n = 1usize << log_instances;
    let boundary_bits = net.boundary_words * 32;
    let wires: usize = net.layers.iter().map(|layer| layer.wires).sum();
    let flat_coords = boundary_bits + wires;
    let flat_pad = flat_coords.next_power_of_two();
    let widest_gates = net
        .layers
        .iter()
        .map(|layer| layer.gates.len())
        .max()
        .unwrap_or(0);
    let gate_pad = widest_gates.next_power_of_two();

    // The shared material: the instances' bits, one byte each, and the
    // boundary rows, four bytes per word.
    let instances = flat_coords * n;
    let rows = 4 * n * net.boundary_words;

    // The zero-check kernel's phase at the widest layer: the weight and the
    // three lifted tables plus the packed products, `4.5 × n × gate_pad`
    // field elements, beside the layer's own three bit tables.
    let kernel = 16 * n * gate_pad * 9 / 2 + 3 * n * gate_pad;

    // The final sum-check's phase: the weight table, `n × flat_pad` field
    // elements, the folded flat table, half as many, and the pooled claims'
    // decomposition vectors, `3 × depth` of `flat_pad` field elements.
    let weight = 16 * n * flat_pad;
    let folded_flat = 8 * n * flat_pad;
    let claims = 16 * flat_pad * 3 * net.depth();

    // The peak is the wider of the two phases — their shared material lives
    // through both.
    (kernel + instances + rows).max(weight + folded_flat + claims + instances + rows)
}

/// The largest batch dimension, as a power-of-two logarithm, whose modelled
/// peak fits `budget` bytes.
#[must_use]
pub fn max_log_for_budget(net: &binary_jolt_sha256_gkr::netlist::Netlist, budget: usize) -> usize {
    (0..=crate::MAX_LOG_INSTANCES)
        .take_while(|&log| peak_model(net, log) <= budget)
        .max()
        .unwrap_or(0)
}

/// One scheduled batch: the batch's dimension and its real call count.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ScheduledBatch {
    /// The batch's dimension, `2^log` instances.
    pub log: usize,
    /// The real calls the batch proves, at most `2^log`.
    pub calls: usize,
}

/// Split `calls` into batches of at most the budget's dimension: full
/// batches first, the ragged last batch at its own dimension.
///
/// No batch at all when the budget admits none: a flat reduction's fixed
/// material — the pooled claims' decomposition vectors — can alone exceed
/// a tight budget at any batch dimension, and an empty plan is the
/// schedule's statement that the family cannot run under it.
#[must_use]
pub fn plan_batches(
    net: &binary_jolt_sha256_gkr::netlist::Netlist,
    calls: usize,
    budget: &BatchBudget,
) -> Vec<ScheduledBatch> {
    if calls == 0 {
        return Vec::new();
    }
    if peak_model(net, 0) > budget.bytes {
        return Vec::new();
    }
    let cap = budget.max_log_for(net);
    let mut batches = Vec::new();
    let mut remaining = calls;
    while remaining > 0 {
        // The ragged last batch rides its own dimension: the smallest that
        // covers what remains, capped by the budget's.
        let log = cap.min(remaining.next_power_of_two().ilog2() as usize);
        let take = remaining.min(1usize << log);
        batches.push(ScheduledBatch { log, calls: take });
        remaining -= take;
    }
    batches
}

/// One family's scheduled segment: the batch shapes and their proofs.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ScheduledFamily {
    /// The family.
    pub family: Family,
    /// The batches, in queue order.
    pub batches: Vec<ScheduledBatch>,
    /// One flat reduction proof per batch.
    pub proofs: Vec<Proof>,
}

/// A schedule's receipt: every family's scheduled segment.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ScheduleReceipt {
    /// The families' segments, in transcript order.
    pub families: Vec<ScheduledFamily>,
}

/// One family's scheduled opening.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ScheduledOpening {
    /// The family.
    pub family: Family,
    /// The batch's index in the family's schedule.
    pub batch: usize,
    /// The batch's flat reduction opening.
    pub opening: Opening,
}

/// The schedule head: both sides observe the domain, the family's label and
/// the batch shapes.
fn observe_schedule_head<T: crate::zerocheck::Challenger>(
    challenger: &mut T,
    family: Family,
    batches: &[ScheduledBatch],
) {
    challenger.observe_bytes(SCHEDULE_DOMAIN);
    challenger.observe_bytes(family.label());
    challenger.observe(&crate::F128::from_raw(
        u128::try_from(batches.len()).unwrap_or(u128::MAX),
    ));
    for batch in batches {
        challenger.observe(&crate::F128::from_raw(
            u128::try_from(batch.log).unwrap_or(u128::MAX),
        ));
        challenger.observe(&crate::F128::from_raw(
            u128::try_from(batch.calls).unwrap_or(u128::MAX),
        ));
    }
}

/// Prove a whole queue under a byte budget: every family's calls split into
/// batches whose modelled peak fits, each batch's witness generated, proved
/// and dropped before the next.
///
/// Bind the commitment digests of every family's batches' flat tables to
/// the challenger before calling, in [`Family::ALL`] and batch order.
///
/// # Errors
/// Returns [`ProveError`] when any batch's witness or reduction fails.
pub fn prove_scheduled<T: crate::zerocheck::Challenger>(
    challenger: &mut T,
    queue: &PortCallQueue,
    budget: &BatchBudget,
) -> Result<ScheduleReceipt, ProveError> {
    let mut families = Vec::new();
    for family in Family::ALL {
        let calls = queue.count(family);
        if calls == 0 {
            continue;
        }
        let net = family.netlist();
        let batches = plan_batches(net, calls, budget);
        if batches.is_empty() {
            return Err(ProveError::Budget);
        }
        observe_schedule_head(challenger, family, &batches);
        let mut proofs = Vec::with_capacity(batches.len());
        let mut offset = 0;
        for batch in &batches {
            // The batch's own witness slice: generated, proved and dropped
            // before the next batch — the residency control.
            let witness = generate_batch_witness(queue, family, offset, batch.calls, batch.log)?;
            let proof = prove_family(challenger, net, family.label(), batch.log, &witness)?;
            proofs.push(proof);
            offset += batch.calls;
        }
        families.push(ScheduledFamily {
            family,
            batches,
            proofs,
        });
    }
    Ok(ScheduleReceipt { families })
}

/// The queue's calls from `offset`, `take` of them.
fn call_slice<T>(calls: &[T], offset: usize, take: usize) -> &[T] {
    let start = offset.min(calls.len());
    let end = (start + take).min(calls.len());
    &calls[start..end]
}

/// Generate one batch's witness: the queue's `take` calls from `offset`,
/// padded to `2^log` instances with the family's own honest padding.
fn generate_batch_witness(
    queue: &PortCallQueue,
    family: Family,
    offset: usize,
    take: usize,
    log: usize,
) -> Result<binary_jolt_sha256_gkr::witness::HonestWitness, ProveError> {
    match family {
        Family::Sha256Compression => binary_jolt_sha256_gkr::witness::generate_honest(
            log,
            call_slice(queue.sha256_calls(), offset, take),
        )
        .map_err(witness_error),
        Family::KeccakF1600 => crate::queue::generate_keccak_honest(
            log,
            call_slice(queue.keccak_calls(), offset, take),
        ),
        Family::MerkleStep => binary_jolt_sha256_gkr::witness::generate_honest_merkle(
            log,
            call_slice(queue.merkle_calls(), offset, take),
        )
        .map_err(witness_error),
    }
}

/// Verify a schedule's receipt and return every batch's opening.
///
/// The challenger must be the prover's, bound to the same commitment digests
/// in family and batch order.
///
/// # Errors
/// Returns [`VerifierError`] for a malformed receipt or any batch's
/// reduction failure.
pub fn verify_scheduled<T: crate::zerocheck::Challenger>(
    challenger: &mut T,
    receipt: &ScheduleReceipt,
) -> Result<Vec<ScheduledOpening>, VerifierError> {
    let mut openings = Vec::new();
    for segment in &receipt.families {
        let net = segment.family.netlist();
        observe_schedule_head(challenger, segment.family, &segment.batches);
        if segment.proofs.len() != segment.batches.len() {
            return Err(VerifierError::MessageCount);
        }
        for (index, (batch, proof)) in segment.batches.iter().zip(&segment.proofs).enumerate() {
            let opening = verify_family(net, segment.family.label(), batch.log, proof, challenger)?;
            openings.push(ScheduledOpening {
                family: segment.family,
                batch: index,
                opening,
            });
        }
    }
    Ok(openings)
}
