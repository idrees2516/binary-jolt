//! The Guan IVC drivers and the artifact's verification.
//!
//! One internal [`IvcDriver`] drives both lanes; the public surface is two
//! types, [`DeterministicIvc`] and [`StreamingIvc`], so the witness-lane
//! discipline is enforced by the API itself — a streaming push on the
//! deterministic chain does not compile, and the artifact's lane is
//! checked again at verification. The driver wires the whole compiler:
//!
//! - every push takes a statement, derives the leaf claim, absorbs it
//!   into the sequential [`Transcript`], and lets the
//!   [`IntervalScheduler`] fold the frontier the moment equal heights
//!   meet — each fold emitting a [`FoldReceipt`] and releasing the
//!   streaming lane's witnesses for the closed interval,
//! - [`DeterministicIvc`] recomputes statements from the caller's
//!   [`StepSource`] (IVC for `P`), holds no witness material, and its
//!   verifier recomputes every leaf — the artifact's statements are not
//!   trusted at all,
//! - [`StreamingIvc`] captures each arriving [`StreamingInput`]'s
//!   witness into the host-only
//!   [`PendingProverConfig`](crate::host::PendingProverConfig) under a
//!   budget that rejects a push rather than drop material, and its
//!   verifier takes the statements as the input's own claims (streaming
//!   NP),
//! - `finish` closes the chain as its standing frontier — the binomial
//!   forest — and `finish_rooted` folds it into one root claim first,
//! - [`IvcDriver::adopt`] takes a [`PcdMessage`] — another chain's
//!   completed segment, verified standalone first — and continues the
//!   chain behind it: the proof-carrying-data composition.

use crate::error::{ProveError, VerifierError};
use crate::hooks::FoldHook;
use crate::host::{PendingProverConfig, CANARY_LEN};
use crate::pcd::{
    absorb_frontier, absorb_receipt, fold_challenge, fold_claim, leaf_claim, verify_message,
    walk_material, Admission, ChainMaterial, FoldReceipt, FrontierEntry, PcdMessage, SecurityBasis,
    StepStatement, DIGEST_BYTES,
};
use crate::scheduler::{IntervalScheduler, MergeEvent, MergePolicy, Segment};
use crate::transcript::Transcript;
use crate::witness::{StepSource, StreamingInput, WitnessLane};

/// The chain's finished artifact: the whole composition's material plus
/// the sequential transcript's public digest.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IvcArtifact {
    /// The chain's domain bytes.
    pub domain: Vec<u8>,
    /// The deterministic lane's public seed, when the chain ran that lane.
    pub public_seed: Option<[u8; DIGEST_BYTES]>,
    /// The composition's material — leaves, receipts, admissions, the
    /// frontier.
    pub material: ChainMaterial,
    /// The public digest: the sequential transcript's challenge over the
    /// whole log and the standing frontier.
    pub public_digest: [u8; DIGEST_BYTES],
    /// The artifact's security-basis annotation.
    pub basis: SecurityBasis,
}

/// The host-side log span of one frontier entry: which stretch of the
/// leaves, receipts and admissions logs built it.
#[derive(Clone, Copy, Debug)]
struct LogRange {
    leaf_begin: u64,
    leaf_end: u64,
    receipt_begin: u64,
    receipt_end: u64,
    admission_begin: u64,
    admission_end: u64,
}

/// The internal driver of both lanes.
#[derive(Debug)]
pub(crate) struct IvcDriver {
    lane: WitnessLane,
    domain: Vec<u8>,
    public_seed: Option<[u8; DIGEST_BYTES]>,
    scheduler: IntervalScheduler,
    policy: MergePolicy,
    frontier: Vec<FrontierEntry>,
    ranges: Vec<LogRange>,
    transcript: Transcript,
    leaves: Vec<StepStatement>,
    receipts: Vec<FoldReceipt>,
    admissions: Vec<Admission>,
    host: PendingProverConfig,
    retained_cap: Option<usize>,
    hook: Option<Box<dyn FoldHook>>,
}

impl IvcDriver {
    fn new(
        lane: WitnessLane,
        domain: &[u8],
        public_seed: Option<[u8; DIGEST_BYTES]>,
        canary: [u8; CANARY_LEN],
        retained_cap: Option<usize>,
    ) -> Self {
        Self::resumed(
            lane,
            domain,
            public_seed,
            canary,
            retained_cap,
            0,
            MergePolicy::Eager,
        )
    }

    /// The driver of a chain that starts at `origin` under `policy` — the
    /// relay's continuation form.
    fn resumed(
        lane: WitnessLane,
        domain: &[u8],
        public_seed: Option<[u8; DIGEST_BYTES]>,
        canary: [u8; CANARY_LEN],
        retained_cap: Option<usize>,
        origin: u64,
        policy: MergePolicy,
    ) -> Self {
        Self {
            lane,
            domain: domain.to_vec(),
            public_seed,
            scheduler: IntervalScheduler::resume_with_policy(origin, policy),
            policy,
            frontier: Vec::new(),
            ranges: Vec::new(),
            transcript: Transcript::for_chain(domain, lane, public_seed),
            leaves: Vec::new(),
            receipts: Vec::new(),
            admissions: Vec::new(),
            host: PendingProverConfig::new(canary),
            retained_cap,
            hook: None,
        }
    }

    fn push_deterministic(&mut self, source: &dyn StepSource) -> Result<u64, ProveError> {
        if self.lane != WitnessLane::Deterministic {
            return Err(ProveError::LaneMismatch);
        }
        let step = self.scheduler.covered();
        let statement = source.statement_at(step);
        if statement.step != step {
            return Err(ProveError::StatementStep);
        }
        self.push_leaf(statement);
        Ok(step)
    }

    fn push_streaming(&mut self, input: StreamingInput) -> Result<u64, ProveError> {
        if self.lane != WitnessLane::Streaming {
            return Err(ProveError::LaneMismatch);
        }
        let step = self.scheduler.covered();
        if input.statement.step != step {
            return Err(ProveError::StatementStep);
        }
        if let Some(cap) = self.retained_cap {
            if self.host.retained_bytes() + input.witness.len() > cap {
                return Err(ProveError::WitnessBudget);
            }
        }
        self.host.retain_witness(step, &input.witness);
        self.push_leaf(input.statement);
        Ok(step)
    }

    /// Take one leaf into the chain: derive the claim, absorb it, fold as
    /// the scheduler says.
    fn push_leaf(&mut self, statement: StepStatement) {
        let claim = leaf_claim(self.lane, &statement);
        self.transcript.absorb_u64(b"leaf-step", statement.step);
        self.transcript
            .absorb_digest(b"leaf-io", &statement.io_digest);
        self.transcript.absorb_digest(b"leaf-claim", &claim);
        let leaf_count = u64::try_from(self.leaves.len()).unwrap_or(u64::MAX);
        let receipt_count = u64::try_from(self.receipts.len()).unwrap_or(u64::MAX);
        let admission_count = u64::try_from(self.admissions.len()).unwrap_or(u64::MAX);
        self.leaves.push(statement);
        self.frontier.push(FrontierEntry {
            segment: Segment {
                start: self.scheduler.covered(),
                end: self.scheduler.covered() + 1,
                height: 0,
            },
            claim,
        });
        self.ranges.push(LogRange {
            leaf_begin: leaf_count,
            leaf_end: leaf_count + 1,
            receipt_begin: receipt_count,
            receipt_end: receipt_count,
            admission_begin: admission_count,
            admission_end: admission_count,
        });
        let events = self.scheduler.push_leaf();
        self.execute_events(&events);
    }

    /// Execute the scheduler's merges: fold the frontier's top two, emit
    /// and absorb the receipt, release the closed interval's witnesses,
    /// and call the fold hook — where the caller's real per-fold proofs
    /// ride — before the receipt stands.
    fn execute_events(&mut self, events: &[MergeEvent]) {
        for event in events {
            let (right, left, right_range, left_range) = (
                self.frontier.pop(),
                self.frontier.pop(),
                self.ranges.pop(),
                self.ranges.pop(),
            );
            if let (Some(left), Some(right), Some(left_range), Some(right_range)) =
                (left, right, left_range, right_range)
            {
                let challenge =
                    fold_challenge(&event.left, &left.claim, &event.right, &right.claim);
                let parent_claim = fold_claim(&left.claim, &right.claim, &challenge);
                let receipt = FoldReceipt {
                    height: event.parent.height,
                    left_start: event.left.start,
                    left_end: event.left.end,
                    left_claim: left.claim,
                    right_start: event.right.start,
                    right_end: event.right.end,
                    right_claim: right.claim,
                    challenge,
                    parent_claim,
                    basis: SecurityBasis::FiatShamirRom,
                };
                if let Some(hook) = self.hook.as_deref_mut() {
                    hook.on_fold(event, &receipt);
                }
                self.receipts.push(receipt.clone());
                absorb_receipt(&mut self.transcript, &receipt);
                let parent_range = LogRange {
                    leaf_begin: left_range.leaf_begin,
                    leaf_end: right_range.leaf_end,
                    receipt_begin: left_range.receipt_begin,
                    receipt_end: u64::try_from(self.receipts.len()).unwrap_or(u64::MAX),
                    admission_begin: left_range.admission_begin,
                    admission_end: right_range.admission_end,
                };
                let _ = self
                    .host
                    .release_interval(event.parent.start, event.parent.end);
                self.frontier.push(FrontierEntry {
                    segment: event.parent,
                    claim: parent_claim,
                });
                self.ranges.push(parent_range);
            }
        }
    }

    /// Take a verified [`PcdMessage`] — another chain's completed segment —
    /// as this chain's continuation.
    fn adopt(&mut self, message: &PcdMessage) -> Result<u64, ProveError> {
        if message.lane != self.lane {
            return Err(ProveError::LaneMismatch);
        }
        if message.frontier.len() != 1 {
            return Err(ProveError::BadAdmission);
        }
        let entry = &message.frontier[0];
        if entry.segment.start != self.scheduler.covered() {
            return Err(ProveError::BadAdmission);
        }
        // The message verifies standalone before the chain takes it; the
        // deterministic lane's statements are recomputed at the artifact's
        // own verification, where the caller's source covers the global
        // step indices.
        let _ = verify_message(message, None).map_err(|_| ProveError::BadAdmission)?;
        let entry = entry.clone();
        self.transcript
            .absorb_u64(b"admission-start", entry.segment.start);
        self.transcript
            .absorb_u64(b"admission-end", entry.segment.end);
        self.transcript
            .absorb_u64(b"admission-height", u64::from(entry.segment.height));
        self.transcript
            .absorb_digest(b"admission-claim", &entry.claim);
        let leaf_count = u64::try_from(self.leaves.len()).unwrap_or(u64::MAX);
        let receipt_count = u64::try_from(self.receipts.len()).unwrap_or(u64::MAX);
        let admission_count = u64::try_from(self.admissions.len()).unwrap_or(u64::MAX);
        self.admissions.push(Admission {
            preceding_leaves: leaf_count,
            material: Box::new(message.clone()),
        });
        self.frontier.push(entry.clone());
        self.ranges.push(LogRange {
            leaf_begin: leaf_count,
            leaf_end: leaf_count,
            receipt_begin: receipt_count,
            receipt_end: receipt_count,
            admission_begin: admission_count,
            admission_end: admission_count + 1,
        });
        let events = self
            .scheduler
            .push_open(entry.segment)
            .map_err(|_| ProveError::BadAdmission)?;
        self.execute_events(&events);
        Ok(self.scheduler.covered())
    }

    /// Close the chain as its standing frontier.
    #[expect(
        clippy::unnecessary_wraps,
        reason = "the close mirrors the rooted form's fallible flush"
    )]
    fn finish(mut self) -> Result<IvcArtifact, ProveError> {
        let material = ChainMaterial {
            lane: self.lane,
            policy: self.policy,
            origin: self.scheduler.origin(),
            leaves: self.leaves,
            receipts: self.receipts,
            admissions: self.admissions,
            frontier: self.frontier.clone(),
        };
        absorb_frontier(&mut self.transcript, &material.frontier);
        let public_digest = self.transcript.challenge32(b"guan-public-digest");
        Ok(IvcArtifact {
            domain: self.domain,
            public_seed: self.public_seed,
            material,
            public_digest,
            basis: SecurityBasis::FiatShamirRom,
        })
    }

    /// Fold the standing frontier into one root first, then close.
    fn finish_rooted(mut self) -> Result<IvcArtifact, ProveError> {
        let events = self.scheduler.flush_to_root();
        self.execute_events(&events);
        self.finish()
    }

    fn steps(&self) -> u64 {
        self.scheduler.covered()
    }

    /// The chain's origin — the resumed chain's first step.
    fn origin(&self) -> u64 {
        self.scheduler.origin()
    }

    /// The current material's admission nesting depth plus one — the
    /// material itself — for the relay's rollover decision.
    fn material_depth(&self) -> u32 {
        self.nesting_depth() + 1
    }

    fn frontier(&self) -> &[FrontierEntry] {
        &self.frontier
    }

    fn host(&self) -> &PendingProverConfig {
        &self.host
    }

    fn retained_bytes(&self) -> usize {
        self.host.retained_bytes()
    }

    /// The [`PcdMessage`] of frontier entry `index` — the entry's whole
    /// material, ready to cross a trust boundary. The admissions the
    /// entry's span carries are renumbered into the message's own-leaf
    /// frame: an admission's `preceding_leaves` counts the leaves the
    /// *message's* stream holds before it, which is the global count
    /// minus the span's first leaf.
    fn message_of(&self, index: usize) -> Option<PcdMessage> {
        let entry = self.frontier.get(index)?;
        let range = self.ranges.get(index)?;
        let leaves = self
            .leaves
            .get(range.leaf_begin as usize..range.leaf_end as usize)?
            .to_vec();
        let receipts = self
            .receipts
            .get(range.receipt_begin as usize..range.receipt_end as usize)?
            .to_vec();
        let mut admissions = self
            .admissions
            .get(range.admission_begin as usize..range.admission_end as usize)?
            .to_vec();
        for admission in &mut admissions {
            admission.preceding_leaves =
                admission.preceding_leaves.checked_sub(range.leaf_begin)?;
        }
        Some(ChainMaterial {
            lane: self.lane,
            policy: self.policy,
            origin: entry.segment.start,
            leaves,
            receipts,
            admissions,
            frontier: vec![entry.clone()],
        })
    }

    /// The depth of the admissions the chain's material nests: the
    /// deepest admission's own depth — zero when no admission stands. The
    /// material itself is one deeper; the codec carries at most
    /// [`crate::codec::MAX_ADMISSION_DEPTH`] levels.
    fn nesting_depth(&self) -> u32 {
        self.admissions
            .iter()
            .map(|admission| admission.material.admission_depth())
            .max()
            .unwrap_or(0)
    }
}

/// The deterministic lane's driver: **IVC for `P`**. Statements recompute
/// from the [`StepSource`]; no witness material is held.
#[derive(Debug)]
pub struct DeterministicIvc {
    inner: IvcDriver,
}

impl DeterministicIvc {
    /// A chain over `domain` whose statements derive from `public_seed`,
    /// guarded by `canary`.
    #[must_use]
    pub fn new(domain: &[u8], public_seed: [u8; DIGEST_BYTES], canary: [u8; CANARY_LEN]) -> Self {
        Self {
            inner: IvcDriver::new(
                WitnessLane::Deterministic,
                domain,
                Some(public_seed),
                canary,
                None,
            ),
        }
    }

    /// A chain over `domain` that starts at `origin` — the relay's
    /// continuation form: a fresh chain whose steps continue a finished
    /// message's covered interval.
    #[must_use]
    pub fn new_resumed(
        domain: &[u8],
        public_seed: [u8; DIGEST_BYTES],
        canary: [u8; CANARY_LEN],
        origin: u64,
    ) -> Self {
        Self {
            inner: IvcDriver::resumed(
                WitnessLane::Deterministic,
                domain,
                Some(public_seed),
                canary,
                None,
                origin,
                MergePolicy::Eager,
            ),
        }
    }

    /// Run the chain under a merge policy — the eager reference or the
    /// deferred Bentley–Saxe retention-versus-depth trade. A builder:
    /// set before the chain's first push; a chain with pushes behind it
    /// keeps the policy it ran.
    #[must_use]
    pub fn with_policy(mut self, policy: MergePolicy) -> Self {
        self.inner = IvcDriver::resumed(
            WitnessLane::Deterministic,
            &self.inner.domain,
            self.inner.public_seed,
            self.inner.host.canary(),
            self.inner.retained_cap,
            self.inner.origin(),
            policy,
        );
        self
    }

    /// Attach a fold hook — where the caller's real per-fold proofs
    /// ride (the Virtual Spartan lane's). The hook is host-side only,
    /// never serialized into any artifact.
    #[must_use]
    pub fn with_hook(mut self, hook: Box<dyn FoldHook>) -> Self {
        self.inner.hook = Some(hook);
        self
    }

    /// Take the fold hook back out — the host reads its observations
    /// when the chain finishes.
    pub fn take_hook(&mut self) -> Option<Box<dyn FoldHook>> {
        self.inner.hook.take()
    }

    /// Push the next step's statement, recomputed from the source.
    ///
    /// # Errors
    /// [`ProveError::StatementStep`] when the source's statement is not
    /// the chain's next step.
    pub fn push(&mut self, source: &dyn StepSource) -> Result<u64, ProveError> {
        self.inner.push_deterministic(source)
    }

    /// Adopt a verified message as this chain's continuation.
    ///
    /// # Errors
    /// [`ProveError::BadAdmission`] when the message does not continue
    /// this chain or does not verify standalone.
    pub fn adopt(&mut self, message: &PcdMessage) -> Result<u64, ProveError> {
        self.inner.adopt(message)
    }

    /// Close the chain as its standing frontier.
    ///
    /// # Errors
    /// Never in this version; the result keeps the close fallible for the
    /// rooted form's sake.
    pub fn finish(self) -> Result<IvcArtifact, ProveError> {
        self.inner.finish()
    }

    /// Fold the frontier into one root and close.
    ///
    /// # Errors
    /// Never in this version.
    pub fn finish_rooted(self) -> Result<IvcArtifact, ProveError> {
        self.inner.finish_rooted()
    }

    /// The steps covered so far — the absolute next step, the resumed
    /// chain's origin included.
    #[must_use]
    pub fn steps(&self) -> u64 {
        self.inner.steps()
    }

    /// The chain's origin — the resumed chain's first step.
    #[must_use]
    pub fn origin(&self) -> u64 {
        self.inner.origin()
    }

    /// The current material's admission nesting depth: one for a chain
    /// with no admissions, one above the deepest admission otherwise —
    /// the codec's bound applies.
    #[must_use]
    pub fn material_depth(&self) -> u32 {
        self.inner.material_depth()
    }

    /// The standing frontier, bottom (largest) first.
    #[must_use]
    pub fn frontier(&self) -> &[FrontierEntry] {
        self.inner.frontier()
    }

    /// The message of frontier entry `index`.
    #[must_use]
    pub fn message_of(&self, index: usize) -> Option<PcdMessage> {
        self.inner.message_of(index)
    }

    /// The host-only pending configuration.
    #[must_use]
    pub fn host(&self) -> &PendingProverConfig {
        self.inner.host()
    }
}

/// The streaming lane's driver: **streaming NP**. Statements and witnesses
/// arrive once; witnesses are captured host-side under a budget.
#[derive(Debug)]
pub struct StreamingIvc {
    inner: IvcDriver,
}

impl StreamingIvc {
    /// A chain over `domain` that captures arriving witnesses host-side,
    /// bounded by `retained_cap` bytes (no bound when `None`).
    #[must_use]
    pub fn new(domain: &[u8], canary: [u8; CANARY_LEN], retained_cap: Option<usize>) -> Self {
        Self {
            inner: IvcDriver::new(WitnessLane::Streaming, domain, None, canary, retained_cap),
        }
    }

    /// Run the chain under a merge policy — the eager reference or the
    /// deferred Bentley–Saxe retention-versus-depth trade. A builder:
    /// set before the chain's first push.
    #[must_use]
    pub fn with_policy(mut self, policy: MergePolicy) -> Self {
        self.inner = IvcDriver::resumed(
            WitnessLane::Streaming,
            &self.inner.domain,
            self.inner.public_seed,
            self.inner.host.canary(),
            self.inner.retained_cap,
            self.inner.origin(),
            policy,
        );
        self
    }

    /// Attach a fold hook — where the caller's real per-fold proofs
    /// ride. The hook is host-side only, never serialized.
    #[must_use]
    pub fn with_hook(mut self, hook: Box<dyn FoldHook>) -> Self {
        self.inner.hook = Some(hook);
        self
    }

    /// Push the next arriving statement and witness.
    ///
    /// # Errors
    /// [`ProveError::WitnessBudget`] when the push would exceed the
    /// retained-witness budget; [`ProveError::StatementStep`] when the
    /// arriving statement is not the chain's next step.
    pub fn push(&mut self, input: StreamingInput) -> Result<u64, ProveError> {
        self.inner.push_streaming(input)
    }

    /// Adopt a verified message as this chain's continuation.
    ///
    /// # Errors
    /// [`ProveError::BadAdmission`] when the message does not continue
    /// this chain or does not verify standalone.
    pub fn adopt(&mut self, message: &PcdMessage) -> Result<u64, ProveError> {
        self.inner.adopt(message)
    }

    /// Close the chain as its standing frontier.
    ///
    /// # Errors
    /// Never in this version.
    pub fn finish(self) -> Result<IvcArtifact, ProveError> {
        self.inner.finish()
    }

    /// Fold the frontier into one root and close.
    ///
    /// # Errors
    /// Never in this version.
    pub fn finish_rooted(self) -> Result<IvcArtifact, ProveError> {
        self.inner.finish_rooted()
    }

    /// The steps covered so far.
    #[must_use]
    pub fn steps(&self) -> u64 {
        self.inner.steps()
    }

    /// The standing frontier, bottom (largest) first.
    #[must_use]
    pub fn frontier(&self) -> &[FrontierEntry] {
        self.inner.frontier()
    }

    /// The message of frontier entry `index`.
    #[must_use]
    pub fn message_of(&self, index: usize) -> Option<PcdMessage> {
        self.inner.message_of(index)
    }

    /// The host-only pending configuration.
    #[must_use]
    pub fn host(&self) -> &PendingProverConfig {
        self.inner.host()
    }

    /// The witness bytes the host material retains now.
    #[must_use]
    pub fn retained_bytes(&self) -> usize {
        self.inner.retained_bytes()
    }
}

/// Verify a deterministic-lane artifact: every leaf's statement is
/// recomputed from the source — the artifact's copies are not trusted —
/// then the whole composition walks and the public digest must match the
/// transcript's.
///
/// # Errors
/// Any [`VerifierError`] the walk finds.
pub fn verify_deterministic(
    artifact: &IvcArtifact,
    source: &dyn StepSource,
) -> Result<[u8; DIGEST_BYTES], VerifierError> {
    if artifact.material.lane != WitnessLane::Deterministic {
        return Err(VerifierError::LaneMismatch);
    }
    verify_artifact(artifact, Some(source))
}

/// Verify a streaming-lane artifact: the statements are the input's own
/// claims — the io relation's soundness is the caller's per-step proof —
/// and the composition and public digest must walk.
///
/// # Errors
/// Any [`VerifierError`] the walk finds.
pub fn verify_streaming(artifact: &IvcArtifact) -> Result<[u8; DIGEST_BYTES], VerifierError> {
    if artifact.material.lane != WitnessLane::Streaming {
        return Err(VerifierError::LaneMismatch);
    }
    verify_artifact(artifact, None)
}

/// The shared verification: walk the material, rebuild the transcript,
/// compare the digest.
fn verify_artifact(
    artifact: &IvcArtifact,
    source: Option<&dyn StepSource>,
) -> Result<[u8; DIGEST_BYTES], VerifierError> {
    let mut transcript = Transcript::for_chain(
        &artifact.domain,
        artifact.material.lane,
        artifact.public_seed,
    );
    let frontier = walk_material(&artifact.material, source, Some(&mut transcript))?;
    absorb_frontier(&mut transcript, &frontier);
    let digest = transcript.challenge32(b"guan-public-digest");
    if digest != artifact.public_digest {
        return Err(VerifierError::DigestMismatch);
    }
    if artifact.basis != SecurityBasis::FiatShamirRom {
        return Err(VerifierError::BasisMismatch);
    }
    Ok(digest)
}
