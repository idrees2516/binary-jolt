//! The execution instance `proof_nonce || W(8,role) || S || W(c) || Q || cuts || native_R || V
//! || integer_R || B || Ablock`. `Q` and `cuts` are empty on a Single, and `Ablock` is present
//! only when advised, as on every chunk.

use binary_jolt_arith::family::capacity::{RecordType, Reservation, Reservations};
use binary_jolt_arith::family::planner::PLACEMENT_RULE_VERSION;
use binary_jolt_arith::Configuration;
use binary_jolt_verifier::advice::{AdviceRegion, AdvisedExecutionError};
use binary_jolt_verifier::bitz::plan::BitzVersion;
use binary_jolt_verifier::error::BinaryJoltVerifierError;
use binary_jolt_verifier::format::ProofKind;
use binary_jolt_verifier::hash_suite::HashSuite;
use binary_jolt_verifier::key::zk_key_convention;
use binary_jolt_verifier::statement::Statement;
use binary_jolt_verifier::transcript::{Digest256, Integers128, PayloadBuffer, PayloadError, Word};
use binary_jolt_zk_common::Role;

use super::{AdvisedHeader, Context, Header, NONCE_BYTES};
use crate::run::{Chunk, Identity, Roots};

/// The public inputs of one execution instance.
pub(crate) struct Inputs<'a> {
    pub nonce: &'a [u8; NONCE_BYTES],
    /// `log_T, log_K_bytecode, log_K_ram, lowest_address, entry_pc`.
    pub dimensions: [u64; 5],
    pub statement: &'a Statement,
    pub program: &'a [u8; 32],
    pub registration: [u8; 32],
    pub configuration: Configuration,
    pub suite: HashSuite,
    pub reservations: &'a Reservations,
    /// The guest advice convention `c` of the row ([`zk_key_convention`]).
    pub convention: u64,
    /// The advised header and the component set of its commitment.
    pub advice: Option<(&'a AdvisedHeader<'a>, u8)>,
    /// The chunk of a flat run, or `None` on a Single.
    pub chunk: Option<&'a Chunk<'a>>,
}

impl<'a> Inputs<'a> {
    /// The inputs of the Single that `header` declares under `context`.
    pub(crate) fn single(context: &Context<'a>, header: &'a Header<'_>) -> Self {
        let (metadata, set) = (context.metadata, context.advice.map(|f| f.component_set));
        Self {
            nonce: header.nonce,
            dimensions: [
                u64::from(header.log_T.get()),
                metadata.geometry.log_K_bytecode() as u64,
                u64::from(header.log_K_ram),
                metadata.lowest_address,
                metadata.entry_pc,
            ],
            statement: context.statement,
            program: context.program,
            registration: context.row.digest().0,
            configuration: context.row.fields().configuration,
            suite: context.row.hash_suite(),
            reservations: &header.reservations,
            convention: zk_key_convention(context.row).into(),
            advice: header.advice.as_ref().zip(set),
            chunk: None,
        }
    }

    /// The instance, after checking that an advised header carries the recomputed `E` and
    /// that a chunk is advised, within the horizon and between its own cuts.
    pub(crate) fn instance(&self) -> Result<PayloadBuffer, BinaryJoltVerifierError> {
        let mut out = PayloadBuffer::new();
        let mut roots = Roots::default();
        let role = match (self.chunk, self.advice) {
            (None, _) => Some(Role::Single),
            (Some(chunk), Some((advised, _))) => chunk.role(advised.horizon),
            (Some(_), None) => None,
        };
        let role = role.ok_or(AdvisedExecutionError::Cap)?;
        push_raw(&mut out, self.nonce)?;
        push_words(&mut out, &[ProofKind::ZkExecution as u64, role.code()])?;
        out.push_statement(self.dimensions, &self.statement.device, self.program)?;
        push_words(&mut out, &[self.convention])?;
        let mut digest = None;
        if let (Some(chunk), Some((advised, set))) = (self.chunk, self.advice) {
            let e = *digest.insert(self.checked_digest(advised, set)?);
            push_words(&mut out, &chunk.run.q())?;
            push_words(&mut out, &[chunk.index.into(), chunk.run.chunks.into()])?;
            out.push(&Digest256(e));
            let [_, _, log_ram, ..] = self.dimensions;
            for cut in [chunk.input, chunk.output].iter().flatten() {
                cut.push(&mut out, log_ram, &mut roots)?;
            }
        }
        let integer = self.configuration.m() || self.configuration.xbigint();
        let r = Digest256(self.registration);
        if !integer {
            out.push(&r);
        }
        out.push_records(self.reservations)?;
        if integer {
            out.push(&r);
        }
        self.push_model(&mut out)?;
        if let Some((advised, set)) = self.advice {
            let digest = digest.map_or_else(|| self.checked_digest(advised, set), Ok)?;
            out.push(&Digest256(digest));
            push_advice(&mut out, advised, (set, self.convention), Some(&mut roots))?;
        }
        Ok(out)
    }

    /// `E`, which must equal the digest that `advised` carries.
    fn checked_digest(
        &self,
        advised: &AdvisedHeader<'_>,
        set: u8,
    ) -> Result<[u8; 32], BinaryJoltVerifierError> {
        let digest = self.common_digest(advised, set)?;
        if digest != *advised.execution_digest {
            return Err(AdvisedExecutionError::Binding.into());
        }
        Ok(digest)
    }

    /// `E = H(Tag(common) || R || S || V || Q || W(N,n_max) || M || J(advice))`, with empty `Q`
    /// and `N = 1` on a Single.
    pub(crate) fn common_digest(
        &self,
        advised: &AdvisedHeader<'_>,
        set: u8,
    ) -> Result<[u8; 32], PayloadError> {
        let mut common = PayloadBuffer::new();
        common.push_tag("common");
        common.push(&Digest256(self.registration));
        common.push_statement(self.dimensions, &self.statement.device, self.program)?;
        common.push_records(self.reservations)?;
        let run = self.chunk.map(|chunk| (chunk.run.q(), chunk.run.chunks));
        let (q, chunks) = run.unwrap_or((Vec::new(), 1));
        push_words(&mut common, &q)?;
        push_words(&mut common, &[chunks.into(), advised.horizon.into()])?;
        push_advice(&mut common, advised, (set, self.convention), None)?;
        Ok(self.suite.digest(&common.into_bytes()))
    }

    /// `B`: nothing without a BitZ model, else `Tag(p7) || placement || Tag(bitz/model) ||
    /// W(1, cap, t)`, where the tag code `t` adds 1 for reserved M classes
    /// and 2 for reserved Xbigint classes, and `U` lists those classes.
    #[expect(
        clippy::expect_used,
        reason = "a subsequence of ordered reservations is ordered"
    )]
    fn push_model(&self, out: &mut PayloadBuffer) -> Result<(), PayloadError> {
        let (model, version) = if self.configuration.xbigint() {
            ("bitz/xbigint", BitzVersion::XBIGINT)
        } else if self.configuration.m() {
            ("bitz/m", BitzVersion::DEFAULT)
        } else {
            return Ok(());
        };
        let cap = version.zk_work_cap();
        let integer = self.reservations.iter().filter(|e| e.ty().is_integer());
        let u = Reservations::new(integer.copied()).expect("a subsequence keeps the order");
        let bigint = |e: &Reservation| matches!(e.ty(), RecordType::Bigint(_));
        let t = u
            .iter()
            .fold(0u64, |t, e| t | if bigint(e) { 2 } else { 1 });
        let [log_T, _, log_ram, ..] = self.dimensions;
        let mut placement = PayloadBuffer::new();
        placement.push_tag("placement");
        placement.push(&Digest256(self.registration));
        push_words(
            &mut placement,
            &[PLACEMENT_RULE_VERSION.into(), log_T, log_ram, t],
        )?;
        placement.push_records(self.reservations)?;
        placement.push_records(&u)?;
        out.push_tag("p7");
        out.push(&Digest256(self.suite.digest(&placement.into_bytes())));
        out.push_tag(model);
        push_words(out, &[1, cap, t])
    }
}

pub(crate) fn push_words(out: &mut PayloadBuffer, values: &[u64]) -> Result<(), PayloadError> {
    for &value in values {
        out.push(&Word::new(value, u64::MAX)?);
    }
    Ok(())
}

/// `M || J(advice)`, with the root of `J` spaced by `roots` in an instance.
fn push_advice(
    out: &mut PayloadBuffer,
    advised: &AdvisedHeader<'_>,
    (set, convention): (u8, u64),
    roots: Option<&mut Roots>,
) -> Result<(), PayloadError> {
    push_words(out, &advised.region.metadata_words(set, convention))?;
    let (nonce, root, answers) = (advised.nonce, advised.root, advised.answers);
    Identity {
        nonce,
        set,
        root,
        answers,
    }
    .push(out, roots)
}

/// The advice instance `advice_nonce || R || K || M` of advice in `region` committed at
/// `set` under `convention`, for registration `R` and program `K`.
pub(crate) fn advice(
    nonce: &[u8; NONCE_BYTES],
    (registration, program): ([u8; 32], &[u8; 32]),
    region: AdviceRegion,
    (set, convention): (u8, u64),
) -> Result<PayloadBuffer, PayloadError> {
    let mut out = PayloadBuffer::new();
    push_raw(&mut out, nonce)?;
    out.push(&Digest256(registration));
    out.push(&Digest256(*program));
    push_words(&mut out, &region.metadata_words(set, convention))?;
    Ok(out)
}

/// Raw bytes in 16-byte pieces, as the header carries the nonces and answers.
pub(crate) fn push_raw(out: &mut PayloadBuffer, bytes: &[u8]) -> Result<(), PayloadError> {
    let (pieces, []) = bytes.as_chunks::<16>() else {
        return Err(PayloadError::Length);
    };
    for piece in pieces {
        out.push(&Integers128::new(&[u128::from_le_bytes(*piece)], 1)?);
    }
    Ok(())
}
