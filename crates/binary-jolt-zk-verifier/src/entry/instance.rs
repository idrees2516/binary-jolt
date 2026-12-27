//! The execution instance of a Single: `proof_nonce || W(8,role) || S || W(c) || Q || cuts ||
//! native_R || V || integer_R || B || Ablock` with empty `Q` and `cuts`, and `Ablock` only
//! when advised.

use binary_jolt_arith::family::capacity::{RecordType, Reservation, Reservations};
use binary_jolt_arith::family::planner::PLACEMENT_RULE_VERSION;
use binary_jolt_arith::Configuration;
use binary_jolt_verifier::advice::AdvisedExecutionError;
use binary_jolt_verifier::bitz::plan::BitzVersion;
use binary_jolt_verifier::error::BinaryJoltVerifierError;
use binary_jolt_verifier::format::ProofKind;
use binary_jolt_verifier::hash_suite::HashSuite;
use binary_jolt_verifier::statement::Statement;
use binary_jolt_verifier::transcript::{Digest256, Integers128, PayloadBuffer, PayloadError, Word};
use binary_jolt_zk_common::Role;

use super::{AdvisedHeader, Context, Header, NONCE_BYTES};

/// The provisional work cap of the Xbigint model (`specs/zk-bitz.md`, "Planner and admission").
const XBIGINT_CAP: u64 = 160_000;
/// The advice convention `c` of raw bytes, the only one an advised Single admits so far.
const RAW_BYTES: u64 = 1;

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
    /// The advised header and the component set of its commitment.
    pub advice: Option<(&'a AdvisedHeader<'a>, u8)>,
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
            advice: header.advice.as_ref().zip(set),
        }
    }

    /// The instance, after checking that an advised header carries the recomputed `E`.
    pub(crate) fn instance(&self) -> Result<PayloadBuffer, BinaryJoltVerifierError> {
        let mut out = PayloadBuffer::new();
        push_raw(&mut out, self.nonce)?;
        push_words(
            &mut out,
            &[ProofKind::ZkExecution as u64, Role::Single.code()],
        )?;
        out.push_statement(self.dimensions, &self.statement.device, self.program)?;
        let convention = self.advice.map_or(0, |_| RAW_BYTES);
        push_words(&mut out, &[convention])?;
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
            let digest = self.common_digest(advised, set)?;
            if digest != *advised.execution_digest {
                return Err(AdvisedExecutionError::Binding.into());
            }
            out.push(&Digest256(digest));
            push_advice(&mut out, advised, set)?;
        }
        Ok(out)
    }

    /// `E = H(Tag(common) || R || S || V || Q || W(N,n_max) || M || J(advice))` with empty `Q`
    /// and `N = 1`.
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
        push_words(&mut common, &[1, advised.horizon.into()])?;
        push_advice(&mut common, advised, set)?;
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
        let (model, cap) = if self.configuration.xbigint() {
            ("bitz/xbigint", XBIGINT_CAP)
        } else if self.configuration.m() {
            ("bitz/m", BitzVersion::DEFAULT.work_budget)
        } else {
            return Ok(());
        };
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

fn push_words(out: &mut PayloadBuffer, values: &[u64]) -> Result<(), PayloadError> {
    for &value in values {
        out.push(&Word::new(value, u64::MAX)?);
    }
    Ok(())
}

/// `M || J(advice)` with `J = commitment_nonce || W(component_set) || root || answers`.
fn push_advice(
    out: &mut PayloadBuffer,
    advised: &AdvisedHeader<'_>,
    set: u8,
) -> Result<(), PayloadError> {
    push_words(out, &advised.region.metadata_words(set, RAW_BYTES))?;
    push_raw(out, advised.nonce)?;
    push_words(out, &[set.into()])?;
    out.push(&Digest256(*advised.root));
    push_raw(out, advised.answers)
}

/// Raw bytes in 16-byte pieces, as the header carries the nonces and answers.
fn push_raw(out: &mut PayloadBuffer, bytes: &[u8]) -> Result<(), PayloadError> {
    let (pieces, []) = bytes.as_chunks::<16>() else {
        return Err(PayloadError::Length);
    };
    for piece in pieces {
        out.push(&Integers128::new(&[u128::from_le_bytes(*piece)], 1)?);
    }
    Ok(())
}
