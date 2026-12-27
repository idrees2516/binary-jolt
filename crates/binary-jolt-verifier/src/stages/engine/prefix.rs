//! Prefix mode: gathers that share the batch's head rounds and leave it at
//! one sent exit, after which the native member continues alone.

use super::{sumcheck_error, Batch, Evidence, Instance, Read};
use crate::bitz::bridge::ports::prefix::{ExitShape, PortExit};
use crate::domain::StageDomain;
use crate::stages::hosted::PrefixExit;
use crate::stages::wire::Plan;
use crate::sumcheck::degree_schedule;
use jolt_field::F128;
use jolt_sumcheck::BatchPrelude;

/// How a batch runs its rounds.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mode {
    Ordinary,
    /// `members` gathers of per-round `degrees` take the head rounds; the
    /// exit sends `shape.width()` fields.
    Prefix {
        shape: ExitShape,
        members: usize,
        degrees: &'static [usize],
    },
}

/// What the prefix established: the gathers' shared coefficient, the sent
/// exit and the gathers' residual `α Σ_j G_j(r_bit)`, which is never sent.
pub struct PrefixResult<V> {
    pub alpha: F128,
    pub exit: V,
    pub port_exit: PortExit<V>,
    pub residual: V,
}

/// The batch point, the claim after the tail and the prefix result.
type Reduced<V> = (Vec<F128>, V, PrefixResult<V>);

pub(super) struct Exit {
    schedule: PrefixExit,
    shape: ExitShape,
    members: usize,
}

impl<'b, B: Batch<D>, D: StageDomain> Instance<'b, B, D> {
    /// A batch with gathers and no hosted member, admitted with the merged
    /// head degrees; the plan sends the exit after the head.
    pub(super) fn prefix(
        batch: &'b B,
        shape: ExitShape,
        members: usize,
        degrees: &[usize],
    ) -> Read<Self> {
        let native = batch.prelude()?;
        if !batch.hosted()?.is_empty() {
            let reason = "a prefix batch hosts no member".to_owned();
            return Err(sumcheck_error(B::STAGE, reason).into());
        }
        let gathers = vec![degrees; members];
        let schedule = PrefixExit::new(native.max_num_vars, native.max_degree, &gathers)?;
        let (inputs, outputs) = batch.parts()?;
        let rounds = schedule.degrees().to_vec();
        let plan = Plan::new(B::STAGE, inputs, rounds, outputs, false)?
            .with_exit(schedule.exit(), shape.width())?;
        let error = |source: jolt_sumcheck::SumcheckError<F128>| {
            sumcheck_error(B::STAGE, source.to_string())
        };
        let merged = degree_schedule(schedule.degrees()).map_err(error)?;
        let prelude = BatchPrelude::try_new_scheduled(native.members, merged).map_err(error)?;
        Ok(Self {
            batch,
            hosted: Vec::new(),
            prelude,
            native_offset: 0,
            member_offsets: Vec::new(),
            plan,
            prefix: Some(Exit {
                schedule,
                shape,
                members,
            }),
        })
    }
}

/// The gathers' input claims, checked against the shape before any draw.
pub(super) fn gathers<B: Batch<D>, D: StageDomain>(
    exit: &Exit,
    batch: &B,
    inputs: &B::Inputs,
) -> Read<Vec<D::Value>> {
    let gathers = batch.gathers(inputs)?;
    if gathers.len() != exit.members {
        let reason = "the gathers do not match the shape".to_owned();
        return Err(sumcheck_error(B::STAGE, reason).into());
    }
    Ok(gathers)
}

/// Steps 5 and 6 after the native coefficients: one α for every gather,
/// then the head, the exit and the native tail.
pub(super) fn reduce<B: Batch<D>, D: StageDomain, E: Evidence<D>>(
    (exit, gathers): (&Exit, Vec<D::Value>),
    mut claim: D::Value,
    evidence: &mut E,
    domain: &mut D,
) -> Read<Reduced<D::Value>> {
    let alpha = evidence.draw(B::STAGE)?;
    for gather in &gathers {
        claim = domain.add(&claim, &domain.scale(gather, alpha));
    }
    record!(message("round"));
    let reduced = evidence.prefix(B::STAGE, &exit.schedule, claim, exit.shape, domain)?;
    let result = PrefixResult {
        alpha,
        exit: reduced.exit,
        port_exit: reduced.port_exit,
        residual: reduced.residual,
    };
    Ok((reduced.point, reduced.value, result))
}
