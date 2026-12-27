//! The verifier guest and schedule replay share this module without enabling
//! the prover-only schedule feature in the guest.

use jolt_field::F128;
use jolt_poly::WireFormat;
use jolt_transcript::ClaimDomain;

/// The missing linear coefficient, or the cofactor's missing constant.
pub fn omitted<D: ClaimDomain<F128>>(
    domain: &D,
    format: WireFormat<F128>,
    sent: &[D::Value],
    claim: &D::Value,
) -> Option<D::Value> {
    let sum = |values: &[D::Value]| {
        values
            .iter()
            .fold(domain.constant(F128::default()), |s, v| domain.add(&s, v))
    };
    let known = match format {
        WireFormat::Compressed => sum(sent.get(1..)?),
        WireFormat::EqFactored { tau } => domain.scale(&sum(sent), tau),
    };
    Some(domain.add(claim, &known))
}

/// The factored format carries the cofactor, even for a zero equality coordinate.
pub fn evaluate<D: ClaimDomain<F128>>(
    domain: &D,
    format: WireFormat<F128>,
    sent: &[D::Value],
    claim: &D::Value,
    challenge: F128,
) -> Option<D::Value> {
    let missing = omitted(domain, format, sent, claim)?;
    let fold = |acc, v: &D::Value| domain.scale(&domain.add(&acc, v), challenge);
    let zero = domain.constant(F128::default());
    Some(match format {
        WireFormat::Compressed => {
            let (constant, higher) = sent.split_first()?;
            domain.add(
                constant,
                &fold(higher.iter().rev().fold(zero, fold), &missing),
            )
        }
        WireFormat::EqFactored { .. } => domain.add(&missing, &sent.iter().rev().fold(zero, fold)),
    })
}
