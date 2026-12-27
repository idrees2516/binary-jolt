//! The committed selection table `whir/committed_johnson.rs`: for each parameter set, `t`
//! and `b_s`, the committed-mode opening that `--join` selects.

use std::collections::HashMap;
use std::fmt::Write as _;

use super::{header, ExportError};
use crate::cost::{STATIC_ROW_EXPONENTS, TRACE_EXPONENTS};
use crate::join::{Choice, Opening, SliceJoin};
use binary_jolt_verifier::whir::params::ParameterSet;

/// One record: the choice (0 two recursions, 1 two recursions with a forced join, 2 slice
/// join), the joint bridge bits `g_J` of the trace source, and the source's parameter set id
/// ; then, for a join, the
/// trace and static entrance
/// level counts `it` and `js`, the tail parameter set id, `M`, the common query count
/// (high byte first; 0 when both entrances open every position), its query bits and the
/// join batching bits.
fn record(opening: &Opening) -> Result<Vec<u8>, ExportError> {
    let byte = |value: u64, what: &'static str| {
        u8::try_from(value).map_err(|_| ExportError::Opening {
            t: opening.t,
            set: opening.set.id(),
            b_s: opening.b_s,
            what,
        })
    };
    let (tag, join) = match opening.choice {
        Choice::TwoRecursions { forced: None } => (0, None),
        Choice::TwoRecursions { forced: Some(join) } => (1, Some(join)),
        Choice::SliceJoin(join) => (2, Some(join)),
    };
    let mut out = vec![
        tag,
        byte(opening.bridge.into(), "bridge")?,
        opening.source.set.id(),
    ];
    if let Some(SliceJoin {
        it,
        js,
        tail,
        m,
        positions,
        gb,
    }) = join
    {
        out.push(byte(it as u64, "trace entrance")?);
        out.push(byte(js as u64, "static entrance")?);
        out.push(tail.id());
        out.push(byte(m.into(), "join root size")?);
        let (q, gq) = positions.map_or((0, 0), |p| (p.q, p.gq));
        let q = u16::try_from(q).map_err(|_| ExportError::Opening {
            t: opening.t,
            set: opening.set.id(),
            b_s: opening.b_s,
            what: "query count",
        })?;
        out.extend(q.to_be_bytes());
        out.push(byte(gq.into(), "query bits")?);
        out.push(byte(gb.into(), "join batching bits")?);
    }
    Ok(out)
}

/// The table text: one array per trace parameter set in id order, one line per `t = 1..=32`
/// and one record per `b_s = 2..=29` on it. Exponents past a set's certified coverage
/// (its level-0 domain does not fit) carry the absent marker `&[3]`, which the verifier's
/// record decoder rejects before any committed opening reads it.
pub(crate) fn johnson_committed_text(
    openings: &[Opening],
    sets: &[ParameterSet],
    coverage: &[(u8, u32)],
) -> Result<String, ExportError> {
    let by_key: HashMap<_, _> = openings
        .iter()
        .map(|o| ((o.set.id(), o.t, o.b_s), o))
        .collect();
    let mut out = header();
    let _ = writeln!(
        out,
        "pub(super) static COMMITTED_JOHNSON: [(u8, [[&[u8]; {}]; {}]); {}] = [",
        STATIC_ROW_EXPONENTS.count(),
        TRACE_EXPONENTS.count(),
        sets.len()
    );
    for set in sets {
        let _ = writeln!(out, "    ({}, [", set.id());
        // A set absent from the coverage list demands the full grid: it is a coverage
        // regression, not a domain that cannot fit.
        let covered = coverage
            .iter()
            .find(|(id, _)| *id == set.id())
            .map_or(u32::MAX, |&(_, last)| last);
        for t in TRACE_EXPONENTS {
            let records = STATIC_ROW_EXPONENTS
                .map(|b_s| {
                    let Some(opening) = by_key.get(&(set.id(), t, b_s)) else {
                        if t <= covered {
                            return Err(ExportError::MissingOpening {
                                t,
                                set: set.id(),
                                b_s,
                            });
                        }
                        return Ok("&[3]".to_string());
                    };
                    let bytes: Vec<_> = record(opening)?.iter().map(u8::to_string).collect();
                    Ok(format!("&[{}]", bytes.join(", ")))
                })
                .collect::<Result<Vec<_>, ExportError>>()?;
            let _ = writeln!(out, "        [{}], // t = {t}", records.join(", "));
        }
        out.push_str("    ]),\n");
    }
    out.push_str("];\n");
    Ok(out)
}
