//! The schedule records of the zero-knowledge trace rows, `data/zk-schedule-records.json`:
//! one record per commitment site of each certified private row, with the identity,
//! dimensions, transition and lane values that S3's catalogue requires
//! (`specs/zk-whir.md`, "Catalogue and certification").

use binary_jolt_arith::family::planner::PLACEMENT_RULE_VERSION;
use binary_jolt_verifier::whir::lanes::CarryMode;
use binary_jolt_verifier::HashSuite;
use serde_json::{json, Value};

use crate::certificate::CertifiedZk;
use crate::emit::ManifestError;
use crate::row::{Role, RowId};
use crate::search::rates;
use crate::ZK_TRACE_SET;

const SCHEMA: &str = "f128-johnson-zk-records-v1";
/// The version of the private schedule law that S3's "Search and replay" defines.
const ZK_SCHEDULE_VERSION: u32 = 1;
/// The suites a record admits: both digest suites hash 32-byte nodes, which the schedule
/// prices.
const ZK_SUITES: [HashSuite; 2] = [HashSuite::Sha3_256, HashSuite::Keccak256];

/// A record's identity: its set, role, carry mode, logical trace exponent, level, on more
/// than one committed sheet its sheets, and on a row with Keccak pads that flag.
fn id((mode, sheets, keccak): (CarryMode, u32, bool), t: u32, level: usize) -> Value {
    let role = Role::Trace.name();
    let mut id =
        json!({ "set": ZK_TRACE_SET, "role": role, "mode": mode.name(), "t": t, "level": level });
    if sheets > 0 {
        id["sheets"] = json!(sheets);
    }
    if keccak {
        id["keccak"] = json!(true);
    }
    id
}

/// The records of `certified`, row by row and level by level.
pub(crate) fn zk_records(certified: &CertifiedZk) -> Result<Vec<Value>, ManifestError> {
    let mut records = Vec::new();
    for (row, _) in certified.rows() {
        let RowId::Private {
            t,
            mode,
            sheets,
            keccak,
            ..
        } = row.id
        else {
            return Err(ManifestError::new(format!(
                "{} is not a private row",
                row.id
            )));
        };
        let (rate, shrink) = rates(row.id);
        let last = row.levels.len() - 1;
        for (index, body) in row.levels.iter().enumerate() {
            let level = &body.level;
            let lanes = level
                .lanes
                .as_ref()
                .ok_or_else(|| ManifestError::new(format!("{}: a clear level", row.id)))?;
            let (logical, padded, entry) = match index {
                0 => (t + sheets + 1, row.mu(), json!({ "rate": rate })),
                _ => (
                    level.k + level.c,
                    level.k + level.c,
                    json!({ "shrink": shrink }),
                ),
            };
            let neighbour = |other: Option<usize>| {
                let other = other.filter(|&other| other <= last);
                other
                    .map(|other| id((mode, sheets, keccak), t, other))
                    .into_iter()
                    .collect::<Vec<_>>()
            };
            records.push(json!({
                "id": id((mode, sheets, keccak), t, index),
                "suites": ZK_SUITES.map(HashSuite::id),
                "model": "none",
                "placement_rule_version": PLACEMENT_RULE_VERSION,
                "schedule_version": ZK_SCHEDULE_VERSION,
                "logical_mu": logical,
                "padded_mu": padded,
                "entry": entry,
                "encoding": "coset-32",
                "tag": "leaf-trace",
                "fold": if lanes.last { "affine-base" } else { "affine" },
                "k": level.k,
                "c": level.c,
                "d": level.d,
                "K": level.big_k(),
                "n": level.n(),
                "carry": lanes.carry,
                "A_used": lanes.a_used,
                "M": lanes.m,
                "p": lanes.p,
                "B": lanes.b,
                "r": lanes.r,
                "D": lanes.len,
                "E": level.extra(),
                "predecessors": neighbour(index.checked_sub(1)),
                "successors": neighbour(Some(index + 1)),
            }));
        }
    }
    Ok(records)
}

/// The records file: its schema, set and one record per line.
pub(crate) fn records_text(records: &[Value]) -> String {
    let records: Vec<String> = records.iter().map(|record| format!("  {record}")).collect();
    format!(
        "{{\"schema\": \"{SCHEMA}\", \"set_id\": {ZK_TRACE_SET}, \"records\": [\n{}\n]}}\n",
        records.join(",\n")
    )
}

#[cfg(test)]
#[expect(clippy::unwrap_used, reason = "a panic is how a test fails")]
mod tests {
    use std::collections::HashSet;

    use super::{records_text, zk_records};
    use crate::{check_zk, parse_manifest, Candidates};

    // keep: (d) the checked-in records are the certified manifest's, with one identity per site
    #[test]
    fn the_records_file_is_the_certified_projection() {
        let manifest = include_str!("../data/zk-johnson-schedules.json");
        let zk = check_zk(&parse_manifest(manifest, &Candidates::zk()).unwrap()).unwrap();
        let records = zk_records(&zk).unwrap();
        assert_eq!(
            records_text(&records),
            include_str!("../data/zk-schedule-records.json")
        );
        let ids: HashSet<String> = records.iter().map(|r| r["id"].to_string()).collect();
        assert_eq!(ids.len(), records.len());
    }
}
