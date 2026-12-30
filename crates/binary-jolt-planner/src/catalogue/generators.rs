//! In-process verifier data generators and the independent Python vector renderer.

use std::collections::{BTreeMap, BTreeSet};
use std::ffi::OsString;
use std::fmt::Write as _;
use std::fs;
use std::io::{self, Result as IoResult};
use std::path::Path;
use std::process::{Command, Stdio};

use crate::levels::{Level, Witness};
use crate::phases::entry_phases;
use crate::report::group_digits;
use crate::row::RowId;
use crate::search::rates;
use crate::zk_records::{records_text, zk_records};
use crate::{check, check_zk, johnson_tables, parse_manifest, Candidates, JOHNSON_COMMAND};
use binary_jolt_verifier::public::routes::lane_routes_fresh;
use binary_jolt_verifier::whir::lanes::{CarryMode, PRICED_LOG_SHEETS};
use serde_json::Value;

use super::stage::{Mode, Outcome};
use super::CatalogueError;

pub const WHIR_MANIFEST: &str = "scripts/binary_jolt_johnson_schedules.json";
pub const WHIR_TABLES: &str = "crates/binary-jolt-verifier/src/whir";
pub const PLANS: &str = "crates/binary-jolt-verifier/src/bitz/piop/weight/plans.rs";
pub const FRONTIER: &str = "crates/binary-jolt-verifier/src/bitz/plan/schedule/frontier.rs";
pub const VECTOR_TABLES: &str = "crates/binary-jolt-verifier/src/bitz/plan/tables.rs";
pub const VECTORS: &str =
    "crates/binary-jolt-verifier/tests/vectors/binary_jolt_bitz_planner_vectors.json";
pub const LANE_ROUTES: &str = "crates/binary-jolt-verifier/src/public/routes/lane_routes.bin";
pub const ZK_MANIFEST: &str = "crates/binary-jolt-planner/data/zk-johnson-schedules.json";
pub const ZK_RECORDS: &str = "crates/binary-jolt-planner/data/zk-schedule-records.json";
pub const ZK_SCHEDULE: &str =
    "crates/binary-jolt-verifier/src/admission/descriptor/zk_schedule_generated.rs";

/// A generator's outcome and the repository paths of the assets it owns.
pub struct Generated {
    pub outcome: Outcome,
    pub assets: Vec<String>,
}

fn generator(owner: &str, message: impl ToString) -> CatalogueError {
    CatalogueError::Generator {
        owner: owner.to_owned(),
        message: message.to_string(),
    }
}

/// Certifies the WHIR manifest and compares or writes the four Johnson tables.
pub fn whir(root: &Path, mode: Mode) -> Result<Generated, CatalogueError> {
    let owner = "gen_whir_schedules";
    let text = fs::read_to_string(root.join(WHIR_MANIFEST))
        .map_err(|error| generator(owner, format!("{WHIR_MANIFEST}: {error}")))?;
    let manifest =
        parse_manifest(&text, &Candidates::legacy()).map_err(|error| generator(owner, error))?;
    let certified = check(&manifest).map_err(|error| generator(owner, error))?;
    let tables = johnson_tables(&certified).map_err(|error| generator(owner, error))?;
    let mut assets = vec![WHIR_MANIFEST.to_owned()];
    for table in tables {
        let relative = format!("{WHIR_TABLES}/{}", table.file);
        let path = root.join(&relative);
        match mode {
            Mode::Write => {
                let _ = write_changed(&path, table.text.as_bytes())
                    .map_err(|error| generator(owner, format!("{relative}: {error}")))?;
            }
            Mode::Check => {
                if fs::read_to_string(&path).ok().as_deref() != Some(table.text.as_str()) {
                    return Err(generator(
                        owner,
                        format!("{relative} is stale; run `{JOHNSON_COMMAND}`"),
                    ));
                }
            }
        }
        assets.push(relative);
    }
    Ok(Generated {
        outcome: Outcome::passed(format!(
            "the manifest certifies; the four Johnson tables {}. The schedule re-search runs \
             in `gen_whir_schedules --check` (binary-jolt-ledger.yml)",
            match mode {
                Mode::Check => "match it",
                Mode::Write => "were written from it",
            }
        )),
        assets,
    })
}

/// Certifies the zero-knowledge manifest, then compares or writes its schedule records and
/// the verifier's component map of them: the set it schedules, each private trace row, and
/// the component ID and the projection of the schedule record of each commitment site of
/// each row.
pub fn zk_schedule(root: &Path, mode: Mode) -> Result<Generated, CatalogueError> {
    let owner = "gen_whir_schedules --zk";
    let text = fs::read_to_string(root.join(ZK_MANIFEST))
        .map_err(|error| generator(owner, format!("{ZK_MANIFEST}: {error}")))?;
    let candidates = Candidates::zk();
    let manifest = parse_manifest(&text, &candidates).map_err(|error| generator(owner, error))?;
    let certified = check_zk(&manifest).map_err(|error| generator(owner, error))?;
    let records = zk_records(&certified).map_err(|error| generator(owner, error))?;
    let written = source(root, mode, ZK_RECORDS, records_text(&records))?;
    let mut records = records.into_iter();
    let set = candidates
        .zk_set()
        .ok_or_else(|| generator(owner, "no zero-knowledge set"))?;
    let pairs: BTreeSet<_> = certified
        .rows()
        .iter()
        .map(|(row, _)| rates(row.id))
        .collect();
    let pairs: Vec<_> = pairs.into_iter().collect();
    let &[(rate, shrink)] = pairs.as_slice() else {
        return Err(generator(owner, "private rows with different rates"));
    };
    let mut lists: BTreeMap<_, (Vec<String>, Vec<String>)> = BTreeMap::new();
    for (row, _) in certified.rows() {
        let RowId::Private {
            t,
            carry,
            mode,
            sheets,
            keccak,
        } = row.id
        else {
            return Err(generator(owner, format!("{} is not a private row", row.id)));
        };
        let (rows, sites) = lists.entry((mode, sheets, keccak)).or_default();
        rows.push(format!(
            "    ZkTraceRow {{ log_T: {t}, mu: {}, carry: {}, levels: {}, closing_g: &{:?} }},\n",
            row.mu(),
            grouped(carry),
            row.levels.len(),
            row.closing_g,
        ));
        for (index, body) in row.levels.iter().enumerate() {
            let previous = index.checked_sub(1).and_then(|p| row.levels.get(p));
            let (phases, _) = entry_phases(&body.level, index, previous.map(|b| b.level.q), row.id);
            let entry: Vec<u32> = phases.iter().map(|phase| phase.bits).collect();
            let stored = records
                .next()
                .ok_or_else(|| generator(owner, "a site without a record"))?;
            sites.push(format!(
                "    ZkSite {{ log_T: {t}, level: {index}, component: {set}, record: {} }},\n",
                record(&body.level, &entry, &stored)
            ));
        }
    }
    let mut text = format!(
        "// Generated by `gen_verifier_data`, with `{ZK_RECORDS}`, from `{ZK_MANIFEST}`\n\
         // after `check_zk` certifies it. Rewrite both with `gen_verifier_data --write`.\n\n\
         /// The ZkWhir Single set with a certified private trace schedule.\n\
         const ZK_SCHEDULED_SET: u8 = {set};\n\n\
         /// The set's starting rate exponent and its domain shrink at each transition.\n\
         const ZK_RATES: (u32, u32) = ({rate}, {shrink});\n",
    );
    let keys =
        [false, true].map(|k| [0, PRICED_LOG_SHEETS].map(|s| CarryMode::ALL.map(|c| (c, s, k))));
    let mut table = String::new();
    for (carry, sheets, keccak) in keys.concat().concat() {
        let (rows, sites) = lists.remove(&(carry, sheets, keccak)).unwrap_or_default();
        let (mut name, mut upper) = (carry.name().to_owned(), carry.name().to_uppercase());
        if sheets > 0 {
            name = format!("{name} 2^{sheets}-sheet");
            upper.push_str("_SHEETED");
        }
        if keccak {
            name.push_str(" Keccak");
            upper.push_str("_KECCAK");
        }
        let key = format!("(CarryMode::{carry:?}, {}, {keccak})", sheets > 0);
        writeln!(table, "    ({key}, ZK_{upper}_ROWS, ZK_{upper}_SITES),")
            .map_err(|error| generator(owner, error))?;
        write!(
            text,
            "\n/// The set's {name} private trace rows.\n\
             const ZK_{upper}_ROWS: &[ZkTraceRow] = &[\n{}];\n\n\
             /// Each commitment site of the {name} rows, level 0 the trace commitment and each\n\
             /// later level a transition, with its component ID and schedule record.\n\
             const ZK_{upper}_SITES: &[ZkSite] = &[\n{}];\n",
            rows.concat(),
            sites.concat(),
        )
        .map_err(|error| generator(owner, error))?;
    }
    if !lists.is_empty() {
        return Err(generator(owner, "private rows of unpriced sheets"));
    }
    write!(
        text,
        "\n/// Each schedule by its carry mode, whether it is on more than one sheet and whether it\n\
         /// carries the Keccak pads.\n\
         type ZkKey = (CarryMode, bool, bool);\n\n\
         /// Every private trace schedule with its key.\n\
         const ZK_SCHEDULES: &[(ZkKey, &[ZkTraceRow], &[ZkSite])] = &[\n{table}];\n",
    )
    .map_err(|error| generator(owner, error))?;
    let mut generated = source(root, mode, ZK_SCHEDULE, text)?;
    generated.assets.extend(written.assets);
    Ok(generated)
}

/// A level's schedule record as a `ZkLevel` literal, with the grinding bits of its entry
/// phases in event order and the identity, entry, neighbours, suites and versions of its
/// stored record.
fn record(level: &Level, entry: &[u32], stored: &Value) -> String {
    let id = |id: &Value| {
        format!(
            "ZkRecordId {{ set: {}, log_T: {}, level: {} }}",
            id["set"], id["t"], id["level"]
        )
    };
    let neighbour = |list: &str| optional(stored[list].get(0).map(id));
    let shape = match stored["entry"].get("rate") {
        Some(rate) => format!("ZkEntry::Rate({rate})"),
        None => format!("ZkEntry::Shrink({})", stored["entry"]["shrink"]),
    };
    let suites = stored["suites"].as_array().into_iter().flatten();
    let suites: Vec<String> = suites.map(Value::to_string).collect();
    let witness = |(m, d, b): Witness| format!("({}, {}, {})", grouped(m), grouped(d), grouped(b));
    let mca: Vec<_> = level.mca.iter().copied().map(witness).collect();
    let lanes = level.lanes.as_ref().map(|lanes| {
        let base = lanes
            .base
            .map(|(bits, w)| format!("({bits}, {})", witness(w)));
        format!(
            "ZkLanes {{ carry: {}, a_used: {}, m: {}, p: {}, b: {}, r: {}, len: {}, last: {}, \
             base: {} }}",
            grouped(lanes.carry),
            grouped(lanes.a_used),
            grouped(lanes.m),
            grouped(lanes.p),
            grouped(lanes.b),
            grouped(lanes.r),
            grouped(lanes.len),
            lanes.last,
            optional(base),
        )
    });
    format!(
        "ZkLevel {{ id: {}, entry: {shape}, predecessor: {}, successor: {}, suites: &[{}], \
         placement: {}, schedule: {}, kind: LevelKind::{:?}, k: {}, c: {}, d: {}, a0: {}, \
         ge: &{entry:?}, gq: {}, q: {}, all: {}, gf: &{:?}, mca: &[{}], lanes: {} }}",
        id(&stored["id"]),
        neighbour("predecessors"),
        neighbour("successors"),
        suites.join(", "),
        stored["placement_rule_version"],
        stored["schedule_version"],
        level.kind,
        level.k,
        level.c,
        level.d,
        optional(level.a0.map(grouped)),
        level.gq,
        grouped(level.q),
        level.all,
        level.gf,
        mca.join(", "),
        optional(lanes),
    )
}

fn optional(value: Option<String>) -> String {
    value.map_or_else(|| "None".to_owned(), |value| format!("Some({value})"))
}

/// A decimal literal with `_` between groups of three digits above five digits.
fn grouped(value: u64) -> String {
    let digits = value.to_string();
    if digits.len() <= 5 {
        digits
    } else {
        group_digits(&digits, '_')
    }
}

/// The variables that make a verifier generator test write its tracked asset. A
/// subprocess never inherits them: check mode must not write, and write mode sets only the
/// selected one.
pub const WRITE_SWITCHES: [&str; 2] = ["BITZ_WRITE_PLANS", "BITZ_WRITE_FRONTIER"];

/// A command from the repository root, with its standard output on our standard error so
/// the JSON report alone reaches standard output, and only `write` among the write switches.
pub fn command(root: &Path, program: &OsString, args: &[&str], write: Option<&str>) -> Command {
    let mut command = Command::new(program);
    let _ = command
        .args(args)
        .current_dir(root)
        .stdin(Stdio::null())
        .stdout(Stdio::from(io::stderr()));
    for variable in WRITE_SWITCHES {
        let _ = command.env_remove(variable);
    }
    if let Some(variable) = write {
        let _ = command.env(variable, "1");
    }
    command
}

pub fn write_changed(path: impl AsRef<Path>, bytes: impl AsRef<[u8]>) -> IoResult<bool> {
    let (path, bytes) = (path.as_ref(), bytes.as_ref());
    if fs::read(path).is_ok_and(|old| old == bytes) {
        return Ok(false);
    }
    fs::write(path, bytes)?;
    Ok(true)
}

pub fn source(
    root: &Path,
    mode: Mode,
    asset: &str,
    text: String,
) -> Result<Generated, CatalogueError> {
    let path = root.join(asset);
    match mode {
        Mode::Write => {
            let _ = write_changed(&path, text.as_bytes()).map_err(|e| generator(asset, e))?;
        }
        Mode::Check if fs::read_to_string(path).as_ref().ok() != Some(&text) => {
            return Err(generator(asset, "missing or stale"));
        }
        Mode::Check => {}
    }
    Ok(Generated {
        outcome: Outcome::passed(format!("{asset} {mode:?}")),
        assets: vec![asset.to_owned()],
    })
}

pub const LANE_ROUTES_FRESH: &str =
    "public::routes::template::generate::lane_route_templates_are_fresh";

/// Rewrites `lane_routes.bin` from the route builder. The catalogue never runs it: the
/// per-entry route checks use the template compiled into this process, so the catalogue
/// must be rebuilt after the asset changes.
pub const LANE_ROUTES_COMMAND: &str = "cargo nextest run --release -p binary-jolt-verifier \
     --features test-utils --lib --run-ignored only \
     -E 'test(=public::routes::template::generate::write_lane_route_templates)'";

/// Compares the lane route templates the verifier embeds with the route builder's symbolic
/// factors over masks 0..63, in both modes.
pub fn lane_routes(root: &Path) -> Result<Generated, CatalogueError> {
    lane_route_freshness(|test| {
        let bytes = fs::read(root.join(LANE_ROUTES)).map_err(|e| generator(test, e))?;
        if !lane_routes_fresh()
            || bytes
                != include_bytes!("../../../binary-jolt-verifier/src/public/routes/lane_routes.bin")
                    .as_slice()
        {
            return Err(generator(test, "stale embedded lane routes"));
        }
        Ok(())
    })
}

/// [`lane_routes`] with the test runner supplied. A failure names the regeneration command
/// instead of running it.
pub fn lane_route_freshness(
    mut run: impl FnMut(&str) -> Result<(), CatalogueError>,
) -> Result<Generated, CatalogueError> {
    run(LANE_ROUTES_FRESH).map_err(|error| {
        generator(
            LANE_ROUTES_FRESH,
            format!(
                "{error}; if {LANE_ROUTES} is stale, regenerate it with `{LANE_ROUTES_COMMAND}`, \
                 then rerun the catalogue so it rebuilds against the new template"
            ),
        )
    })?;
    Ok(Generated {
        outcome: Outcome::passed(format!(
            "`{LANE_ROUTES_FRESH}` confirms that the embedded template words equal the route \
             builder's symbolic factors over masks 0..63; the build rejects an asset with a \
             duplicated or missing RAM order bit"
        )),
        assets: vec![LANE_ROUTES.to_owned()],
    })
}

/// Runs the BitZ planner vector generator in check or write mode.
pub fn planner_vectors(root: &Path, mode: Mode) -> Result<Generated, CatalogueError> {
    let flag = match mode {
        Mode::Check => "--check",
        Mode::Write => "--write",
    };
    crate::sweeps::publish(root, "bitz", flag)
        .map_err(|e| generator("binary_jolt_bitz_planner_vectors.py", e))?;
    Ok(Generated {
        outcome: Outcome::passed(format!(
            "`scripts/binary_jolt_bitz_planner_vectors.py {flag}` succeeded"
        )),
        assets: vec![VECTOR_TABLES.to_owned(), VECTORS.to_owned()],
    })
}
