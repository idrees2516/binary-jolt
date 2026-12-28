//! Generates, certifies and reports binary-jolt's Johnson-regime WHIR schedules.

use std::error::Error;
use std::fs;
use std::io::{self, Write};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Instant;

use binary_jolt_planner::{
    check, check_zk, compose_report, families_report, generate, jobs, johnson_committed_table,
    johnson_tables_from, join_report, ledger_report, manifest_text, openings, parameter_sets,
    parse_manifest, private_report, soundness_ledger_lean, table, trace_parameter_sets,
    Candidates, Table, JOHNSON_COMMAND,
};
use clap::Parser;
use rayon::ThreadPoolBuilder;

const MANIFEST: &str = concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/../../scripts/binary_jolt_johnson_schedules.json"
);

const ZK_MANIFEST: &str = concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/data/zk-johnson-schedules.json"
);

const ZK_TABLE: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/data/zk-johnson-schedules.md");

const WHIR: &str = concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/../binary-jolt-verifier/src/whir"
);

/// Search, certify and report the Johnson-regime schedule manifest.
#[derive(Parser)]
#[command(arg_required_else_help = true)]
struct Args {
    /// Search every row and write the manifest.
    #[arg(long)]
    generate: bool,
    /// Rebuild every row from its recorded decisions, verify every bound exactly, search
    /// every row again and require the manifest's exact text, and compare the verifier's
    /// Johnson tables with the certified manifest.
    #[arg(long)]
    check: bool,
    /// Write the verifier's Johnson trace, static, snapshot and committed tables from the
    /// certified manifest.
    #[arg(long)]
    write_johnson: bool,
    /// The directory of the Johnson tables.
    #[arg(long, default_value = WHIR)]
    whir: PathBuf,
    /// Print the size tables.
    #[arg(long)]
    table: bool,
    /// Certify the committed-mode slice joins, compare `committed_johnson.rs`, and print the report.
    #[arg(long)]
    join: bool,
    /// Print the composed soundness bounds.
    #[arg(long)]
    compose: bool,
    /// Write the exact per-phase soundness ledger: the JSON lines to
    /// `scripts/binary_jolt_phase_ledger.json` and the Lean lemma file to
    /// `BinaryJoltQed/BinaryJoltQed/Protocol/Soundness/Ledger.lean`.
    #[arg(long)]
    ledger: bool,
    /// Certify and print the family opening envelope and backend resources.
    #[arg(long)]
    families: bool,
    /// Use the zero-knowledge list (set 128, one native private source) and its own
    /// manifest and table: `--generate` writes both, `--check` requires the search to
    /// reproduce the manifest and the certified manifest to reproduce the table, and
    /// neither prints the table. The clear manifest supplies the compared clear rows.
    #[arg(long, conflicts_with_all = ["write_johnson", "table", "join", "compose", "families"])]
    zk: bool,
    /// Worker threads (default: all cores).
    #[arg(long)]
    workers: Option<usize>,
    /// The manifest path.
    #[arg(long, default_value = MANIFEST)]
    manifest: PathBuf,
}

fn verify_table(whir: &Path, table: &Table) -> Result<(), Box<dyn Error>> {
    let path = whir.join(table.file);
    let current = fs::read_to_string(&path).map_err(|err| format!("{}: {err}", path.display()))?;
    if current != table.text {
        return Err(format!("{} is stale; run `{JOHNSON_COMMAND}`", path.display()).into());
    }
    Ok(())
}

fn main() -> Result<(), Box<dyn Error>> {
    let args = Args::parse();
    if let Some(workers) = args.workers {
        ThreadPoolBuilder::new()
            .num_threads(workers)
            .build_global()?;
    }
    let mut out = io::stdout().lock();
    let candidates = if args.zk {
        Candidates::zk()
    } else {
        Candidates::legacy()
    };
    let path = if args.zk {
        Path::new(ZK_MANIFEST)
    } else {
        args.manifest.as_path()
    };
    if args.generate {
        let start = Instant::now();
        let total = jobs(&candidates).len();
        let done = AtomicUsize::new(0);
        let rows = generate(&candidates, |id| {
            let n = done.fetch_add(1, Ordering::Relaxed) + 1;
            let _ = writeln!(io::stderr(), "{n}/{total} {id}");
        })?;
        fs::write(path, manifest_text(&rows, &candidates))?;
        writeln!(
            out,
            "{} in {:.1} s",
            path.display(),
            start.elapsed().as_secs_f64()
        )?;
    }
    let text = fs::read_to_string(path)?;
    if args.check
        && !args.generate
        && manifest_text(&generate(&candidates, |_| {})?, &candidates) != text
    {
        let generate = if args.zk {
            "--zk --generate"
        } else {
            "--generate"
        };
        return Err(format!(
            "{} differs from the planner's search; run `{generate}`",
            path.display()
        )
        .into());
    }
    let manifest = parse_manifest(&text, &candidates)?;
    if args.zk {
        let certified = check_zk(&manifest)?;
        let clear = check(&parse_manifest(
            &fs::read_to_string(&args.manifest)?,
            &Candidates::legacy(),
        )?)?;
        let report = private_report(&certified, &clear)?;
        if args.generate {
            fs::write(ZK_TABLE, report)?;
        } else if args.check {
            if fs::read_to_string(ZK_TABLE)? != report {
                return Err(format!("{ZK_TABLE} is stale; run `--zk --generate`").into());
            }
            let milli = certified.public_kappa_milli();
            writeln!(
                out,
                "The search reproduces the zero-knowledge manifest and its table. Certified {} \
                 private trace rows; every row composes to kappa_avg >= {}.{:03} (v = 2^21).",
                certified.rows().len(),
                milli / 1000,
                milli % 1000
            )?;
        } else {
            write!(out, "{report}")?;
        }
        return Ok(());
    }
    let sets = candidates.trace();
    let certified = check(&manifest)?;
    if args.check {
        writeln!(
            out,
            "The search reproduces the manifest. Certified {} trace, {} static and {} snapshot \
             Johnson schedules and {} auxiliary-set trace \
             schedules and {} speculative auxiliary pricing rows; every phase error <= 2^-128 and every Theorem 4.10 hypothesis holds.",
            certified.traces().len(),
            certified.statics().len(),
            certified.snapshots().len(),
            certified.auxiliary().len(),
            certified.auxiliary_pricing().len()
        )?;
        let milli = certified.public_kappa_milli();
        writeln!(
            out,
            "Every public trace row composes to kappa_avg >= {}.{:03} (v = 2^21).",
            milli / 1000,
            milli % 1000
        )?;
        writeln!(
            out,
            "Certificate proves feasibility, not global byte optimality or Rust conformance."
        )?;
    }
    let selected_openings =
        if args.check || args.write_johnson || args.join || args.compose || args.ledger {
            Some(openings(&certified, &sets)?)
    } else if args.families {
        Some(openings(&certified, &sets[..1])?)
    } else {
        None
    };
    if let Some(openings) = &selected_openings {
        if args.check || args.write_johnson {
            for table in johnson_tables_from(openings)? {
                if args.write_johnson {
                    let path = args.whir.join(table.file);
                    fs::write(&path, table.text)?;
                    writeln!(out, "{}", path.display())?;
                } else {
                    verify_table(&args.whir, &table)?;
                }
            }
            if !args.write_johnson {
                writeln!(out, "The four Johnson tables match the certified manifest.")?;
            }
        }
    }
    if args.table {
        write!(out, "{}", table(&certified, &sets)?)?;
    }
    if let Some(openings) = &selected_openings {
        if args.join {
            if !(args.check || args.write_johnson) {
                verify_table(&args.whir, &johnson_committed_table(openings)?)?;
            }
            write!(out, "{}", join_report(openings))?;
        }
        if args.compose {
            write!(out, "{}", compose_report(openings)?)?;
        }
        if args.ledger {
            let json = ledger_report(openings)?;
            let json_path = "scripts/binary_jolt_phase_ledger.json";
            fs::write(json_path, json)?;
            writeln!(out, "{}", json_path)?;
            let lean = soundness_ledger_lean(openings)?;
            let lean_path = "BinaryJoltQed/BinaryJoltQed/Protocol/Soundness/Ledger.lean";
            fs::create_dir_all(
                "BinaryJoltQed/BinaryJoltQed/Protocol/Soundness",
            )?;
            fs::write(lean_path, lean)?;
            writeln!(out, "{}", lean_path)?;
            writeln!(
                out,
                "The ledger's per-phase 2^-128 bounds are decide-checked lemmas."
            )?;
        }
        if args.families {
            write!(out, "{}", families_report(openings)?)?;
        }
    }
    Ok(())
}
