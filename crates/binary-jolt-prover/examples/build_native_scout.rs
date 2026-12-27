//! Build a portable prebuilt native scout directory and manifest for an Ethereum block guest ELF.
//!
//! ```sh
//! cargo run --locked --profile gpu-bench -p binary-jolt-prover --example build_native_scout -- \
//!   --elf guest.elf --out ./scout --row production --suite sha3_256 --log-t 26
//! ```

use std::{
    env,
    error::Error,
    ffi::OsString,
    fs,
    io::{stdout, Write},
    path::PathBuf,
    time::Instant,
};

use binary_jolt_arith::{Addon, Configuration, LOG_T_MAX};
use binary_jolt_isa::DecodeMode;
use binary_jolt_prover::{continuation::RecordBudget, prover::ProverPreprocessing};
use binary_jolt_recursion::ETHEREUM_BLOCK_MEMORY;
use binary_jolt_tracer::{
    transpile::{NativeSegmentOptions, NativeSegmentProgram},
    BinaryJoltProgram,
};
use binary_jolt_verifier::{
    admission::{
        descriptor::rows::{self, RV64IM_ALL_XBIGINT, RV64IM_ZICCLSM_XKECCAK},
        Admission, DescriptorPolicy,
    },
    whir::WhirBits,
    HashSuite,
};
use serde_json::json;

const CHUNK_CAP: u32 = 256;
const USAGE: &str = "build_native_scout --elf ELF --out DIR \
    [--row production|benchmark] [--suite sha3_256|keccak256] [--log-t N] [--configuration-mask MASK]";

#[derive(Clone, Copy, PartialEq, Eq)]
enum RowKind {
    Production,
    Benchmark,
}

struct Options {
    elf: PathBuf,
    out: PathBuf,
    row: RowKind,
    suite: HashSuite,
    log_t: u8,
    configuration: Configuration,
}

impl Options {
    fn parse(mut args: impl Iterator<Item = OsString>) -> Result<Self, Box<dyn Error>> {
        let mut elf = None;
        let mut out = None;
        let mut row = RowKind::Production;
        let mut suite = HashSuite::Sha3_256;
        let mut log_t = 26_u8;
        let mut configuration_mask = None;

        while let Some(flag) = args.next() {
            let value = args.next().ok_or(USAGE)?;
            match flag.to_str() {
                Some("--elf") => elf = Some(PathBuf::from(value)),
                Some("--out") => out = Some(PathBuf::from(value)),
                Some("--row") => {
                    row = match value.to_str() {
                        Some("production") => RowKind::Production,
                        Some("benchmark") => RowKind::Benchmark,
                        _ => return Err("expected --row production or benchmark".into()),
                    };
                }
                Some("--suite") => {
                    suite = match value.to_str() {
                        Some("sha3_256") => HashSuite::Sha3_256,
                        Some("keccak256") => HashSuite::Keccak256,
                        _ => return Err("expected --suite sha3_256 or keccak256".into()),
                    };
                }
                Some("--log-t") => {
                    let parsed: u8 = value.to_str().ok_or(USAGE)?.parse()?;
                    if parsed == 0 || parsed > LOG_T_MAX {
                        return Err(format!("--log-t must be in 1..={LOG_T_MAX}").into());
                    }
                    log_t = parsed;
                }
                Some("--configuration-mask") => {
                    configuration_mask = Some(value.to_str().ok_or(USAGE)?.parse::<u16>()?);
                }
                _ => return Err(USAGE.into()),
            }
        }

        let elf = elf.ok_or(USAGE)?;
        let out = out.ok_or(USAGE)?;
        let configuration = match configuration_mask {
            Some(mask) => Configuration::from_mask(mask).ok_or("invalid --configuration-mask")?,
            None => match row {
                RowKind::Production => RV64IM_ALL_XBIGINT,
                RowKind::Benchmark => RV64IM_ZICCLSM_XKECCAK.with(Addon::Xbigint),
            },
        };
        Ok(Self {
            elf,
            out,
            row,
            suite,
            log_t,
            configuration,
        })
    }
}

fn admit(
    row: RowKind,
    suite: HashSuite,
    configuration: Configuration,
) -> Result<Admission, Box<dyn Error>> {
    match row {
        RowKind::Production => {
            let descriptor = rows::scoped_eth_block_for(configuration, suite)?;
            Ok(Admission::admit(
                DescriptorPolicy::release(),
                &descriptor.encode(),
            )?)
        }
        RowKind::Benchmark => {
            if suite != HashSuite::Sha3_256 {
                return Err("benchmark continuation rows require --suite sha3_256".into());
            }
            let descriptor = rows::continuation_advice_benchmark(configuration)?;
            Ok(Admission::admit(
                DescriptorPolicy::with_continuations(CHUNK_CAP),
                &descriptor.encode(),
            )?)
        }
    }
}

fn main() -> Result<(), Box<dyn Error>> {
    let options = Options::parse(env::args_os().skip(1))?;
    let admission = admit(options.row, options.suite, options.configuration)?;

    let started = Instant::now();
    let elf = fs::read(&options.elf)?;
    let (preprocessing, admitted) = ProverPreprocessing::<WhirBits>::new_advice_descriptor(
        &elf,
        ETHEREUM_BLOCK_MEMORY,
        DecodeMode::DataHoles,
        (),
        options.configuration.ap(),
        options.configuration,
        &admission,
    )?;
    let (mut decoded, _memory, protected) = admitted.into_parts();
    decoded.memory_init = Vec::new();
    let source = BinaryJoltProgram::from_rv64_image_with_mode(
        elf,
        Vec::new(),
        decoded,
        preprocessing.bytecode().configuration().source_profile(),
        DecodeMode::DataHoles,
    );
    let domains = RecordBudget::scout_domains_for(&preprocessing, options.log_t)?;
    let segment_options = NativeSegmentOptions::default();
    let compile_flags = NativeSegmentProgram::compile_flags_for(segment_options);
    let artifact = NativeSegmentProgram::build_prebuilt_dir(
        &options.out,
        &source,
        DecodeMode::DataHoles,
        preprocessing.bytecode(),
        Some(protected),
        &domains,
        segment_options,
    )?;
    let manifest_bytes = fs::metadata(&artifact.manifest_path)?.len();
    let dir_bytes = artifact.object_bytes.saturating_add(manifest_bytes);
    let total_seconds = started.elapsed().as_secs_f64();

    let mut out_handle = stdout().lock();
    serde_json::to_writer_pretty(
        &mut out_handle,
        &json!({
            "directory": artifact.directory,
            "manifest_path": artifact.manifest_path,
            "object_path": artifact.object_path,
            "object_bytes": artifact.object_bytes,
            "manifest_bytes": manifest_bytes,
            "dir_bytes": dir_bytes,
            "configuration_mask": options.configuration.mask(),
            "log_t": options.log_t,
            "native_tuning": segment_options.native_tuning,
            "compile_flags": compile_flags,
            "manifest": {
                "format_version": artifact.manifest.format_version,
                "elf_blake3": artifact.manifest.elf_blake3,
                "plan_blake3": artifact.manifest.plan_blake3,
                "capture_blake3": artifact.manifest.capture_blake3,
                "generator_fingerprint": artifact.manifest.generator_fingerprint,
                "arch": artifact.manifest.arch,
                "os": artifact.manifest.os,
                "segment_rows": artifact.manifest.segment_rows,
                "object": artifact.manifest.object,
                "object_sha256": artifact.manifest.object_sha256,
            },
            "generate_seconds": artifact.timings.generate.as_secs_f64(),
            "compile_seconds": artifact.timings.compile.as_secs_f64(),
            "load_seconds": artifact.timings.load.as_secs_f64(),
            "total_seconds": total_seconds,
        }),
    )?;
    writeln!(out_handle)?;
    Ok(())
}
