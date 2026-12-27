use std::{
    env::consts::{ARCH, OS},
    fmt::Write as _,
    fs::{self, File, Metadata, OpenOptions, Permissions},
    io::{Error as IoError, ErrorKind, Read as _, Write as _},
    os::unix::fs::{MetadataExt, OpenOptionsExt, PermissionsExt},
    path::{self, Component, Path, PathBuf},
    process,
    sync::{
        atomic::{AtomicU64, Ordering},
        Arc, LazyLock,
    },
    time::Instant,
};

use binary_jolt_arith::{KeccakCallExt, Variant};
use binary_jolt_isa::{BigintFlavour, DecodeMode, KeccakCall, PortCall, INSTRUCTION_BYTES};
use blake3::{Hash, Hasher};
use common::{constants::RAM_START_ADDRESS, protected_words::ProtectedWords};
use sha2::{Digest, Sha256};

use super::{
    release::BaseKey, NativeBasePlan, NativeSegmentOptimization, NativeSegmentOptions, WRITE,
};
use crate::{
    segment::{RecordDomains, PAGE_WORDS, SEGMENT_ROWS},
    transpile::{
        generate::BASE_REGION_SHIFT, node::cache::TranslationCache, CompileTimings, Optimization,
        TranspileError, TranspiledProgram,
    },
    BinaryJoltProgram,
};

pub(super) const PREBUILT_MANIFEST_FILE: &str = "manifest";
pub(super) const PREBUILT_OBJECT_FILE: &str = "scout.so";
const MANIFEST_FORMAT_VERSION: u32 = 1;

static SEGMENTS: LazyLock<TranslationCache<SegmentKey>> = LazyLock::new(TranslationCache::new);

#[expect(
    unused_results,
    reason = "Hasher::update returns the hasher for chaining"
)]
pub(super) static GENERATOR_FINGERPRINT: LazyLock<Hash> = LazyLock::new(|| {
    let sources: &[&[u8]] = &[
        include_bytes!("../compile.rs"),
        include_bytes!("../generate.rs"),
        include_bytes!("../generate/access.rs"),
        include_bytes!("../generate/base.rs"),
        include_bytes!("../generate/base_access.h"),
        include_bytes!("../generate/base_memory.c"),
        include_bytes!("../generate/dispatch.rs"),
        include_bytes!("../generate/segment.rs"),
        include_bytes!("../generate/segment/access.h"),
        include_bytes!("../generate/segment/bigint.h"),
        include_bytes!("../generate/segment/bigint.rs"),
        include_bytes!("../generate/segment/gf.h"),
        include_bytes!("../generate/segment/keccak.h"),
        include_bytes!("../generate/segment/port.c"),
        include_bytes!("../generate/segment/reachability.rs"),
        include_bytes!("execution/segment.rs"),
    ];
    let mut hasher = Hasher::new();
    for source in sources {
        hasher.update(&(source.len() as u64).to_le_bytes());
        hasher.update(source);
    }
    // Values emitted into C whose definitions live outside the generator.
    for value in [
        RAM_START_ADDRESS,
        WRITE,
        PAGE_WORDS,
        u64::from(u64::BITS),
        INSTRUCTION_BYTES,
    ] {
        hasher.update(&value.to_le_bytes());
    }
    let calls = KeccakCall::ALL
        .into_iter()
        .map(PortCall::Keccak)
        .chain(BigintFlavour::all().map(PortCall::Bigint));
    for call in calls {
        hasher.update(&call.advice_code().to_le_bytes());
        for port in call.ports() {
            hasher.update(&[port.base_register, u8::from(port.access.writes())]);
            hasher.update(&port.ram_first_word.to_le_bytes());
            hasher.update(&port.words.to_le_bytes());
        }
        match call {
            PortCall::Bigint(flavour) => {
                hasher.update(&flavour.prime_slot().to_le_bytes());
                hasher.update(&[u8::from(flavour.is_inverse())]);
                for limb in flavour.modulus() {
                    hasher.update(&limb.to_le_bytes());
                }
            }
            PortCall::Keccak(flavour) => {
                for slot in [8, 16] {
                    hasher.update(&flavour.initialization_constant(slot).to_le_bytes());
                }
            }
        }
    }
    hasher.finalize()
});

unsafe extern "C" {
    fn geteuid() -> u32;
}

pub(super) fn current_euid() -> u32 {
    // SAFETY: POSIX geteuid has no preconditions and never fails.
    unsafe { geteuid() }
}

/// Translation identity for a native segment scout within this process and target.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(crate) struct SegmentKey {
    base: BaseKey,
    capture: Hash,
    object_sha256: Option<[u8; 32]>,
}

pub(crate) fn has_segments() -> bool {
    SEGMENTS.has_entries()
}

impl NativeSegmentOptions<'_> {
    pub(super) fn hot_regions(self) -> Vec<u64> {
        let mut regions: Vec<_> = self
            .hot_pcs
            .iter()
            .map(|pc| pc >> BASE_REGION_SHIFT)
            .collect();
        regions.sort_unstable();
        regions.dedup();
        regions
    }
}

#[expect(
    unused_results,
    reason = "Hasher::update returns the hasher for chaining"
)]
pub(crate) fn segment_key(
    program: &BinaryJoltProgram,
    mode: DecodeMode,
    plan: NativeBasePlan<'_>,
    protected: Option<&ProtectedWords>,
    domains: &RecordDomains,
    options: NativeSegmentOptions<'_>,
) -> SegmentKey {
    let mut capture = Hasher::new();
    capture.update(&[
        u8::from(matches!(plan, NativeBasePlan::Fixture(_))),
        options.optimization as u8,
        u8::from(options.native_tuning),
        u8::from(protected.is_some()),
    ]);
    if let Some(words) = protected {
        capture.update(&words.ranges().len().to_le_bytes());
        for range in words.ranges() {
            capture.update(&range.start.to_le_bytes());
            capture.update(&range.end.to_le_bytes());
        }
    }
    capture.update(&domains.count().to_le_bytes());
    capture.update(&domains.straddles());
    capture.update(&domains.starts().len().to_le_bytes());
    for &(pc, domain) in domains.starts() {
        capture.update(&pc.to_le_bytes());
        capture.update(&[u8::from(domain.is_some()), domain.unwrap_or_default()]);
    }
    let regions = options.hot_regions();
    capture.update(&regions.len().to_le_bytes());
    for region in regions {
        capture.update(&region.to_le_bytes());
    }
    for row in plan.decoded_rows().iter().filter(|row| row.call.is_some()) {
        capture.update(&[u8::from(row.variant == Some(Variant::ADVICE))]);
    }
    SegmentKey {
        base: BaseKey::for_binary_program(program, mode, plan),
        capture: capture.finalize(),
        object_sha256: None,
    }
}

impl SegmentKey {
    pub(super) const fn with_object_sha256(mut self, digest: [u8; 32]) -> Self {
        self.object_sha256 = Some(digest);
        self
    }

    pub(crate) fn lookup(self) -> Option<Arc<TranspiledProgram>> {
        SEGMENTS.lookup(&self)
    }

    pub(crate) fn get_or_load(
        self,
        load: impl FnOnce() -> Result<TranspiledProgram, TranspileError>,
    ) -> Result<(Arc<TranspiledProgram>, CompileTimings), TranspileError> {
        let (native, timings, _) = SEGMENTS.get_or_load(self, Instant::now(), load)?;
        Ok((native, timings))
    }
}

pub(super) fn is_safe_cached_library(path: &Path) -> bool {
    let euid = current_euid();
    let Some(parent) = path.parent() else {
        return false;
    };
    let Ok(parent_meta) = fs::symlink_metadata(parent) else {
        return false;
    };
    if !parent_meta.is_dir() || parent_meta.uid() != euid || parent_meta.mode() & 0o022 != 0 {
        return false;
    }
    let Ok(meta) = fs::symlink_metadata(path) else {
        return false;
    };
    meta.is_file() && meta.uid() == euid && meta.mode() & 0o022 == 0
}

pub(super) const fn segment_optimization(optimization: NativeSegmentOptimization) -> Optimization {
    match optimization {
        NativeSegmentOptimization::O1 => Optimization::O1,
        NativeSegmentOptimization::O2 => Optimization::O2,
        NativeSegmentOptimization::O3 => Optimization::O3,
    }
}

/// Manifest binding a prebuilt native scout shared object to its ELF, plan,
/// capture configuration, generator version, target platform, and object SHA-256.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PrebuiltScoutManifest {
    pub format_version: u32,
    pub elf_blake3: String,
    pub plan_blake3: String,
    pub capture_blake3: String,
    pub generator_fingerprint: String,
    pub arch: String,
    pub os: String,
    pub segment_rows: usize,
    pub object: String,
    pub object_sha256: String,
}

impl PrebuiltScoutManifest {
    pub(super) fn for_key(key: SegmentKey, object: String, object_sha256: String) -> Self {
        Self {
            format_version: MANIFEST_FORMAT_VERSION,
            elf_blake3: key.base.image.to_hex().to_string(),
            plan_blake3: key.base.plan.to_hex().to_string(),
            capture_blake3: key.capture.to_hex().to_string(),
            generator_fingerprint: GENERATOR_FINGERPRINT.to_hex().to_string(),
            arch: ARCH.to_owned(),
            os: OS.to_owned(),
            segment_rows: SEGMENT_ROWS,
            object,
            object_sha256,
        }
    }

    pub(super) fn encode(&self) -> String {
        let mut out = String::new();
        let _ = writeln!(out, "format_version={}", self.format_version);
        let _ = writeln!(out, "elf_blake3={}", self.elf_blake3);
        let _ = writeln!(out, "plan_blake3={}", self.plan_blake3);
        let _ = writeln!(out, "capture_blake3={}", self.capture_blake3);
        let _ = writeln!(out, "generator_fingerprint={}", self.generator_fingerprint);
        let _ = writeln!(out, "arch={}", self.arch);
        let _ = writeln!(out, "os={}", self.os);
        let _ = writeln!(out, "segment_rows={}", self.segment_rows);
        let _ = writeln!(out, "object={}", self.object);
        let _ = writeln!(out, "object_sha256={}", self.object_sha256);
        out
    }

    pub(super) fn parse(text: &str) -> Result<Self, TranspileError> {
        let mut format_version = None;
        let mut elf_blake3 = None;
        let mut plan_blake3 = None;
        let mut capture_blake3 = None;
        let mut generator_fingerprint = None;
        let mut arch = None;
        let mut os = None;
        let mut segment_rows = None;
        let mut object = None;
        let mut object_sha256 = None;

        for (index, raw_line) in text.lines().enumerate() {
            let line = raw_line.strip_suffix('\r').unwrap_or(raw_line);
            if line.is_empty() {
                continue;
            }
            let Some((key, value)) = line.split_once('=') else {
                return Err(TranspileError::Load(format!(
                    "malformed prebuilt native scout manifest line {}: expected key=value",
                    index + 1
                )));
            };
            let slot: &mut Option<String> = match key {
                "format_version" => &mut format_version,
                "elf_blake3" => &mut elf_blake3,
                "plan_blake3" => &mut plan_blake3,
                "capture_blake3" => &mut capture_blake3,
                "generator_fingerprint" => &mut generator_fingerprint,
                "arch" => &mut arch,
                "os" => &mut os,
                "segment_rows" => &mut segment_rows,
                "object" => &mut object,
                "object_sha256" => &mut object_sha256,
                other => {
                    return Err(TranspileError::Load(format!(
                        "unknown prebuilt native scout manifest key '{other}'"
                    )));
                }
            };
            if slot.replace(value.to_owned()).is_some() {
                return Err(TranspileError::Load(format!(
                    "duplicate prebuilt native scout manifest key '{key}'"
                )));
            }
        }

        let require = |slot: Option<String>, name: &str| -> Result<String, TranspileError> {
            slot.filter(|value| !value.is_empty()).ok_or_else(|| {
                TranspileError::Load(format!(
                    "missing required prebuilt native scout manifest key '{name}'"
                ))
            })
        };
        let format_version = require(format_version, "format_version")?
            .parse::<u32>()
            .map_err(|_| {
                TranspileError::Load("invalid prebuilt native scout manifest format_version".into())
            })?;
        let segment_rows = require(segment_rows, "segment_rows")?
            .parse::<usize>()
            .map_err(|_| {
                TranspileError::Load("invalid prebuilt native scout manifest segment_rows".into())
            })?;
        let manifest = Self {
            format_version,
            elf_blake3: require(elf_blake3, "elf_blake3")?,
            plan_blake3: require(plan_blake3, "plan_blake3")?,
            capture_blake3: require(capture_blake3, "capture_blake3")?,
            generator_fingerprint: require(generator_fingerprint, "generator_fingerprint")?,
            arch: require(arch, "arch")?,
            os: require(os, "os")?,
            segment_rows,
            object: require(object, "object")?,
            object_sha256: require(object_sha256, "object_sha256")?,
        };
        for (name, hex) in [
            ("elf_blake3", manifest.elf_blake3.as_str()),
            ("plan_blake3", manifest.plan_blake3.as_str()),
            ("capture_blake3", manifest.capture_blake3.as_str()),
            (
                "generator_fingerprint",
                manifest.generator_fingerprint.as_str(),
            ),
            ("object_sha256", manifest.object_sha256.as_str()),
        ] {
            if !is_lower_hex_32(hex) {
                return Err(TranspileError::Load(format!(
                    "invalid 32-byte lowercase hex digest in prebuilt native scout manifest key '{name}'"
                )));
            }
        }
        Ok(manifest)
    }

    pub(super) fn verify_against(&self, expected: SegmentKey) -> Result<(), TranspileError> {
        if self.format_version != MANIFEST_FORMAT_VERSION {
            return Err(TranspileError::Load(format!(
                "unsupported prebuilt native scout manifest format_version {}, expected {MANIFEST_FORMAT_VERSION}",
                self.format_version
            )));
        }
        if self.arch != ARCH {
            return Err(TranspileError::Load(format!(
                "prebuilt native scout architecture mismatch: manifest has '{}', host is '{ARCH}'",
                self.arch
            )));
        }
        if self.os != OS {
            return Err(TranspileError::Load(format!(
                "prebuilt native scout OS mismatch: manifest has '{}', host is '{OS}'",
                self.os
            )));
        }
        if self.segment_rows != SEGMENT_ROWS {
            return Err(TranspileError::Load(format!(
                "prebuilt native scout SEGMENT_ROWS mismatch: manifest has {}, expected {SEGMENT_ROWS}",
                self.segment_rows
            )));
        }
        let expected_generator = GENERATOR_FINGERPRINT.to_hex();
        if self.generator_fingerprint != expected_generator.as_str() {
            return Err(TranspileError::Load(format!(
                "prebuilt native scout generator fingerprint mismatch: manifest has {}, expected {expected_generator}",
                self.generator_fingerprint
            )));
        }
        let expected_elf = expected.base.image.to_hex();
        if self.elf_blake3 != expected_elf.as_str() {
            return Err(TranspileError::Load(format!(
                "prebuilt native scout ELF digest mismatch: manifest has {}, expected {expected_elf}",
                self.elf_blake3
            )));
        }
        let expected_plan = expected.base.plan.to_hex();
        if self.plan_blake3 != expected_plan.as_str() {
            return Err(TranspileError::Load(format!(
                "prebuilt native scout bytecode plan digest mismatch: manifest has {}, expected {expected_plan}",
                self.plan_blake3
            )));
        }
        let expected_capture = expected.capture.to_hex();
        if self.capture_blake3 != expected_capture.as_str() {
            return Err(TranspileError::Load(format!(
                "prebuilt native scout capture digest mismatch: manifest has {}, expected {expected_capture}",
                self.capture_blake3
            )));
        }
        if !is_single_normal_filename(&self.object) {
            return Err(TranspileError::Load(format!(
                "invalid prebuilt native scout object filename '{}'",
                self.object
            )));
        }
        Ok(())
    }
}

fn is_lower_hex_32(text: &str) -> bool {
    text.len() == 64
        && text
            .bytes()
            .all(|byte| matches!(byte, b'0'..=b'9' | b'a'..=b'f'))
}

fn is_single_normal_filename(name: &str) -> bool {
    let mut components = Path::new(name).components();
    matches!(components.next(), Some(Component::Normal(_))) && components.next().is_none()
}

pub(super) fn sha256_bytes(bytes: &[u8]) -> ([u8; 32], String) {
    let digest: [u8; 32] = Sha256::digest(bytes).into();
    let mut hex = String::with_capacity(64);
    for byte in digest {
        let _ = write!(hex, "{byte:02x}");
    }
    (digest, hex)
}

pub(super) fn sha256_file_hex(path: &Path) -> Result<(String, u64), TranspileError> {
    let bytes = fs::read(path).map_err(|error| {
        TranspileError::Load(format!(
            "failed to read prebuilt native scout object '{}': {error}",
            path.display()
        ))
    })?;
    let len = u64::try_from(bytes.len()).map_err(|_| {
        TranspileError::Load(format!(
            "prebuilt native scout object '{}' size overflows u64",
            path.display()
        ))
    })?;
    let (_, hex) = sha256_bytes(&bytes);
    Ok((hex, len))
}

pub(super) fn write_manifest_atomic(
    dir: &Path,
    manifest: &PrebuiltScoutManifest,
) -> Result<PathBuf, TranspileError> {
    static NEXT: AtomicU64 = AtomicU64::new(0);
    let dir = path::absolute(dir)?;
    let destination = dir.join(PREBUILT_MANIFEST_FILE);
    let encoded = manifest.encode();
    let temp = loop {
        let candidate = dir.join(format!(
            ".{PREBUILT_MANIFEST_FILE}.tmp-{}-{}",
            process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        match OpenOptions::new()
            .write(true)
            .create_new(true)
            .mode(0o644)
            .open(&candidate)
        {
            Ok(mut file) => {
                file.write_all(encoded.as_bytes())?;
                file.sync_all()?;
                break candidate;
            }
            Err(error) if error.kind() == ErrorKind::AlreadyExists => {}
            Err(error) => return Err(error.into()),
        }
    };
    fs::set_permissions(&temp, Permissions::from_mode(0o644))?;
    fs::rename(&temp, &destination)?;
    Ok(destination)
}

fn check_trusted_meta(
    path: &Path,
    label: &str,
    meta: &Metadata,
    expect_dir: bool,
    euid: u32,
) -> Result<(), TranspileError> {
    let (kind_ok, expected) = if expect_dir {
        (meta.is_dir(), "a real directory")
    } else {
        (meta.is_file(), "a regular file")
    };
    if !kind_ok {
        return Err(TranspileError::Load(format!(
            "prebuilt native scout {label} '{}' is not {expected}",
            path.display()
        )));
    }
    if meta.uid() != euid {
        return Err(TranspileError::Load(format!(
            "prebuilt native scout {label} '{}' is owned by uid {}, expected {euid}",
            path.display(),
            meta.uid()
        )));
    }
    if meta.mode() & 0o022 != 0 {
        return Err(TranspileError::Load(format!(
            "prebuilt native scout {label} '{}' is writable by group or others (mode {:04o})",
            path.display(),
            meta.mode() & 0o7777
        )));
    }
    Ok(())
}

fn read_trusted_file(path: &Path, label: &str, euid: u32) -> Result<Vec<u8>, TranspileError> {
    let io_err = |verb: &str, error: IoError| {
        TranspileError::Load(format!(
            "prebuilt native scout {label} '{}' {verb}: {error}",
            path.display()
        ))
    };
    let lstat = fs::symlink_metadata(path).map_err(|e| io_err("missing or unreadable", e))?;
    check_trusted_meta(path, label, &lstat, false, euid)?;
    let mut file = File::open(path).map_err(|e| io_err("open failed", e))?;
    let fstat = file.metadata().map_err(|e| io_err("metadata failed", e))?;
    check_trusted_meta(path, label, &fstat, false, euid)?;
    if fstat.dev() != lstat.dev() || fstat.ino() != lstat.ino() {
        return Err(TranspileError::Load(format!(
            "prebuilt native scout {label} '{}' changed while opening",
            path.display()
        )));
    }
    let mut bytes = Vec::new();
    let _ = file
        .read_to_end(&mut bytes)
        .map_err(|e| io_err("read failed", e))?;
    Ok(bytes)
}

pub(super) fn verify_prebuilt_dir(
    dir: &Path,
    expected: SegmentKey,
) -> Result<(Vec<u8>, [u8; 32], PrebuiltScoutManifest), TranspileError> {
    let abs_dir = path::absolute(dir).map_err(|error| {
        TranspileError::Load(format!(
            "failed to resolve prebuilt native scout directory '{}': {error}",
            dir.display()
        ))
    })?;
    let euid = current_euid();
    let dir_meta = fs::symlink_metadata(&abs_dir).map_err(|error| {
        TranspileError::Load(format!(
            "prebuilt native scout directory '{}' missing or unreadable: {error}",
            abs_dir.display()
        ))
    })?;
    check_trusted_meta(&abs_dir, "directory", &dir_meta, true, euid)?;
    let manifest_path = abs_dir.join(PREBUILT_MANIFEST_FILE);
    let manifest_bytes = read_trusted_file(&manifest_path, "manifest", euid)?;
    let text = String::from_utf8(manifest_bytes).map_err(|error| {
        TranspileError::Load(format!(
            "prebuilt native scout manifest '{}' is not valid UTF-8: {error}",
            manifest_path.display()
        ))
    })?;
    let manifest = PrebuiltScoutManifest::parse(&text)?;
    manifest.verify_against(expected)?;
    let object_path = abs_dir.join(&manifest.object);
    let object_bytes = read_trusted_file(&object_path, "object", euid)?;
    let (digest, actual_sha256) = sha256_bytes(&object_bytes);
    if actual_sha256 != manifest.object_sha256 {
        return Err(TranspileError::Load(format!(
            "prebuilt native scout object SHA-256 mismatch for '{}': manifest has {}, file has {actual_sha256}",
            object_path.display(),
            manifest.object_sha256
        )));
    }
    Ok((object_bytes, digest, manifest))
}
