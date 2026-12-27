use std::{
    env, fs,
    io::Write,
    path::{Path, PathBuf},
    process::{Command, Stdio},
};

use crate::{provenance::sha256, PipelineResult};
use sha2::{Digest, Sha256};
use tempfile::NamedTempFile;

use super::{
    prebuilt::{check_cap, check_traps_json, CAP_ENV},
    GuestImage, NodeGuestManifest, PrebuiltGuest,
};

/// Build the recursion node guest image using the census crate and trap inventory.
pub struct CensusGuestBuilder {
    /// Target directory reserved for this builder while it builds and loads images.
    pub target: PathBuf,
    pub build_runner: PathBuf,
    pub llvm_objdump: PathBuf,
}

impl CensusGuestBuilder {
    /// Locate `llvm-objdump` from `LLVM_OBJDUMP` or the pinned `1.99.1` toolchain sysroot.
    pub fn default_llvm_objdump() -> PipelineResult<PathBuf> {
        if let Some(path) = env::var_os("LLVM_OBJDUMP") {
            return Ok(PathBuf::from(path));
        }
        let output = Command::new("rustc")
            .args(["+1.99.1", "--print", "target-libdir"])
            .output()?;
        if !output.status.success() {
            return Err("failed to query rustc +1.99.1 target-libdir for llvm-objdump".into());
        }
        let libdir = String::from_utf8(output.stdout)?;
        let tool = PathBuf::from(libdir.trim())
            .with_file_name("bin")
            .join("llvm-objdump");
        if tool.is_file() {
            Ok(tool)
        } else {
            Ok(PathBuf::from("llvm-objdump"))
        }
    }

    /// Compile the Node for `cap` and write a verified prebuilt guest directory at `dir`.
    pub fn write_dir(&self, dir: &Path, cap: u32) -> PipelineResult<NodeGuestManifest> {
        let (image, build_record) = self.build_node(cap)?;
        PrebuiltGuest::write_dir(dir, &image, &build_record, cap)
    }

    fn build_node(&self, cap: u32) -> PipelineResult<(GuestImage, Vec<u8>)> {
        let repo = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let census = repo.join("crates/binary-jolt-keccak/rv-census");
        fs::create_dir_all(&self.target)?;
        let mut command = Command::new(&self.build_runner);
        let _ = command
            .arg("--")
            .arg("bash")
            .arg(census.join("build-guest.sh"));
        let _ = command.env("CARGO_TARGET_DIR", &self.target);
        let _ = command.env_remove("RUSTC_WRAPPER");
        let _ = command.env_remove("CARGO_PROFILE_RELEASE_DEBUG");
        let _ = command.env_remove("BINARY_JOLT_RECURSION_TEST_OOM");
        let _ = command.env_remove("CARGO_PROFILE_RELEASE_OPT_LEVEL");
        let _ = command.env(CAP_ENV, cap.to_string());
        let binary = "node-rv-verifier-guest";
        if !command
            .args([
                "--no-default-features",
                "--features",
                "node-experimental",
                "--bin",
                binary,
            ])
            .status()?
            .success()
        {
            return Err("failed to build the recursion node guest".into());
        }
        let elf = self.target.join("rv64im-census/release").join(binary);
        let inventory = repo.join("crates/binary-jolt-trace/tests/gf128/inventory-runtime.py");
        let bytes = fs::read(&elf)?;
        let build_record = fs::read(elf.with_added_extension("build.json"))?;
        let record = serde_json::from_slice(&build_record)?;
        check_cap(&record, &bytes, cap)?;
        let traps = self.inventory(&elf, &bytes, &inventory)?;
        Ok((GuestImage { elf: bytes, traps }, build_record))
    }

    fn inventory(&self, elf: &Path, bytes: &[u8], script: &Path) -> PipelineResult<String> {
        let elf_hash = sha256(bytes);
        let tool = resolve_tool(&self.llvm_objdump)?;
        // Use the installed executable's identity instead of spawning --version on hits.
        let mut key = Sha256::new();
        key.update(&elf_hash);
        key.update(Sha256::digest(fs::read(script)?));
        key.update(self.llvm_objdump.as_os_str().as_encoded_bytes());
        key.update(tool.as_os_str().as_encoded_bytes());
        #[cfg(unix)]
        {
            use std::os::unix::fs::MetadataExt;
            let stat = tool.metadata()?;
            key.update(stat.dev().to_le_bytes());
            key.update(stat.ino().to_le_bytes());
            key.update(stat.len().to_le_bytes());
            key.update(stat.ctime().to_le_bytes());
            key.update(stat.ctime_nsec().to_le_bytes());
            key.update(stat.mtime().to_le_bytes());
            key.update(stat.mtime_nsec().to_le_bytes());
        }
        #[cfg(not(unix))]
        key.update(Sha256::digest(fs::read(&tool)?));

        let cache = self.target.join("rv64im-census/release/trap-cache");
        fs::create_dir_all(&cache)?;
        let path = cache.join(hex::encode(key.finalize()));
        if let Ok(entry) = fs::read_to_string(&path) {
            if let Some((checksum, traps)) = entry.split_once('\n') {
                if checksum == sha256(traps.as_bytes()) {
                    return Ok(traps.to_owned());
                }
            }
        }

        let mut temp = NamedTempFile::new_in(cache)?;
        let status = Command::new("python3")
            .stdout(Stdio::null())
            .arg("-B")
            .arg(script)
            .arg(elf)
            .arg("--objdump")
            .arg(&self.llvm_objdump)
            .arg("--write-manifest")
            .arg(temp.path())
            .status()?;
        if !status.success() {
            return Err("failed to inventory the recursion node guest".into());
        }
        let traps = fs::read_to_string(temp.path())?;
        check_traps_json(&traps, &elf_hash, true)?;
        // Only publish validated output. Checksum the original text to preserve exact bytes.
        writeln!(temp, "{}", sha256(traps.as_bytes()))?;
        temp.write_all(traps.as_bytes())?;
        let _ = temp.persist(path)?;
        Ok(traps)
    }
}

fn is_executable(path: &Path) -> bool {
    let Ok(metadata) = path.metadata() else {
        return false;
    };
    if !metadata.is_file() {
        return false;
    }
    #[cfg(unix)]
    {
        use libc::X_OK;
        use std::{ffi::CString, os::unix::ffi::OsStrExt};
        let Ok(cpath) = CString::new(path.as_os_str().as_bytes()) else {
            return false;
        };
        // SAFETY: `cpath` is a valid NUL-terminated path buffer for the duration of the call.
        unsafe { libc::access(cpath.as_ptr(), X_OK) == 0 }
    }
    #[cfg(not(unix))]
    {
        true
    }
}

fn resolve_tool(path: &Path) -> PipelineResult<PathBuf> {
    if path.components().count() == 1 {
        if let Some(paths) = env::var_os("PATH") {
            for dir in env::split_paths(&paths) {
                let candidate = dir.join(path);
                if is_executable(&candidate) {
                    return Ok(candidate.canonicalize()?);
                }
            }
        }
        return Err(format!("cannot find executable {} on PATH", path.display()).into());
    }
    Ok(path.canonicalize()?)
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    // keep: (e) a stale Node or another horizon cannot stand in for the requested guest
    #[test]
    fn capped_guest_checks_both_cap_and_elf() -> PipelineResult<()> {
        let record = json!({
            "inputs": {(CAP_ENV): {"value": "19"}},
            "bin": "node-rv-verifier-guest", "features": ["node", "node-experimental"],
            "elf_sha256": sha256(b"node"),
        });
        check_cap(&record, b"node", 19)?;
        assert!(check_cap(&record, b"node", 18).is_err());
        assert!(check_cap(&record, b"old", 19).is_err());
        Ok(())
    }
    // keep: (c) cache hits preserve the exact inventory and bind each input independently
    #[test]
    fn inventory_reuses_only_matching_inputs() -> PipelineResult<()> {
        let dir = tempfile::tempdir()?;
        let root = dir.path();
        let elf = root.join("node");
        let script = root.join("inventory.py");
        let counter = root.join("runs");
        let mut builder = CensusGuestBuilder {
            target: root.to_owned(),
            build_runner: PathBuf::new(),
            llvm_objdump: root.join("objdump"),
        };
        let stub = r"import hashlib, json, pathlib, sys
elf = pathlib.Path(sys.argv[1])
with elf.with_name('runs').open('a') as f:
    f.write('x')
pathlib.Path(sys.argv[-1]).write_text(json.dumps({
    'elf_sha256': hashlib.sha256(elf.read_bytes()).hexdigest(),
    'sites': [{'address': 4, 'word': '0x00100073'}]
}) + '\n')
";
        fs::write(&script, stub)?;
        fs::write(&builder.llvm_objdump, "v1")?;
        fs::write(&elf, "a")?;
        let run = |builder: &CensusGuestBuilder| builder.inventory(&elf, &fs::read(&elf)?, &script);
        let first = run(&builder)?;
        assert_eq!(first, run(&builder)?);
        assert_eq!(fs::read(&counter)?, b"x");
        let cache = root.join("rv64im-census/release/trap-cache");
        let entry = fs::read_dir(&cache)?.next().ok_or("no cache entry")??;
        fs::write(entry.path(), "invalid")?;
        assert_eq!(first, run(&builder)?);
        assert_eq!(first, run(&builder)?);
        assert_eq!(fs::read(&counter)?, b"xx");
        let corrupted = format!("{}\n{{}}", sha256(first.as_bytes()));
        fs::write(entry.path(), corrupted)?;
        assert_eq!(first, run(&builder)?);
        assert_eq!(first, run(&builder)?);
        assert_eq!(fs::read(&counter)?, b"xxx");
        fs::write(&elf, "b")?;
        assert_ne!(first, run(&builder)?);
        fs::write(script.as_path(), format!("{stub}# revision\n"))?;
        let _ = run(&builder)?;
        fs::write(&builder.llvm_objdump, "version two")?;
        let _ = run(&builder)?;
        builder.llvm_objdump = root.join("another");
        fs::write(&builder.llvm_objdump, "version two")?;
        let _ = run(&builder)?;
        assert_eq!(fs::read(&counter)?, b"xxxxxxx");
        Ok(())
    }
}
