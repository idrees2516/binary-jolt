use std::{fs, path::Path, str};

use binary_jolt_verifier::{
    admission::{
        descriptor::{admission::CONTINUATION_ADVICE_CHUNK_CAP, rows},
        Admission, DescriptorPolicy,
    },
    format::FORMAT_EPOCH,
    join::group::NodeKind,
    key::ProgramKey,
    whir::WhirBits,
};
use serde::{Deserialize, Serialize};
use serde_json::Value;

use crate::{node::HostNode, provenance::sha256, PipelineResult};

use super::GuestImage;

pub(super) const CAP_ENV: &str = "BINARY_JOLT_NODE_CHUNK_CAP";
pub const MANIFEST_FILE: &str = "manifest.json";
pub const ELF_FILE: &str = "node.elf";
pub const TRAPS_FILE: &str = "traps.json";
pub const KEY_FILE: &str = "key.bin";
pub const BUILD_RECORD_FILE: &str = "build.json";

/// A prebuilt recursion node guest image and its serialized program key.
#[derive(Clone)]
pub struct PrebuiltGuest {
    pub image: GuestImage,
    pub key: Vec<u8>,
}

/// Recorded identity and file hashes for a prebuilt recursion node guest directory.
#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct NodeGuestManifest {
    pub format_epoch: u32,
    pub chunk_cap: u32,
    pub bin: String,
    pub features: Vec<String>,
    pub node_descriptor_digest: String,
    pub node_key_digest: String,
    pub elf_sha256: String,
    pub traps_sha256: String,
    pub key_sha256: String,
    pub build_record_sha256: String,
}

impl PrebuiltGuest {
    /// Load and authenticate a prebuilt node guest directory for `expected_chunk_cap`.
    pub fn load_dir(dir: &Path, expected_chunk_cap: u32) -> PipelineResult<Self> {
        let (guest, _) = Self::load_dir_with_manifest(dir, expected_chunk_cap)?;
        Ok(guest)
    }

    /// Load and authenticate a prebuilt node guest directory and return its manifest.
    pub fn load_dir_with_manifest(
        dir: &Path,
        expected_chunk_cap: u32,
    ) -> PipelineResult<(Self, NodeGuestManifest)> {
        check_cap_range(expected_chunk_cap)?;
        let manifest: NodeGuestManifest =
            serde_json::from_slice(&fs::read(dir.join(MANIFEST_FILE))?)?;
        if manifest.format_epoch != FORMAT_EPOCH {
            return Err("prebuilt node guest format_epoch does not match this verifier".into());
        }
        if manifest.chunk_cap != expected_chunk_cap {
            return Err(format!(
                "prebuilt node guest chunk_cap {} does not match requested chunk_cap {}",
                manifest.chunk_cap, expected_chunk_cap
            )
            .into());
        }
        if manifest.bin != "node-rv-verifier-guest"
            || !manifest
                .features
                .iter()
                .any(|feature| feature == "node-experimental")
        {
            return Err("prebuilt node guest manifest does not name the recursion node".into());
        }
        let node_row = rows::node()?;
        let expected_descriptor = hex::encode(node_row.digest().0);
        if manifest.node_descriptor_digest != expected_descriptor {
            return Err(
                "prebuilt node guest descriptor digest does not match this verifier".into(),
            );
        }

        let elf = read_checked(dir, ELF_FILE, &manifest.elf_sha256)?;
        let traps_bytes = read_checked(dir, TRAPS_FILE, &manifest.traps_sha256)?;
        let traps = String::from_utf8(traps_bytes)?;
        check_traps_json(&traps, &manifest.elf_sha256, false)?;
        let key = read_checked(dir, KEY_FILE, &manifest.key_sha256)?;
        let build_record_bytes =
            read_checked(dir, BUILD_RECORD_FILE, &manifest.build_record_sha256)?;
        let build_record: Value = serde_json::from_slice(&build_record_bytes)?;
        check_cap(&build_record, &elf, expected_chunk_cap)?;
        if extract_features(&build_record)? != manifest.features {
            return Err("prebuilt node guest features disagree with build record".into());
        }

        let admission = Admission::admit(DescriptorPolicy::release(), &node_row.encode())?;
        let parsed_key = ProgramKey::<WhirBits>::from_bytes_descriptor(
            &(),
            node_row.digest(),
            &key,
            &admission,
        )?;
        if hex::encode(parsed_key.digest()) != manifest.node_key_digest {
            return Err("prebuilt node guest key digest does not match manifest".into());
        }

        Ok((
            Self {
                image: GuestImage { elf, traps },
                key,
            },
            manifest,
        ))
    }

    /// Write a prebuilt node guest directory, including its key and verified manifest.
    pub fn write_dir(
        dir: &Path,
        image: &GuestImage,
        build_record: &[u8],
        chunk_cap: u32,
    ) -> PipelineResult<NodeGuestManifest> {
        check_cap_range(chunk_cap)?;
        let record: Value = serde_json::from_slice(build_record)?;
        check_cap(&record, &image.elf, chunk_cap)?;
        let elf_sha256 = sha256(&image.elf);
        check_traps_json(&image.traps, &elf_sha256, false)?;
        let features = extract_features(&record)?;

        let node_row = rows::node()?;
        let loaded = HostNode::load(image.clone(), NodeKind::Upper, node_row.clone(), None)?;
        let manifest = NodeGuestManifest {
            format_epoch: FORMAT_EPOCH,
            chunk_cap,
            bin: "node-rv-verifier-guest".to_owned(),
            features,
            node_descriptor_digest: hex::encode(node_row.digest().0),
            node_key_digest: hex::encode(loaded.digest),
            elf_sha256,
            traps_sha256: sha256(image.traps.as_bytes()),
            key_sha256: sha256(&loaded.key),
            build_record_sha256: sha256(build_record),
        };

        fs::create_dir_all(dir)?;
        fs::write(dir.join(ELF_FILE), &image.elf)?;
        fs::write(dir.join(TRAPS_FILE), image.traps.as_bytes())?;
        fs::write(dir.join(KEY_FILE), &loaded.key)?;
        fs::write(dir.join(BUILD_RECORD_FILE), build_record)?;
        let mut manifest_bytes = serde_json::to_vec_pretty(&manifest)?;
        manifest_bytes.push(b'\n');
        fs::write(dir.join(MANIFEST_FILE), manifest_bytes)?;

        let _ = Self::load_dir(dir, chunk_cap)?;
        Ok(manifest)
    }
}

fn check_cap_range(cap: u32) -> PipelineResult<()> {
    if !(2..=CONTINUATION_ADVICE_CHUNK_CAP).contains(&cap) {
        return Err(format!(
            "invalid node chunk_cap {cap}; expected 2..={CONTINUATION_ADVICE_CHUNK_CAP}"
        )
        .into());
    }
    Ok(())
}

fn read_checked(dir: &Path, name: &str, expected_sha256: &str) -> PipelineResult<Vec<u8>> {
    let bytes = fs::read(dir.join(name))?;
    if sha256(&bytes) != expected_sha256 {
        return Err(format!("prebuilt node guest file {name} does not match manifest hash").into());
    }
    Ok(bytes)
}

fn extract_features(record: &Value) -> PipelineResult<Vec<String>> {
    let features = record["features"]
        .as_array()
        .ok_or("build record is missing feature list")?;
    features
        .iter()
        .map(|feature| {
            feature
                .as_str()
                .map(str::to_owned)
                .ok_or_else(|| "build record feature is not a string".into())
        })
        .collect()
}

pub(super) fn check_cap(record: &Value, elf: &[u8], expected: u32) -> PipelineResult<()> {
    if record["inputs"][CAP_ENV]["value"]
        .as_str()
        .and_then(|value| value.parse().ok())
        != Some(expected)
        || record["bin"] != "node-rv-verifier-guest"
        || !record["features"].as_array().is_some_and(|features| {
            features
                .iter()
                .any(|feature| feature == "node-experimental")
        })
        || record["elf_sha256"] != sha256(elf)
    {
        return Err("Node build record does not match the requested chunk cap and guest".into());
    }
    Ok(())
}

pub(super) fn check_traps_json(
    traps: &str,
    expected_elf_sha256: &str,
    require_sites: bool,
) -> PipelineResult<()> {
    let manifest: Value = serde_json::from_str(traps)?;
    if manifest["elf_sha256"] != expected_elf_sha256
        || !manifest["sites"].as_array().is_some_and(|sites| {
            (!require_sites || !sites.is_empty())
                && sites.iter().all(|site| {
                    site["address"].is_u64()
                        && site["word"]
                            .as_str()
                            .and_then(|word| word.strip_prefix("0x"))
                            .is_some_and(|word| u32::from_str_radix(word, 16).is_ok())
                })
        })
    {
        return Err("invalid trap inventory for the recursion node guest".into());
    }
    Ok(())
}

#[cfg(test)]
#[expect(clippy::unwrap_used, reason = "prebuilt guest identity checks")]
mod tests {
    use super::*;
    use crate::node::tests::synthetic_image;
    use serde_json::json;
    use tempfile::TempDir;

    fn write_fixture_dir(cap: u32) -> (TempDir, NodeGuestManifest) {
        let dir = TempDir::new().unwrap();
        let image = synthetic_image(7, false);
        let record = serde_json::to_vec(&json!({
            "inputs": {(CAP_ENV): {"value": cap.to_string()}},
            "bin": "node-rv-verifier-guest",
            "features": ["node", "node-experimental"],
            "elf_sha256": sha256(&image.elf),
        }))
        .unwrap();
        let manifest = PrebuiltGuest::write_dir(dir.path(), &image, &record, cap).unwrap();
        (dir, manifest)
    }

    // keep: (e) prebuilt guest loading rejects tampered files, wrong hashes, and mismatched caps
    #[test]
    fn prebuilt_guest_dir_round_trips_and_rejects_tampering() {
        let (dir, manifest) = write_fixture_dir(256);
        let loaded = PrebuiltGuest::load_dir(dir.path(), 256).unwrap();
        let node = HostNode::load(
            loaded.image.clone(),
            NodeKind::Upper,
            rows::node().unwrap(),
            Some(&loaded.key),
        )
        .unwrap();
        assert_eq!(node.key, loaded.key);
        assert_eq!(hex::encode(node.digest), manifest.node_key_digest);

        assert!(PrebuiltGuest::load_dir(dir.path(), 128).is_err());

        for name in [ELF_FILE, TRAPS_FILE, KEY_FILE, BUILD_RECORD_FILE] {
            let (tampered, _) = write_fixture_dir(256);
            let path = tampered.path().join(name);
            let mut bytes = fs::read(&path).unwrap();
            bytes[0] ^= 1;
            fs::write(&path, bytes).unwrap();
            assert!(
                PrebuiltGuest::load_dir(tampered.path(), 256).is_err(),
                "must reject tampered {name}"
            );
        }

        let (tampered, mut bad_manifest) = write_fixture_dir(256);
        bad_manifest.node_key_digest = "00".repeat(32);
        fs::write(
            tampered.path().join(MANIFEST_FILE),
            serde_json::to_vec(&bad_manifest).unwrap(),
        )
        .unwrap();
        assert!(PrebuiltGuest::load_dir(tampered.path(), 256).is_err());
    }
}
