//! Capability checks before the session starts device work.

use binary_jolt_arith::Configuration;
use binary_jolt_kernels::router::inner_recipe::InnerFoldRecipe;

use crate::error::CapabilityMiss;
use binary_jolt_verifier::admission::{descriptor::rows, DescriptorPolicy};
use binary_jolt_verifier::chains::Chains;
use binary_jolt_verifier::commitment::BitsCommitmentScheme;
use binary_jolt_verifier::statement::{CheckedInputs, FamilyDescriptor};

/// Production mask-63 configuration (`Configuration::ALL_ON.with(Addon::Xbigint)`).
pub const RELEASE_CONFIGURATION: Configuration = Configuration::ALL_ON.with(Addon::Xbigint);

use binary_jolt_arith::Addon;

const MAX_STRICT_LOG_T: usize = 26;
const MIN_STRICT_LOG_BYTECODE: usize = 1;
const MAX_STRICT_LOG_BYTECODE: usize = 22;
const MIN_STRICT_LOG_RAM: usize = 5;
const MAX_STRICT_LOG_RAM: usize = 26;

/// Configuration capability for the strict release mask-63 device route.
pub fn strict_release_configuration_capability(
    configuration: Configuration,
) -> Result<(), CapabilityMiss> {
    if configuration != RELEASE_CONFIGURATION
        || !InnerFoldRecipe::supports_configuration(configuration)
    {
        return Err(CapabilityMiss::Configuration { configuration });
    }
    Ok(())
}

/// Statement capability for a complete strict release plan. Validates the mask-63
/// configuration, device dimension ceilings (including rejecting RAM 27-28),
/// optional `DescriptorPolicy::release()` + committed `scoped_eth_block_for` row,
/// and shared-tick / bigint / port consistency.
pub fn strict_release_proof_capability<S: BitsCommitmentScheme>(
    checked: &CheckedInputs<'_, S>,
    chains: Chains<'_>,
    require_release_policy: bool,
) -> Result<(), CapabilityMiss> {
    let layout = checked.layout();
    let configuration = layout.configuration();
    strict_release_configuration_capability(configuration)?;
    if checked.log_T() > MAX_STRICT_LOG_T
        || !(MIN_STRICT_LOG_BYTECODE..=MAX_STRICT_LOG_BYTECODE).contains(&layout.log_K_bytecode())
        || !(MIN_STRICT_LOG_RAM..=MAX_STRICT_LOG_RAM).contains(&layout.log_K_ram())
        || !layout.lowest_address().is_multiple_of(8)
    {
        return Err(CapabilityMiss::Configuration { configuration });
    }
    let preprocessing = checked.preprocessing();
    if require_release_policy {
        if *preprocessing.admission().policy() != DescriptorPolicy::release()
            || preprocessing.key().is_none()
        {
            return Err(CapabilityMiss::Configuration { configuration });
        }
        let expected =
            rows::scoped_eth_block_for(RELEASE_CONFIGURATION, preprocessing.hash_suite())
                .map_err(|_| CapabilityMiss::Configuration { configuration })?;
        let registered = preprocessing
            .registration()
            .map_err(|_| CapabilityMiss::Configuration { configuration })?;
        if registered != Some(&expected) {
            return Err(CapabilityMiss::Configuration { configuration });
        }
    }
    let families = checked.families();
    if chains.has_shared_ticks()
        && !(configuration.xkeccak() && (configuration.m() || configuration.xbigint()))
    {
        return Err(CapabilityMiss::SharedChainTicks { configuration });
    }
    if families.has_bigint_records()
        && (!configuration.xbigint() || checked.bigint_plan().is_none())
    {
        return Err(CapabilityMiss::Configuration { configuration });
    }
    if checked.ports_present() && !(configuration.port_calls() || configuration.zicclsm()) {
        return Err(CapabilityMiss::Configuration { configuration });
    }
    Ok(())
}

/// Compute capabilities with qualified Blackwell support: B200 (`sm_100`),
/// RTX 5090 / PRO 6000 (`sm_120`), and GB10 (`sm_121`).
pub const fn is_qualified_blackwell(major: u32, minor: u32) -> bool {
    matches!((major, minor), (10, 0) | (12, 0 | 1))
}

/// Compute capabilities with a compiled kernel image or forward-compatible PTX
/// emitted by `build.rs`: Ada (`8.9`) and Blackwell (`10.x`, `12.x`).
pub(crate) const fn supports_compiled_target(major: u32, minor: u32) -> bool {
    matches!((major, minor), (8, 9) | (10 | 12, _))
}

/// Checks replay and plans without host-prepared product rows. Even a
/// reserved binary family needs a product provider before device setup.
pub fn virtual_operand_capability(families: &FamilyDescriptor) -> Result<(), CapabilityMiss> {
    let configuration = families.layout().configuration();
    if !families.binary().is_empty() {
        return Err(CapabilityMiss::Configuration { configuration });
    }
    Ok(())
}

#[cfg(test)]
#[expect(clippy::unwrap_used, reason = "a failed fixture fails the test")]
mod tests {
    use super::CapabilityMiss;
    use binary_jolt_arith::{Addon, Configuration};

    // keep: (a) Only occupied virtual operands block strict device setup.
    #[test]
    fn virtual_operand_gate_follows_occupied_families() {
        use binary_jolt_arith::{FamilyKind, Layout};
        use binary_jolt_verifier::{key::FamilyEntry, statement::FamilyDescriptor};

        let configuration = Configuration::RV64I
            .with(Addon::Xgf128)
            .with(Addon::Zbc)
            .with(Addon::Zicclsm);
        let layout = Layout::new_with_configuration(8, 12, 0, configuration).unwrap();
        let entries = FamilyEntry::of(configuration);
        let check = |occupied: &[FamilyKind]| {
            let exponents: Vec<_> = FamilyEntry::exponent_entries(&entries)
                .map(|entry| u8::from(occupied.iter().any(|kind| kind.code() == entry.kind)))
                .collect();
            let families = FamilyDescriptor::new(&layout, 12, &entries, &exponents).unwrap();
            super::virtual_operand_capability(&families)
        };
        assert_eq!(check(&[]), Ok(()));
        for kind in [FamilyKind::GfMultiply, FamilyKind::CarrylessMultiply] {
            assert_eq!(
                check(&[kind]),
                Err(CapabilityMiss::Configuration { configuration })
            );
        }
        for kind in [FamilyKind::StraddleLoad, FamilyKind::StraddleStore] {
            assert_eq!(check(&[kind]), Ok(()));
            assert_eq!(
                check(&[kind, FamilyKind::GfMultiply]),
                Err(CapabilityMiss::Configuration { configuration })
            );
        }
    }

    // keep: (a) qualified Blackwell allowlist accepts B200, RTX 5090/PRO 6000, and GB10 only.
    #[test]
    fn blackwell_allowlist_and_compiled_targets() {
        for (major, minor) in [(10, 0), (12, 0), (12, 1)] {
            assert!(super::is_qualified_blackwell(major, minor));
            assert!(super::supports_compiled_target(major, minor));
        }
        for (major, minor) in [(8, 9), (9, 0), (10, 1), (12, 2)] {
            assert!(!super::is_qualified_blackwell(major, minor));
        }
        assert!(super::supports_compiled_target(8, 9));
        assert!(!super::supports_compiled_target(9, 0));
    }
}
