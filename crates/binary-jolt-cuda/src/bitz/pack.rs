//! Device packing for compact M and Xbigint record slabs.

pub(crate) mod m_records;
pub(crate) mod x_ingress;

use thiserror::Error;

use crate::device::ProofContext;

#[derive(Debug, Error, PartialEq, Eq)]
pub(crate) enum PackError {
    #[error("unsupported M class table")]
    Program,
    #[error("invalid device record pack geometry")]
    LaunchGeometry,
    #[cfg(feature = "cuda")]
    #[error("device record pack rejected inputs with flags {flags:#x}")]
    KernelFlags { flags: u32 },
}

/// Verifies every table belongs to `ctx`, every writable table is mutable,
/// and no writable `[addr, addr + bytes)` range overlaps any other writable or
/// read-only range.
pub(crate) fn check_disjoint_device_ranges(
    ctx: &ProofContext,
    readonly: &[(u64, usize, &ProofContext)],
    writable: &[(u64, usize, bool, &ProofContext)],
) -> Result<(), PackError> {
    let mut ro_ranges = Vec::with_capacity(readonly.len());
    for &(addr, bytes, table_ctx) in readonly {
        if !ctx.same_context(table_ctx) || addr == 0 {
            return Err(PackError::LaunchGeometry);
        }
        let end = addr
            .checked_add(bytes as u64)
            .ok_or(PackError::LaunchGeometry)?;
        if bytes > 0 {
            ro_ranges.push((addr, end));
        }
    }
    let mut rw_ranges = Vec::with_capacity(writable.len());
    for &(addr, bytes, is_read_only, table_ctx) in writable {
        if !ctx.same_context(table_ctx) || is_read_only || addr == 0 {
            return Err(PackError::LaunchGeometry);
        }
        let end = addr
            .checked_add(bytes as u64)
            .ok_or(PackError::LaunchGeometry)?;
        if bytes > 0 {
            for &(prev_start, prev_end) in &rw_ranges {
                if addr < prev_end && prev_start < end {
                    return Err(PackError::LaunchGeometry);
                }
            }
            for &(ro_start, ro_end) in &ro_ranges {
                if addr < ro_end && ro_start < end {
                    return Err(PackError::LaunchGeometry);
                }
            }
            rw_ranges.push((addr, end));
        }
    }
    Ok(())
}
