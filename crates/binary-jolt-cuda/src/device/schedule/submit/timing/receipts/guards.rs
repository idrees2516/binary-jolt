//! Shared timing guard formulas, unrounded.
//!
//! Each helper returns the current unrounded forecast alongside any independent
//! historical or displayed guards that must be evaluated on the same exclusive
//! interval without double-charging wall time.

use super::Guard;

const BANDWIDTH_B_PER_MS: f64 = 1.79e9;

/// Historical 32 MiB checkpoint validation forecast (`w(32 MiB) = 0.064930063... ms`).
pub const C_VALIDATE_HISTORICAL_BYTES: u64 = 32 << 20;
/// Historical RAM25 Middle foreground base before replacing `w(32 MiB)` with actual validation.
pub const RAM25_MIDDLE_FOREGROUND_BASE_MS: f64 = 13.183_697;

fn c_validate_ms(bytes: u64) -> f64 {
    // 4 kernel slots (0.004) + 1 compute submit (0.010) + 0.020 integer allowance = 0.034 ms.
    1.65 * (bytes as f64) / BANDWIDTH_B_PER_MS + 0.034
}

/// Computes `cuda.c.validate` logical bytes (`592*t + summary_write + summary_read + other`),
/// its unrounded forecast, and the independent historical 32 MiB guard.
pub fn c_validate_guards(
    checkpoints: u64,
    summary_write_bytes: u64,
    summary_read_bytes: u64,
    other_bytes: u64,
) -> Option<(u64, f64, [Guard; 1])> {
    let base = 592u64.checked_mul(checkpoints)?;
    let bytes = base
        .checked_add(summary_write_bytes)?
        .checked_add(summary_read_bytes)?
        .checked_add(other_bytes)?;
    let current = c_validate_ms(bytes);
    let historical = Guard::from_forecast(
        "c.validate.historical_32mib",
        c_validate_ms(C_VALIDATE_HISTORICAL_BYTES),
    );
    Some((bytes, current, [historical]))
}

/// Replaces the historical validation forecast inside RAM25 Middle foreground
/// while retaining the historical foreground guard on the same interval.
pub fn ram25_middle_foreground_guards(validate_predicted_ms: f64) -> (f64, [Guard; 1]) {
    let old = c_validate_ms(C_VALIDATE_HISTORICAL_BYTES);
    let current = RAM25_MIDDLE_FOREGROUND_BASE_MS - old + validate_predicted_ms;
    let historical = Guard::from_forecast(
        "c.ram25_middle_foreground.historical",
        RAM25_MIDDLE_FOREGROUND_BASE_MS,
    );
    (current, [historical])
}
