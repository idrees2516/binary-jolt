//! The device encoding of `F128`: sixteen little-endian bytes per element, the
//! low limb (polynomial coefficients 0–63) in bytes 0–7 and the high limb
//! (coefficients 64–127) in bytes 8–15. `cuda/f128.cuh`'s `F128 {lo, hi}` has
//! this layout. Elements cross only through these functions: no Rust layout cast
//! of `F128` and no integer ring map (`Field::from_u128` keeps only parity).

use jolt_field::F128;

/// The two limbs of `value`, low first.
pub fn limbs(value: F128) -> [u64; 2] {
    let raw = value.to_raw();
    [raw as u64, (raw >> 64) as u64]
}

/// The element whose low and high limbs are `limbs`.
pub fn from_limbs(limbs: [u64; 2]) -> F128 {
    F128::from_raw(u128::from(limbs[0]) | (u128::from(limbs[1]) << 64))
}
