//! Verifies a QUASI qAttest under the striped 70-party profile (`pq_sig_guest::quasi::attest_striped_70`)
//! and writes the 32-byte claim digest.
#![cfg_attr(all(target_arch = "riscv64", target_os = "none"), no_std, no_main)]

#[cfg(all(target_arch = "riscv64", target_os = "none"))]
#[path = "../runtime.rs"]
mod runtime;

#[cfg(all(target_arch = "riscv64", target_os = "none"))]
#[unsafe(no_mangle)]
extern "C" fn guest_main() -> ! {
    runtime::run::<{ 8 << 20 }>(pq_sig_guest::quasi::attest_striped_70)
}

#[cfg(not(all(target_arch = "riscv64", target_os = "none")))]
fn main() {}
