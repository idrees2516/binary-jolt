//! Verifies a QUASI qAttest under the paper's Construction 3, the 243-party ternary-tree profile (two parity bytes, d = 12) (pq_sig_guest::quasi::ternary::attest_ternary_243)
//! and writes the 32-byte claim digest.
#![cfg_attr(all(target_arch = "riscv64", target_os = "none"), no_std, no_main)]

#[cfg(all(target_arch = "riscv64", target_os = "none"))]
#[path = "../runtime.rs"]
mod runtime;

#[cfg(all(target_arch = "riscv64", target_os = "none"))]
#[unsafe(no_mangle)]
extern "C" fn guest_main() -> ! {
    runtime::run::<{ 8 << 20 }>(pq_sig_guest::quasi::ternary::attest_ternary_243)
}

#[cfg(not(all(target_arch = "riscv64", target_os = "none")))]
fn main() {}
