//! Verifies a commonware Simplex finalization certificate
//! (`pq_sig_guest::cw::simplex::finalization_certificate`) — the `2f+1` Ed25519 quorum over
//! the subject `(epoch, view, parent, payload)` under the `_FINALIZE` namespace — and writes
//! the 32-byte claim digest.
#![cfg_attr(all(target_arch = "riscv64", target_os = "none"), no_std, no_main)]

#[cfg(all(target_arch = "riscv64", target_os = "none"))]
#[path = "../runtime.rs"]
mod runtime;

#[cfg(all(target_arch = "riscv64", target_os = "none"))]
#[unsafe(no_mangle)]
extern "C" fn guest_main() -> ! {
    runtime::run::<{ 8 << 20 }>(pq_sig_guest::cw::simplex::finalization_certificate)
}

#[cfg(not(all(target_arch = "riscv64", target_os = "none")))]
fn main() {}
