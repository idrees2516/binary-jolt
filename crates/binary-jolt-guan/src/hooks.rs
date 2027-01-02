//! The fold hooks: where the caller's real per-fold proofs ride.
//!
//! The Guan compiler's receipts are the reference algebra — Blake3
//! cascades pinning every fold's inputs and outputs. The real compiler
//! composes the caller's per-step proofs instead, and the fold is where
//! they ride: a [`FoldHook`] observes every performed fold with the
//! scheduler's event and the reference receipt, so the lane that owns
//! real folding proofs (the Virtual Spartan lane's) attaches them here.
//!
//! The hook is host-side material by the crate's discipline: it never
//! serializes into any artifact, the driver holds it behind the same
//! wall as the pending prover configuration, and the reference receipts
//! stand in for the real proofs until that lane lands on this
//! scheduler.

use crate::pcd::FoldReceipt;
use crate::scheduler::MergeEvent;

/// A per-fold observer: called once for every fold the driver performs,
/// with the fold's scheduler event and the reference receipt.
///
/// The hook must be [`Debug`] — the driver that holds it is — and it
/// must stay cheap relative to the fold itself: the hook rides the
/// driver's hot path.
pub trait FoldHook: std::fmt::Debug {
    /// Observe one performed fold: the consumed segments and the parent
    /// in `event`, the emitted `receipt` pinning the fold's claims.
    fn on_fold(&mut self, event: &MergeEvent, receipt: &FoldReceipt);

    /// The counting view of the hook, when the hook is the counting one
    /// — downcast support without `Any` in the public surface.
    fn as_counting(&self) -> Option<&CountingHook> {
        None
    }

    /// The number of collected proof blobs when the hook is the
    /// proof-carrying one — the counting view generalized to the generic
    /// hook, without `Any` in the public surface.
    fn proof_count(&self) -> Option<usize> {
        None
    }
}

/// A counting hook: counts the folds and tallies the parent heights —
/// the harness for the hook discipline's own tests and the retention
/// measurements.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct CountingHook {
    /// The folds observed.
    pub folds: u64,
    /// The highest parent height observed.
    pub tallest: u32,
}

impl FoldHook for CountingHook {
    fn on_fold(&mut self, event: &MergeEvent, _receipt: &FoldReceipt) {
        self.folds += 1;
        if event.parent.height > self.tallest {
            self.tallest = event.parent.height;
        }
    }

    fn as_counting(&self) -> Option<&CountingHook> {
        Some(self)
    }
}

#[cfg(test)]
mod tests {
    #![expect(clippy::unwrap_used, reason = "a test fails by panicking")]

    use super::CountingHook;
    use crate::canary_from_seed;
    use crate::scheduler::MergePolicy;
    use crate::{DeterministicIvc, SeededDigestSource, DIGEST_BYTES};

    #[test]
    fn the_hook_sees_every_fold() {
        let source = SeededDigestSource::new([0x41; DIGEST_BYTES]);
        let mut chain = DeterministicIvc::new(b"hook-domain", source.seed(), canary_from_seed(7))
            .with_hook(Box::new(CountingHook::default()));
        for _ in 0..64 {
            let _ = chain.push(&source).unwrap();
        }
        // 64 pushes: 63 folds, the tallest parent at height 6.
        let hook = chain.take_hook().unwrap();
        let counting = hook.as_counting().unwrap();
        assert_eq!(counting.folds, 63);
        assert_eq!(counting.tallest, 6);
    }

    #[test]
    fn the_hook_rides_the_deferred_policy_too() {
        let source = SeededDigestSource::new([0x42; DIGEST_BYTES]);
        let mut chain = DeterministicIvc::new(b"hook-domain", source.seed(), canary_from_seed(7))
            .with_policy(MergePolicy::Deferred { max_open: 4 })
            .with_hook(Box::new(CountingHook::default()));
        for _ in 0..64 {
            let _ = chain.push(&source).unwrap();
        }
        // 64 pushes under the cap-4 deferred policy: 60 folds, the
        // frontier holding four segments.
        let hook = chain.take_hook().unwrap();
        let counting = hook.as_counting().unwrap();
        assert_eq!(counting.folds, 60);
        assert_eq!(chain.frontier().len(), 4);
    }
}

/// The fold hook that carries the caller's real per-fold proofs: the
/// `attach` closure returns each fold's proof blob — the lane's own
/// proof over the folded union, the aggregate walk re-proving the
/// members the fold merges — and the hook collects them host-side.
///
/// The discipline is the crate's: the collected proofs never serialize
/// into any artifact, the driver holds the hook behind the same wall as
/// the pending prover configuration, and the reference receipts stand
/// beside the real proofs, not in place of them.
pub struct ProofFoldHook<F>
where
    F: FnMut(&MergeEvent, &FoldReceipt) -> Vec<u8>,
{
    attach: F,
    proofs: Vec<Vec<u8>>,
}

impl<F> ProofFoldHook<F>
where
    F: FnMut(&MergeEvent, &FoldReceipt) -> Vec<u8>,
{
    /// The hook whose `attach` produces each fold's proof blob.
    pub fn new(attach: F) -> Self {
        Self {
            attach,
            proofs: Vec::new(),
        }
    }

    /// The collected fold proofs, in fold order — the lane's real
    /// per-fold material, host-side only.
    pub fn proofs(&self) -> &[Vec<u8>] {
        &self.proofs
    }
}

impl<F> std::fmt::Debug for ProofFoldHook<F>
where
    F: FnMut(&MergeEvent, &FoldReceipt) -> Vec<u8>,
{
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        // The closure is not `Debug`; the collected proofs are the state
        // the driver's own `Debug` surfaces.
        f.debug_struct("ProofFoldHook")
            .field("proofs", &self.proofs)
            .finish_non_exhaustive()
    }
}

impl<F> FoldHook for ProofFoldHook<F>
where
    F: FnMut(&MergeEvent, &FoldReceipt) -> Vec<u8>,
{
    fn on_fold(&mut self, event: &MergeEvent, receipt: &FoldReceipt) {
        let proof = (self.attach)(event, receipt);
        self.proofs.push(proof);
    }

    fn proof_count(&self) -> Option<usize> {
        Some(self.proofs.len())
    }
}

#[cfg(test)]
mod proof_hook_tests {
    #![expect(clippy::unwrap_used, reason = "a test fails by panicking")]

    use std::sync::{Arc, Mutex};

    use super::ProofFoldHook;
    use crate::canary_from_seed;
    use crate::SeededDigestSource;

    #[test]
    fn the_hook_collects_one_real_blob_per_fold() {
        let collected: Arc<Mutex<Vec<Vec<u8>>>> = Arc::new(Mutex::new(Vec::new()));
        let sink = Arc::clone(&collected);
        let source = SeededDigestSource::new([0x43; 32]);
        let mut chain = crate::DeterministicIvc::new(
            b"proof-hook-domain",
            source.seed(),
            canary_from_seed(7),
        )
        .with_hook(Box::new(ProofFoldHook::new(move |event, receipt| {
            // The lane's proof-of-the-union stand-in: deterministic bytes
            // carrying the fold's own segment span and the receipt's
            // height — real per-fold proof material rides exactly this
            // seam.
            let mut blob = b"proof-of:".to_vec();
            blob.extend_from_slice(&event.parent.start.to_le_bytes());
            blob.extend_from_slice(&event.parent.end.to_le_bytes());
            blob.extend_from_slice(&receipt.height.to_le_bytes());
            sink.lock().unwrap().push(blob.clone());
            blob
        })));
        for _ in 0..64 {
            let _ = chain.push(&source).unwrap();
        }
        let hook = chain.take_hook().unwrap();
        // 64 pushes fold 63 times; every fold carries its proof blob.
        assert_eq!(hook.proof_count(), Some(63));
        let blobs = collected.lock().unwrap();
        assert_eq!(blobs.len(), 63);
        assert!(blobs.iter().all(|blob| blob.starts_with(b"proof-of:")));
    }
}
