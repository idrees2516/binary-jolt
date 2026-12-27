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
