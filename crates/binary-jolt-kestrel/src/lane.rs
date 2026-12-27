//! The host-class policy seam: the release-default machinery that already
//! selects parameter sets per codeword envelope, extended one level up —
//! the same policy machinery selects hash versus lattice per host class.
//!
//! Our shipped policy is the working-set tiering of the WHIR succinctness
//! upgrade: `working_set_id(t)` picks the trace set by the padded trace
//! exponent (the codeword envelope), and `working_set_id_streamed(t)` the
//! streamed-host policy for hosts that stream more than 8 GiB codewords.
//! The flat-lattice lane dissolves that envelope: O(1)-memory committing
//! from a seed has no codeword to size, no 8 GiB frontier to refuse cells
//! at — so the natural extension of the same machinery is the **class**
//! level: the release default picks the commitment lane by what the host
//! is, not by how big the envelope runs.
//!
//! The release default this module states:
//!
//! - **Working-set hosts** — the class our four-vCPU InstaBox cells measured
//!   — stay on the **hash lane**: our 1.2 ms verification tier is the
//!   shipped advantage, and the deep dive's posture is a portfolio decision,
//!   not a correctness fix.
//! - **Streamed hosts** — hosts that stream more than 8 GiB codewords, the
//!   policy our release default already manages — stay on the **hash lane**
//!   with the streamed tiering, for the same reason.
//! - **Lattice-class hosts** — hosts provisioned for the flat lane's memory
//!   profile, where the O(√M) verification wall is acceptable and the
//!   sub-60-KiB proof and sub-GiB memory tiers matter — select the
//!   **lattice lane**, and the codeword envelope policy is irrelevant
//!   beneath them: no envelope exists to tier.
//!
//! The lane selection is advisory policy beside the descriptor admission —
//! it changes no wire bytes — the same way the working-set tier is: the
//! caller's policy, the release default's recommendation.

/// The host classes the release default manages.
///
/// The first two are the classes the codeword-envelope policy already
/// distinguishes; the third is the class the flat-lattice lane adds.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum HostClass {
    /// Hosts whose working set holds the codeword envelope: the tier our
    /// four-vCPU sandbox cells measured — 1–2 GiB at the r6-t1 tier.
    WorkingSet,
    /// Hosts that stream more than 8 GiB codewords: the streamed-host policy
    /// our release default already manages, r6-t1 running to t = 24 with a
    /// 32 GiB level-0 codeword and r5-t1 beyond it.
    Streamed,
    /// Hosts provisioned for the flat-lattice lane's memory profile:
    /// O(1)-memory committing from a seed, 0.66–1.30 GiB at the paper's
    /// scales, with the O(√M) verification wall accepted.
    LatticeProvisioned,
}

impl HostClass {
    /// The class's name, for the scorecards and the policy reports.
    #[must_use]
    pub const fn name(self) -> &'static str {
        match self {
            Self::WorkingSet => "working-set",
            Self::Streamed => "streamed",
            Self::LatticeProvisioned => "lattice-provisioned",
        }
    }

    /// Whether the class's lane carries a codeword envelope to tier: only
    /// the hash lane does — the flat lane's O(1)-memory committing from a
    /// seed has no envelope, which is exactly the 8 GiB frontier's
    /// dissolution.
    #[must_use]
    pub const fn has_codeword_envelope(self) -> bool {
        matches!(self, Self::WorkingSet | Self::Streamed)
    }
}

/// The commitment backend the release default selects for a host class.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CommitmentLane {
    /// Our hash stack: the WHIR commitment with its Merkle authentication —
    /// the 1.2–1.34 ms verification tier, the shipped advantage.
    Hash,
    /// The KestrelF2-class flat-lattice backend of [`crate::flat`]: the
    /// sub-60-KiB proof and sub-GiB memory tiers under standard
    /// unstructured MSIS, with the O(√M) verification wall.
    Lattice,
}

impl CommitmentLane {
    /// The lane's name.
    #[must_use]
    pub const fn name(self) -> &'static str {
        match self {
            Self::Hash => "hash",
            Self::Lattice => "lattice",
        }
    }

    /// The lane's security basis, for the policy reports.
    #[must_use]
    pub const fn security_basis(self) -> &'static str {
        match self {
            Self::Hash => "2^-128 ledger, conjectured Johnson",
            Self::Lattice => "Module-SIS, standard unstructured",
        }
    }
}

/// The release default: the lane the policy machinery selects per host
/// class — the working-set/streamed classes keep the hash lane's
/// verification tier, the lattice-provisioned class takes the flat lane.
///
/// This is the same machinery, one level up: the working-set policy that
/// picks the parameter set per codeword envelope stays in force on the hash
/// lane, and beneath the lattice lane there is no envelope to pick for.
#[must_use]
pub const fn release_lane(class: HostClass) -> CommitmentLane {
    match class {
        HostClass::WorkingSet | HostClass::Streamed => CommitmentLane::Hash,
        HostClass::LatticeProvisioned => CommitmentLane::Lattice,
    }
}

/// The whole policy table, for the scorecards and the reports.
#[must_use]
pub const fn release_table() -> [(HostClass, CommitmentLane); 3] {
    [
        (HostClass::WorkingSet, release_lane(HostClass::WorkingSet)),
        (HostClass::Streamed, release_lane(HostClass::Streamed)),
        (
            HostClass::LatticeProvisioned,
            release_lane(HostClass::LatticeProvisioned),
        ),
    ]
}

/// The lattice lane's folding profile per host class: the layer count the
/// release default recommends when the lattice lane runs the k-layer
/// protocol — the paper's 64-bit regime at `k = 3` for the class that
/// provisioned for the lane, zero elsewhere (the hash lane does not
/// fold through the lattice seam at all).
///
/// The profile is the policy the deep dive's Table 5 release-default
/// machinery extends one level up again: the same class tiering that picks
/// hash versus lattice also picks how deep the denominator-reset folding
/// runs on the lane it selected.
#[must_use]
pub const fn folding_layers(class: HostClass) -> usize {
    match class {
        HostClass::WorkingSet | HostClass::Streamed => 0,
        HostClass::LatticeProvisioned => crate::folding::MAX_LAYERS,
    }
}

#[cfg(test)]
mod tests {
    use super::{folding_layers, release_lane, release_table, CommitmentLane, HostClass};

    // keep: (a) the release default keeps the hash lane on the codeword classes
    #[test]
    fn hash_classes_keep_the_hash_lane() {
        assert_eq!(release_lane(HostClass::WorkingSet), CommitmentLane::Hash);
        assert_eq!(release_lane(HostClass::Streamed), CommitmentLane::Hash);
        // The codeword-envelope policy stays relevant on those classes.
        assert!(HostClass::WorkingSet.has_codeword_envelope());
        assert!(HostClass::Streamed.has_codeword_envelope());
    }

    // keep: (b) the lattice class takes the lattice lane and no envelope
    #[test]
    fn lattice_class_takes_the_flat_lane() {
        assert_eq!(
            release_lane(HostClass::LatticeProvisioned),
            CommitmentLane::Lattice
        );
        // The envelope dissolves: the 8 GiB frontier has no cells to refuse.
        assert!(!HostClass::LatticeProvisioned.has_codeword_envelope());
    }

    // keep: (c) the table is total and named
    #[test]
    fn the_table_is_total() {
        let table = release_table();
        assert_eq!(table.len(), 3);
        for (class, lane) in table {
            assert_eq!(lane, release_lane(class));
            assert!(!class.name().is_empty());
            assert!(!lane.name().is_empty());
            assert!(!lane.security_basis().is_empty());
        }
    }

    // keep: (d) the folding profile: the lattice class folds the paper's
    // regime, the hash classes do not fold the lattice seam at all
    #[test]
    fn the_folding_profile_follows_the_lane() {
        assert_eq!(folding_layers(HostClass::LatticeProvisioned), 3);
        assert_eq!(folding_layers(HostClass::WorkingSet), 0);
        assert_eq!(folding_layers(HostClass::Streamed), 0);
    }
}
