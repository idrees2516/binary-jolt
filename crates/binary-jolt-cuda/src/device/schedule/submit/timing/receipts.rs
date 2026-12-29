//! Running device memory peaks captured during an audited run.

/// Running device memory peaks captured during an audited run.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VramSummary {
    pub baseline_used_bytes: u64,
    pub peak_live_arena_bytes: u64,
    pub max_used_bytes: u64,
    pub max_out_of_arena_bytes: u64,
    pub vram_samples: u64,
}
