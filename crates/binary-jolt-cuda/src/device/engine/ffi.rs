//! Core C FFI table and ABI structs for `cuda/engine/{common.cuh,eq.cu,round.cu}`.
//!
//! Every C-layout struct carries compile-time size and offset assertions matching
//! its `static_assert` in `cuda/engine/{common.cuh,eq.cu,round.cu}`. Device table
//! payload layouts ([`EngineCommand`], [`MemberState`], [`BatchState`], [`TailMember`])
//! compile unconditionally so arena planning ([`super::CoreStorage`]) works without
//! the `cuda` feature; launch argument structs and `extern "C"` entries stay under `cuda`.

use std::mem::{align_of, offset_of, size_of};

use super::decl::{MAX_DEGREE, WIRE_SLOTS};
use crate::device::DeviceCopy;

pub const MAX_POINT_BITS: usize = 32;
pub const MAX_TAIL_ROUNDS: usize = 12;
pub(crate) const ABSENT: u32 = u32::MAX;

/// Schedule command matching `bje::Command` in `cuda/engine/common.cuh`.
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct EngineCommand {
    pub(crate) tag: u32,
    pub(crate) a: u32,
    pub(crate) b: u32,
    pub(crate) out: u32,
    pub(crate) limit: u64,
    pub(crate) words: [u64; 4],
}

const _: () = assert!(size_of::<EngineCommand>() == 56);
const _: () = assert!(align_of::<EngineCommand>() == 8);
const _: () =
    assert!(offset_of!(EngineCommand, limit) == 16 && offset_of!(EngineCommand, words) == 24);
// SAFETY: four u32 fields followed by five u64 fields; zero implicit padding.
unsafe impl DeviceCopy for EngineCommand {}

#[repr(C)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct RawF128 {
    pub(crate) lo: u64,
    pub(crate) hi: u64,
}
const _: () = assert!(size_of::<RawF128>() == 16);

#[repr(C)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct MemberState {
    pub(crate) scalar: RawF128,
    pub(crate) claim: RawF128,
    pub(crate) prev_poly: [RawF128; MAX_DEGREE + 1],
    pub(crate) weight: RawF128,
    pub(crate) initial_claim: RawF128,
    pub(crate) coeff_slot: u32,
    pub(crate) offset: u32,
    pub(crate) end: u32,
    pub(crate) prev_degree: u32,
    pub(crate) gruen_start: u32,
    pub(crate) flags: u32,
    pub(crate) pad0: u32,
    pub(crate) pad1: u32,
}
const _: () = assert!(size_of::<MemberState>() == 192);
const _: () = assert!(offset_of!(MemberState, coeff_slot) == 160);
// SAFETY: ten RawF128 fields followed by eight u32 fields; zero implicit padding.
unsafe impl DeviceCopy for MemberState {}

#[repr(C)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct SpongeState {
    pub(crate) lanes: [u64; 25],
    pub(crate) absorb_pos: u32,
    pub(crate) squeeze_pos: u32,
}
const _: () = assert!(size_of::<SpongeState>() == 208);

#[repr(C)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct BatchState {
    pub(crate) sponge: SpongeState,
    pub(crate) wire: [RawF128; WIRE_SLOTS],
    pub(crate) members: u64,
    pub(crate) member_count: u32,
    pub(crate) batch_round: u32,
    pub(crate) sponge_initialized: u32,
    pub(crate) arrival_counter: u32,
    pub(crate) reserved: u64,
}
const _: () = assert!(size_of::<BatchState>() == 368);
const _: () = assert!(
    offset_of!(BatchState, wire) == 208
        && offset_of!(BatchState, members) == 336
        && offset_of!(BatchState, arrival_counter) == 356
);
// SAFETY: fixed-size arrays and u64/u32 scalars with zero implicit padding.
unsafe impl DeviceCopy for BatchState {}

#[repr(C)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct TailMember {
    pub(crate) bank_a: [u64; 3],
    pub(crate) bank_b: [u64; 3],
    pub(crate) tau: u64,
    pub(crate) eq: u64,
    pub(crate) terminal_extra: u64,
    pub(crate) lo_offsets: [u64; MAX_TAIL_ROUNDS],
    pub(crate) hi_offsets: [u64; MAX_TAIL_ROUNDS],
    pub(crate) lo_bits: [u32; MAX_TAIL_ROUNDS],
    pub(crate) pairs: u32,
    pub(crate) cols: u32,
    pub(crate) summand: u32,
    pub(crate) active_in_a: u32,
    pub(crate) local_step: u32,
    pub(crate) active_log_t: u32,
    pub(crate) terminal_out_slot: u32,
    pub(crate) terminal_lanes: u32,
    pub(crate) terminal_first_col: u32,
    pub(crate) needs_entry_bind: u32,
    pub(crate) flags: u32,
    pub(crate) terminal_challenge_slot: u32,
}
const _: () = assert!(size_of::<TailMember>() == 360);
const _: () =
    assert!(offset_of!(TailMember, lo_bits) == 264 && offset_of!(TailMember, pairs) == 312);
// SAFETY: fixed-size u64/u32 arrays and scalars with zero implicit padding.
unsafe impl DeviceCopy for TailMember {}

#[cfg(feature = "cuda")]
mod launch {
    use std::ffi::c_void;
    use std::mem::size_of;

    use super::{BatchState, EngineCommand, TailMember, ABSENT, MAX_POINT_BITS, MAX_TAIL_ROUNDS};

    const _: () = assert!(size_of::<*const c_void>() == 8);

    pub(crate) const SINK_GRUEN_CUBIC: u32 = 0;
    pub(crate) const SINK_DEG2_DIRECT: u32 = 1;
    pub(crate) const SINK_DIRECT_POLY: u32 = 2;

    pub(crate) const SINK_RESET_WIRE: u32 = 1 << 0;
    pub(crate) const SINK_FINISH_ROUND: u32 = 1 << 1;
    pub(crate) const SINK_AT_ONE: u32 = 1 << 2;
    pub(crate) const SINK_GRUEN_FIRST: u32 = 1 << 3;
    pub(crate) const SINK_CLAIM_KNOWN: u32 = 1 << 4;

    pub(crate) const MEMBER_CLAIM_KNOWN: u32 = 1 << 1;

    pub(crate) const FUSED_WRITE_OUT: u32 = 1 << 0;
    pub(crate) const FUSED_ZERO_HIGH: u32 = 1 << 1;

    pub(crate) const TAIL_PRESENT: u32 = 1 << 0;
    pub(crate) const TAIL_STARTS_GRUEN: u32 = 1 << 1;

    pub(crate) const ACTION_OPS: u32 = 0;
    pub(crate) const ACTION_DIRECT_SINK: u32 = 1;
    pub(crate) const ACTION_WRITE_CLAIM: u32 = 2;
    pub(crate) const ACTION_COPY_OUTPUT: u32 = 3;

    impl TailMember {
        /// Returns an inactive member descriptor with zeroed device addresses and [`ABSENT`] slots.
        pub(crate) fn empty() -> Self {
            Self {
                terminal_out_slot: ABSENT,
                terminal_challenge_slot: ABSENT,
                ..Self::default()
            }
        }
    }

    /// Checked C-ABI round sink descriptor matching `bje::RoundSink` in `cuda/engine/common.cuh`.
    /// Fields are crate-private so callers can only obtain a validated sink through [`super::super::BatchSession`].
    #[repr(C)]
    #[derive(Clone, Copy, Debug)]
    pub struct RoundSink {
        pub(crate) ops: *const c_void,
        pub(crate) data: *mut c_void,
        pub(crate) state: *mut BatchState,
        pub(crate) partials: *mut c_void,
        pub(crate) tau: *const c_void,
        pub(crate) member_idx: u32,
        pub(crate) local_round: u32,
        pub(crate) batch_round: u32,
        pub(crate) joint_degree: u32,
        pub(crate) member_degree: u32,
        pub(crate) prev_challenge_slot: u32,
        pub(crate) op_begin: u32,
        pub(crate) op_end: u32,
        pub(crate) mode: u32,
        pub(crate) flags: u32,
        pub(crate) blocks: u32,
        pub(crate) reserved: u32,
    }
    const _: () = assert!(size_of::<RoundSink>() == 88);

    #[repr(C)]
    #[derive(Clone, Copy, Debug)]
    pub(crate) struct EqJob {
        pub(crate) coords: *const c_void,
        pub(crate) out: *mut c_void,
        pub(crate) ranges: *const c_void,
        pub(crate) gamma: *const c_void,
        pub(crate) pw_out: *mut c_void,
        pub(crate) bits: u32,
        pub(crate) lo_bits: u32,
        pub(crate) mode: u32,
        pub(crate) indirect: u32,
        pub(crate) range_count: u32,
        pub(crate) reserved: u32,
        pub(crate) draw_slots: [u32; MAX_POINT_BITS],
    }
    const _: () = assert!(size_of::<EqJob>() == 192);

    #[repr(C)]
    #[derive(Clone, Copy, Debug)]
    pub(crate) struct FusedRoundArgs {
        pub(crate) from: [*const c_void; 3],
        pub(crate) to: [*mut c_void; 3],
        pub(crate) eq: *const c_void,
        pub(crate) lo_offset: u64,
        pub(crate) hi_offset: u64,
        pub(crate) pairs: u64,
        pub(crate) lo_bits: u32,
        pub(crate) summand: u32,
        pub(crate) challenge_slot: u32,
        pub(crate) flags: u32,
        pub(crate) sink: RoundSink,
    }
    const _: () = assert!(size_of::<FusedRoundArgs>() == 184);

    #[repr(C)]
    #[derive(Clone, Copy, Debug)]
    pub(crate) struct TailArgs {
        pub(crate) ops: *const c_void,
        pub(crate) data: *mut c_void,
        pub(crate) state: *mut BatchState,
        pub(crate) members: *mut TailMember,
        pub(crate) round_op_begin: [u32; MAX_TAIL_ROUNDS],
        pub(crate) round_op_end: [u32; MAX_TAIL_ROUNDS],
        pub(crate) round_joint_degree: [u32; MAX_TAIL_ROUNDS],
        pub(crate) round_prev_challenge: [u32; MAX_TAIL_ROUNDS],
        pub(crate) start_batch_round: u32,
        pub(crate) num_tail_rounds: u32,
        pub(crate) post_op_begin: u32,
        pub(crate) post_op_end: u32,
    }
    const _: () = assert!(size_of::<TailArgs>() == 240);

    #[repr(C)]
    #[derive(Clone, Copy, Debug)]
    pub(crate) struct ScheduleOpsArgs {
        pub(crate) ops: *const c_void,
        pub(crate) data: *mut c_void,
        pub(crate) state: *mut BatchState,
        pub(crate) src: *const c_void,
        pub(crate) direct_sink: RoundSink,
        pub(crate) op_begin: u32,
        pub(crate) op_end: u32,
        pub(crate) native_width: u32,
        pub(crate) action: u32,
        pub(crate) aux: u32,
        pub(crate) reserved: u32,
    }
    const _: () = assert!(size_of::<ScheduleOpsArgs>() == 144);

    pub(crate) mod ops {
        use std::ffi::c_void;

        use super::{BatchState, EngineCommand, EqJob, FusedRoundArgs, ScheduleOpsArgs, TailArgs};
        use crate::device::{Handle, Status};

        extern "C" {
            pub(crate) fn bje_eq_build(job: *const EqJob, stream: Handle) -> Status;
            pub(crate) fn bje_round_fused(args: *const FusedRoundArgs, stream: Handle) -> Status;
            pub(crate) fn bje_tail_run(args: *const TailArgs, stream: Handle) -> Status;
            pub(crate) fn bje_schedule_ops(args: *const ScheduleOpsArgs, stream: Handle) -> Status;
            pub(crate) fn bje_schedule_grind(
                ops: *const EngineCommand,
                index: u32,
                data: *mut c_void,
                state: *mut BatchState,
                scratch: *mut c_void,
                sms: u32,
                bits: u32,
                stream: Handle,
            ) -> Status;
        }
    }
}

#[cfg(feature = "cuda")]
pub use launch::RoundSink;
#[cfg(feature = "cuda")]
pub(crate) use launch::{
    ops, EqJob, FusedRoundArgs, ScheduleOpsArgs, TailArgs, ACTION_COPY_OUTPUT, ACTION_DIRECT_SINK,
    ACTION_OPS, ACTION_WRITE_CLAIM, FUSED_WRITE_OUT, FUSED_ZERO_HIGH, MEMBER_CLAIM_KNOWN,
    SINK_AT_ONE, SINK_CLAIM_KNOWN, SINK_DEG2_DIRECT, SINK_DIRECT_POLY, SINK_FINISH_ROUND,
    SINK_GRUEN_CUBIC, SINK_GRUEN_FIRST, SINK_RESET_WIRE, TAIL_PRESENT, TAIL_STARTS_GRUEN,
};
