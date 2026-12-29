//! The launch arguments of `cuda/device/registers.cu`, each `#[repr(C)]` as its C
//! struct, and the launchers behind them.

use std::ffi::c_void;

#[cfg(not(feature = "cuda"))]
use crate::device::ffi::ERROR_NO_DEVICE;
use crate::device::ffi::{Handle, Status};
#[cfg(feature = "cuda")]
use crate::device::telemetry;

/// Address coordinates a launch reads: six for a 64-register file.
pub(crate) const MAX_ADDRESS_BITS: usize = 6;
/// Cycle coordinates the terminal equality reads.
pub(crate) const MAX_CYCLE_BITS: usize = 32;

type In = *const c_void;
type Out = *mut c_void;

#[repr(C)]
pub(crate) struct DeltasArgs {
    pub(crate) operands: In,
    pub(crate) inc: In,
    pub(crate) initial: In,
    pub(crate) checkpoints: Out,
    pub(crate) chunks: u64,
    pub(crate) chunk_len: u64,
    pub(crate) bits: u32,
    pub(crate) reserved: u32,
}

#[repr(C)]
pub(crate) struct PrefixArgs {
    pub(crate) checkpoints: Out,
    pub(crate) chunks: u64,
    pub(crate) bits: u32,
    pub(crate) reserved: u32,
}

#[repr(C)]
pub(crate) struct ScanArgs {
    pub(crate) operands: In,
    pub(crate) inc: In,
    pub(crate) checkpoints: In,
    pub(crate) eq: In,
    pub(crate) coefficients: In,
    pub(crate) partials: Out,
    pub(crate) eq_c: Out,
    pub(crate) bound: [In; MAX_ADDRESS_BITS],
    pub(crate) chunks: u64,
    pub(crate) chunk_len: u64,
    pub(crate) hi_offset: u64,
    pub(crate) lo_bits: u32,
    pub(crate) bit: u32,
    pub(crate) bits: u32,
    pub(crate) mode: u32,
}

#[repr(C)]
pub(crate) struct AddressMessageArgs {
    pub(crate) partials: In,
    pub(crate) coefficient: In,
    pub(crate) out: Out,
    pub(crate) blocks: u64,
}

#[repr(C)]
pub(crate) struct PackedAddressMessageArgs {
    pub(crate) partials: In,
    pub(crate) state: Out,
    pub(crate) previous: In,
    pub(crate) coefficient: In,
    pub(crate) out: Out,
    pub(crate) blocks: u64,
    pub(crate) mode: u32,
    pub(crate) reserved: u32,
}

#[repr(C)]
pub(crate) struct DecodeArgs {
    pub(crate) operands: In,
    pub(crate) inc: In,
    pub(crate) checkpoints: In,
    pub(crate) coefficients: In,
    pub(crate) eq: In,
    pub(crate) partials: Out,
    pub(crate) out: [Out; 2],
    pub(crate) address: [In; MAX_ADDRESS_BITS],
    pub(crate) challenge: In,
    pub(crate) chunks: u64,
    pub(crate) chunk_len: u64,
    pub(crate) lo_offset: u64,
    pub(crate) hi_offset: u64,
    pub(crate) lo_bits: u32,
    pub(crate) cycle: u32,
    pub(crate) bits: u32,
    pub(crate) reserved: u32,
}

#[repr(C)]
pub(crate) struct RoundArgs {
    pub(crate) from: [In; 2],
    pub(crate) to: [Out; 2],
    pub(crate) eq: In,
    pub(crate) partials: Out,
    pub(crate) challenge: In,
    pub(crate) pairs: u64,
    pub(crate) lo_offset: u64,
    pub(crate) hi_offset: u64,
    pub(crate) lo_bits: u32,
    pub(crate) blocks: u32,
}

#[repr(C)]
pub(crate) struct CycleMessageArgs {
    pub(crate) partials: In,
    pub(crate) coefficient: In,
    pub(crate) tau: In,
    pub(crate) scalar: Out,
    pub(crate) out: Out,
    pub(crate) bound: In,
    pub(crate) blocks: u64,
    pub(crate) coordinate: u32,
    pub(crate) reset: u32,
}

#[repr(C)]
pub(crate) struct PointArgs {
    pub(crate) bound: [In; MAX_CYCLE_BITS],
    pub(crate) out: Out,
    pub(crate) hi_offset: u64,
    pub(crate) lo_bits: u32,
    pub(crate) hi_bits: u32,
}

#[repr(C)]
pub(crate) struct ClaimsArgs {
    pub(crate) operands: In,
    pub(crate) eq: In,
    pub(crate) partials: Out,
    pub(crate) address: [In; MAX_ADDRESS_BITS],
    pub(crate) cycles: u64,
    pub(crate) hi_offset: u64,
    pub(crate) lo_bits: u32,
    pub(crate) bits: u32,
    pub(crate) reserved: u32,
    pub(crate) blocks: u32,
}

/// The point lease after Claims, now storing all four register openings.
#[repr(transparent)]
#[derive(Clone, Copy)]
pub(crate) struct TerminalPacket(pub(crate) Out);

#[repr(C)]
pub(crate) struct FinishArgs {
    pub(crate) partials: In,
    pub(crate) value: In,
    pub(crate) out: Out,
    pub(crate) challenge: In,
    pub(crate) blocks: u64,
    pub(crate) packet: TerminalPacket,
    pub(crate) len: u32,
    pub(crate) reserved: u32,
}

#[repr(C)]
pub(crate) struct CopyArgs {
    pub(crate) packet: TerminalPacket,
    pub(crate) out: Out,
    pub(crate) first: u32,
    pub(crate) len: u32,
}

#[repr(C)]
pub(crate) struct ValueDecodeArgs {
    pub(crate) operands: In,
    pub(crate) inc: In,
    pub(crate) constants: In,
    pub(crate) lt: In,
    pub(crate) partials: Out,
    pub(crate) out: [Out; 3],
    pub(crate) bound: [In; 2],
    pub(crate) pairs: u64,
    pub(crate) lo_offset: u64,
    pub(crate) hi_offset: u64,
    pub(crate) lo_bits: u32,
    pub(crate) cycle: u32,
    pub(crate) bits: u32,
    pub(crate) blocks: u32,
}

#[repr(C)]
pub(crate) struct ValueRoundArgs {
    pub(crate) from: [In; 3],
    pub(crate) to: [Out; 3],
    pub(crate) constants: In,
    pub(crate) lt: In,
    pub(crate) partials: Out,
    pub(crate) challenge: In,
    pub(crate) pairs: u64,
    pub(crate) lo_offset: u64,
    pub(crate) hi_offset: u64,
    pub(crate) lo_bits: u32,
    pub(crate) blocks: u32,
}

#[repr(C)]
pub(crate) struct ValueMessageArgs {
    pub(crate) partials: In,
    pub(crate) coefficient: In,
    pub(crate) constants: In,
    pub(crate) point: In,
    pub(crate) less: Out,
    pub(crate) out: Out,
    pub(crate) bound: In,
    pub(crate) blocks: u64,
    pub(crate) coordinate: u32,
    pub(crate) reset: u32,
}

#[repr(C)]
pub(crate) struct ValueTerminalArgs {
    pub(crate) tables: [In; 3],
    pub(crate) out: Out,
    pub(crate) challenge: In,
    pub(crate) first: u32,
    pub(crate) len: u32,
}

#[repr(C)]
pub(crate) struct PairedDeltasArgs {
    pub(crate) operands: In,
    pub(crate) inc: In,
    pub(crate) directory: In,
    pub(crate) inc_hi: In,
    pub(crate) inc_map: In,
    pub(crate) initial: In,
    pub(crate) checkpoints: Out,
    pub(crate) chunks: u64,
    pub(crate) chunk_len: u64,
    pub(crate) bits: u32,
    pub(crate) live_gf: u32,
}

#[repr(C)]
pub(crate) struct PairedScanArgs {
    pub(crate) operands: In,
    pub(crate) inc: In,
    pub(crate) directory: In,
    pub(crate) inc_hi: In,
    pub(crate) inc_map: In,
    pub(crate) checkpoints: In,
    pub(crate) eq: In,
    pub(crate) coefficients: In,
    pub(crate) partials: Out,
    pub(crate) bound: [In; MAX_ADDRESS_BITS],
    pub(crate) chunks: u64,
    pub(crate) chunk_len: u64,
    pub(crate) hi_offset: u64,
    pub(crate) lo_bits: u32,
    pub(crate) bit: u32,
    pub(crate) bits: u32,
    pub(crate) live_gf: u32,
}

#[repr(C)]
pub(crate) struct PairedDecodeArgs {
    pub(crate) operands: In,
    pub(crate) inc: In,
    pub(crate) directory: In,
    pub(crate) inc_hi: In,
    pub(crate) inc_map: In,
    pub(crate) checkpoints: In,
    pub(crate) coefficients: In,
    pub(crate) eq: In,
    pub(crate) partials: Out,
    pub(crate) out: [Out; 4],
    pub(crate) address: [In; MAX_ADDRESS_BITS],
    pub(crate) bound: [In; 2],
    pub(crate) chunks: u64,
    pub(crate) chunk_len: u64,
    pub(crate) lo_offset: u64,
    pub(crate) hi_offset: u64,
    pub(crate) lo_bits: u32,
    pub(crate) cycle: u32,
    pub(crate) bits: u32,
    pub(crate) live_gf: u32,
}

#[repr(C)]
pub(crate) struct PairedRoundArgs {
    pub(crate) from: [In; 4],
    pub(crate) to: [Out; 4],
    pub(crate) eq: In,
    pub(crate) partials: Out,
    pub(crate) challenge: In,
    pub(crate) pairs: u64,
    pub(crate) lo_offset: u64,
    pub(crate) hi_offset: u64,
    pub(crate) lo_bits: u32,
    pub(crate) blocks: u32,
}

#[repr(C)]
pub(crate) struct PairedValueDecodeArgs {
    pub(crate) operands: In,
    pub(crate) inc: In,
    pub(crate) directory: In,
    pub(crate) inc_hi: In,
    pub(crate) inc_map: In,
    pub(crate) constants: In,
    pub(crate) lt: In,
    pub(crate) partials: Out,
    pub(crate) out: [Out; 5],
    pub(crate) bound: [In; 3],
    pub(crate) pairs: u64,
    pub(crate) lo_offset: u64,
    pub(crate) hi_offset: u64,
    pub(crate) lo_bits: u32,
    pub(crate) cycle: u32,
    pub(crate) bits: u32,
    pub(crate) blocks: u32,
    pub(crate) live_gf: u32,
    pub(crate) reserved: u32,
}

#[repr(C)]
pub(crate) struct PairedValueRoundArgs {
    pub(crate) from: [In; 5],
    pub(crate) to: [Out; 5],
    pub(crate) constants: In,
    pub(crate) lt: In,
    pub(crate) partials: Out,
    pub(crate) challenge: In,
    pub(crate) pairs: u64,
    pub(crate) lo_offset: u64,
    pub(crate) hi_offset: u64,
    pub(crate) lo_bits: u32,
    pub(crate) blocks: u32,
}

#[repr(C)]
pub(crate) struct PairedValueTerminalArgs {
    pub(crate) tables: [In; 5],
    pub(crate) packet: Out,
    pub(crate) out: Out,
    pub(crate) challenge: In,
    pub(crate) first: u32,
    pub(crate) len: u32,
}

const _: () = assert!(size_of::<DeltasArgs>() == 56);
const _: () = assert!(size_of::<PrefixArgs>() == 24);
const _: () = assert!(size_of::<ScanArgs>() == 144);
const _: () = assert!(size_of::<AddressMessageArgs>() == 32);
const _: () = assert!(size_of::<PackedAddressMessageArgs>() == 56);
const _: () = assert!(size_of::<DecodeArgs>() == 168);
const _: () = assert!(size_of::<RoundArgs>() == 88);
const _: () = assert!(size_of::<CycleMessageArgs>() == 64);
const _: () = assert!(size_of::<PointArgs>() == 280);
const _: () = assert!(size_of::<ClaimsArgs>() == 104);
const _: () = {
    assert!(size_of::<FinishArgs>() == 56);
    assert!(std::mem::offset_of!(FinishArgs, packet) == 40);
    assert!(std::mem::offset_of!(FinishArgs, len) == 48);
    assert!(size_of::<CopyArgs>() == 24);
    assert!(std::mem::offset_of!(CopyArgs, first) == 16);
};
const _: () = assert!(size_of::<ValueDecodeArgs>() == 120);
const _: () = assert!(size_of::<ValueRoundArgs>() == 112);
const _: () = assert!(size_of::<ValueMessageArgs>() == 72);
const _: () = assert!(size_of::<ValueTerminalArgs>() == 48);
const _: () = assert!(size_of::<PairedDeltasArgs>() == 80);
const _: () = assert!(size_of::<PairedScanArgs>() == 160);
const _: () = assert!(size_of::<PairedDecodeArgs>() == 216);
const _: () = assert!(size_of::<PairedRoundArgs>() == 120);
const _: () = assert!(size_of::<PairedValueDecodeArgs>() == 176);
const _: () = assert!(size_of::<PairedValueRoundArgs>() == 144);
const _: () = assert!(size_of::<PairedValueTerminalArgs>() == 72);

macro_rules! launch_seq {
    ($($call:expr),+ $(,)?) => {'seq: {
        $(
            let status = $call;
            if status != $crate::device::ffi::SUCCESS {
                break 'seq status;
            }
        )+
        $crate::device::ffi::SUCCESS
    }};
}
pub(super) use launch_seq;

macro_rules! launchers {
    ($($name:ident($args:ty);)*) => {
        #[cfg(feature = "cuda")]
        mod raw {
            use super::*;
            extern "C" {
                $(pub(super) fn $name(args: *const $args, stream: Handle) -> Status;)*
            }
        }
        $(
            #[cfg(feature = "cuda")]
            pub(super) unsafe fn $name(args: &$args, stream: Handle) -> Status {
                telemetry::called(stringify!($name));
                // SAFETY: forwarded from the caller; the launcher copies `args` by value.
                unsafe { raw::$name(args, stream) }
            }
            #[cfg(not(feature = "cuda"))]
            pub(super) unsafe fn $name(_: &$args, _: Handle) -> Status {
                ERROR_NO_DEVICE
            }
        )*
    };
}

launchers! {
    bjg_registers_deltas(DeltasArgs);
    bjg_registers_prefix(PrefixArgs);
    bjg_registers_scan(ScanArgs);
    bjg_registers_address_message(AddressMessageArgs);
    bjg_registers_packed_address_message(PackedAddressMessageArgs);
    bjg_registers_decode(DecodeArgs);
    bjg_registers_round(RoundArgs);
    bjg_registers_cycle_message(CycleMessageArgs);
    bjg_registers_point(PointArgs);
    bjg_registers_claims(ClaimsArgs);
    bjg_registers_finish(FinishArgs);
    bjg_registers_copy(CopyArgs);
    bjg_registers_value_decode(ValueDecodeArgs);
    bjg_registers_value_round(ValueRoundArgs);
    bjg_registers_value_message(ValueMessageArgs);
    bjg_registers_value_terminal(ValueTerminalArgs);
    bjg_registers_paired_deltas(PairedDeltasArgs);
    bjg_registers_paired_scan(PairedScanArgs);
    bjg_registers_paired_scan_packed(PairedScanArgs);
    bjg_registers_paired_decode(PairedDecodeArgs);
    bjg_registers_paired_round(PairedRoundArgs);
    bjg_registers_paired_cycle_message(CycleMessageArgs);
    bjg_registers_paired_claims(ClaimsArgs);
    bjg_registers_paired_finish(FinishArgs);
    bjg_registers_paired_copy(CopyArgs);
    bjg_registers_paired_value_decode(PairedValueDecodeArgs);
    bjg_registers_paired_value_round(PairedValueRoundArgs);
    bjg_registers_paired_value_terminal(PairedValueTerminalArgs);
}
