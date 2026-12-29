//! Launch records shared with `cuda/keccak_gkr/kernels.cuh`, and the driver seam that runs
//! them on a CUDA device or on the host reference build.

use super::KeccakGkrError;
use crate::device::keccak::Groups;
use crate::device::DeviceTable;
use jolt_field::F128;

/// A device address in the driver's address space.
pub(super) type Address = u64;

#[repr(C)]
#[derive(Clone, Copy, Debug)]
pub(super) struct Extent {
    pub words: Address,
    pub groups: Groups,
    pub depth: u32,
    pub segments: u32,
}

#[repr(C)]
#[derive(Clone, Copy, Debug)]
pub(super) struct WitnessLaunch {
    pub extent: Extent,
    pub counts: [u64; 2],
    pub point: Address,
    pub outputs: Address,
    pub low: u32,
}

impl WitnessLaunch {
    pub(super) fn new(extent: Extent, counts: [usize; 2]) -> Self {
        Self {
            extent,
            counts: counts.map(|n| n as u64),
            point: 0,
            outputs: 0,
            low: 0,
        }
    }
}

#[repr(C)]
#[derive(Clone, Copy, Debug)]
pub(super) struct WalkLaunch {
    pub extent: Extent,
    pub from: u32,
    pub to: u32,
}

/// Concatenated tables `eq(point[k..len])` for `k` in `first..=last`.
#[repr(C)]
#[derive(Clone, Copy, Debug)]
pub(super) struct EqLaunch {
    pub point: Address,
    pub out: Address,
    pub len: u32,
    pub first: u32,
    pub last: u32,
    pub opening_stride: u32,
    pub groups: Groups,
}

#[repr(C)]
#[derive(Clone, Copy, Debug)]
pub(super) struct MiddleLaunch {
    pub extent: Extent,
    pub point: Address,
    pub eq_high: Address,
    pub out: Address,
}

#[repr(C)]
#[derive(Clone, Copy, Debug)]
pub(super) struct ProductsLaunch {
    pub extent: Extent,
    pub embed: Address,
    pub weights: Address,
    pub point: Address,
    pub eq_high: Address,
    pub out: Address,
    pub ones: u32,
    pub pad: u32,
}

#[repr(C)]
#[derive(Clone, Copy, Debug)]
pub(super) struct SkipLaunch {
    pub extent: Extent,
    pub embed: Address,
    pub weights: Address,
    pub powers: Address,
    pub eq_group: Address,
    pub out: Address,
    pub ones: u32,
    pub pad: u32,
}

#[repr(C)]
#[derive(Clone, Copy, Debug)]
pub(super) struct BuildLaunch {
    pub extent: Extent,
    pub nibbles: Address,
    pub weights: Address,
    pub constants: Address,
    pub eq_high: Address,
    pub rows: Address,
    pub sums: Address,
}

#[repr(C)]
#[derive(Clone, Copy, Debug)]
pub(super) struct FoldLaunch {
    pub src: Address,
    pub dst: Address,
    pub weights: Address,
    pub constants: Address,
    pub eq: Address,
    pub sums: Address,
    pub rho_lo: u64,
    pub rho_hi: u64,
    pub source: Groups,
    pub target: Groups,
    pub src_rows: u32,
    pub with_round: u32,
}

#[repr(C)]
#[derive(Clone, Copy, Debug)]
pub(super) struct InputsLaunch {
    pub extent: Extent,
    pub point: Address,
    pub eq_high: Address,
    pub out: Address,
}

pub(crate) const SHARED_MAX_ROUNDS: usize = 48;
pub(crate) const SHARED_MAX_Y_VARS: usize = 32;
pub(crate) const SHARED_MAX_BITZ: usize = 37;
pub(crate) const SHARED_RECEIPT_BYTES: usize = 5152;
pub(crate) const SHARED_RECEIPT_CHALLENGES_OFFSET: u64 = 4240;
pub(crate) const SHARED_RECEIPT_SELECTOR_OFFSET: u64 = 5120;

#[repr(C)]
#[derive(Clone, Copy, Debug)]
pub(crate) struct SharedTickPlan {
    pub duplex_lanes: [u64; 25],
    pub absorb_pos: u32,
    pub squeeze_pos: u32,
    pub bitz_rounds: u32,
    pub keccak_y_vars: u32,
    pub keccak_rounds: u32,
    pub child_bits: u32,
    pub child_bound: u64,
    pub bitz_global: Address,
    pub bitz_slots: Address,
    pub bitz_fault: Address,
    pub keccak_point: Address,
    pub keccak_weights: Address,
    pub keccak_out: Address,
    pub keccak_sums: Address,
    pub keccak_nibbles: Address,
    pub keccak_endpoint_row: Address,
    pub claims: [[u64; 2]; 2],
    pub coeffs: [[u64; 2]; 2],
    pub kappa: [u64; 2],
    pub mu: [[u64; 2]; 16],
    pub bitz_point: [[u64; 2]; SHARED_MAX_BITZ],
    pub round_bits: [u32; SHARED_MAX_ROUNDS],
    pub round_bounds: [u64; SHARED_MAX_ROUNDS],
}

const _: () = assert!(size_of::<SharedTickPlan>() == 1808);

pub(crate) struct SharedTickReceipt {
    pub status: u32,
    pub bitz_fault: u32,
    pub child_nonce: u64,
    pub round_nonces: [u64; SHARED_MAX_ROUNDS],
    pub round_msgs: [[F128; 5]; SHARED_MAX_ROUNDS],
    pub challenges: [F128; SHARED_MAX_ROUNDS],
    pub children: [F128; 4],
    pub terminals: [F128; 3],
    pub selector: [F128; 2],
}

impl SharedTickReceipt {
    pub(crate) fn decode(bytes: &[u8]) -> Result<Self, KeccakGkrError> {
        if bytes.len() != SHARED_RECEIPT_BYTES {
            return Err(KeccakGkrError::Length {
                what: "shared tick receipt bytes",
                expected: SHARED_RECEIPT_BYTES,
                actual: bytes.len(),
            });
        }
        fn take_u32(cursor: &mut &[u8]) -> Result<u32, KeccakGkrError> {
            let (head, rest) = cursor
                .split_at_checked(4)
                .ok_or(KeccakGkrError::Order("shared tick receipt"))?;
            *cursor = rest;
            let array: [u8; 4] = head
                .try_into()
                .map_err(|_| KeccakGkrError::Order("shared tick receipt"))?;
            Ok(u32::from_le_bytes(array))
        }
        fn take_u64(cursor: &mut &[u8]) -> Result<u64, KeccakGkrError> {
            let (head, rest) = cursor
                .split_at_checked(8)
                .ok_or(KeccakGkrError::Order("shared tick receipt"))?;
            *cursor = rest;
            let array: [u8; 8] = head
                .try_into()
                .map_err(|_| KeccakGkrError::Order("shared tick receipt"))?;
            Ok(u64::from_le_bytes(array))
        }
        fn take_f128(cursor: &mut &[u8]) -> Result<F128, KeccakGkrError> {
            let (head, rest) = cursor
                .split_at_checked(16)
                .ok_or(KeccakGkrError::Order("shared tick receipt"))?;
            *cursor = rest;
            let array: [u8; 16] = head
                .try_into()
                .map_err(|_| KeccakGkrError::Order("shared tick receipt"))?;
            Ok(F128::from_raw(u128::from_le_bytes(array)))
        }
        let mut cursor = bytes;
        let status = take_u32(&mut cursor)?;
        let bitz_fault = take_u32(&mut cursor)?;
        let child_nonce = take_u64(&mut cursor)?;
        let mut round_nonces = [0u64; SHARED_MAX_ROUNDS];
        for slot in &mut round_nonces {
            *slot = take_u64(&mut cursor)?;
        }
        let mut round_msgs = [[F128::default(); 5]; SHARED_MAX_ROUNDS];
        for row in &mut round_msgs {
            for slot in row {
                *slot = take_f128(&mut cursor)?;
            }
        }
        let mut challenges = [F128::default(); SHARED_MAX_ROUNDS];
        for slot in &mut challenges {
            *slot = take_f128(&mut cursor)?;
        }
        let mut children = [F128::default(); 4];
        for slot in &mut children {
            *slot = take_f128(&mut cursor)?;
        }
        let mut terminals = [F128::default(); 3];
        for slot in &mut terminals {
            *slot = take_f128(&mut cursor)?;
        }
        let mut selector = [F128::default(); 2];
        for slot in &mut selector {
            *slot = take_f128(&mut cursor)?;
        }
        if !cursor.is_empty() {
            return Err(KeccakGkrError::Order("shared tick receipt"));
        }
        Ok(Self {
            status,
            bitz_fault,
            child_nonce,
            round_nonces,
            round_msgs,
            challenges,
            children,
            terminals,
            selector,
        })
    }
}

/// One kernel launch. Every address lies in an allocation of the driver that runs it.
#[derive(Clone, Copy, Debug)]
pub(super) enum Launch {
    Witness(WitnessLaunch),
    Walk(WalkLaunch),
    Eq(EqLaunch),
    Middle(MiddleLaunch),
    Products(ProductsLaunch),
    Skip(SkipLaunch),
    Build(BuildLaunch),
    Fold(FoldLaunch),
    Inputs(InputsLaunch),
}

/// Stream-ordered device memory and kernels. Downloads and `synchronize` wait for all
/// earlier work. A successful `Launch::Walk` also waits for the in-place write to finish.
/// Uploads may return before their copy lands, and the caller may release the
/// source slice as soon as `upload` returns. The driver owns every allocation until a free of
/// it succeeds, and frees the rest when it drops.
pub(super) trait Driver: Send {
    fn arena(&self) -> Option<&DeviceTable<u8>> {
        None
    }
    fn alloc(&mut self, bytes: usize) -> Result<Address, KeccakGkrError>;
    #[cfg(test)]
    fn free(&mut self, address: Address) -> Result<(), KeccakGkrError>;
    fn upload(&mut self, dst: Address, bytes: &[u8]) -> Result<(), KeccakGkrError>;
    fn download(&mut self, src: Address, out: &mut [u8]) -> Result<(), KeccakGkrError>;
    fn zero(&mut self, dst: Address, bytes: usize) -> Result<(), KeccakGkrError>;
    fn launch(&mut self, launch: &Launch) -> Result<(), KeccakGkrError>;
    fn synchronize(&mut self) -> Result<(), KeccakGkrError>;
    fn shared_tick_init(
        &mut self,
        _state: Address,
        _plan: &SharedTickPlan,
    ) -> Result<(), KeccakGkrError> {
        Err(KeccakGkrError::Order("shared_tick_init"))
    }
    fn shared_tick_nibbles(&mut self, _state: Address) -> Result<(), KeccakGkrError> {
        Err(KeccakGkrError::Order("shared_tick_nibbles"))
    }
    fn shared_tick_fold(
        &mut self,
        _launch: &FoldLaunch,
        _rho_dev: Address,
    ) -> Result<(), KeccakGkrError> {
        Err(KeccakGkrError::Order("shared_tick_fold"))
    }
    fn shared_tick_step(&mut self, _state: Address, _round: u32) -> Result<(), KeccakGkrError> {
        Err(KeccakGkrError::Order("shared_tick_step"))
    }
    fn shared_tick_finish(&mut self, _state: Address) -> Result<(), KeccakGkrError> {
        Err(KeccakGkrError::Order("shared_tick_finish"))
    }
}
