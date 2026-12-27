/// Logical P1 compact records or a bounded range of packed raw words. A compact
/// view reads wide bigint classes from `p[3]`, or from `p[0]` when `p[3]` is zero.
#[derive(Clone, Copy, Debug, Default)]
#[repr(C)]
pub(crate) struct BitzBitViewArgs {
    pub p: [u64; 4],
    pub rectangles: u64,
    pub bit_offset: u64,
    pub compact: u64,
}
