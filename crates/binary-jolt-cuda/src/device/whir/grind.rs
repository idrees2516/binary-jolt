//! Device grinds from a prepared Keccak predicate in the "WHIR open" region's
//! grind part.

use std::ops::Range;

use binary_jolt_pcs::opening_search::GrindSite;
use binary_jolt_transcript::PreparedPow;

use super::{
    backend, geometry, refuse, run, ArenaLaunch, Failure, FoldedWhirError, Stream, WhirArena,
};
use crate::device::launch::{blocks_for, THREADS};

/// The grid cap of a grinding search: enough 256-thread blocks to fill every SM.
pub(super) const GRIND_BLOCKS: u32 = 1024;
/// Nonces per lane per claim of a production search.
pub(super) const GRIND_BATCH: u32 = 8;
/// Lanes sharing a claim in `cuda/whir/grind.cu`.
const GRIND_WARP_THREADS: u64 = 32;

pub(super) fn grind_cursor_bound(range: Range<u64>, blocks: u32, batch: u32) -> u64 {
    let span = u64::from(batch) * GRIND_WARP_THREADS;
    let warps = u64::from(blocks) * (THREADS / GRIND_WARP_THREADS);
    // The partial final claim advances by a full span. Each warp can make
    // one more claim before observing exhaustion.
    range.start + (range.end - range.start).next_multiple_of(span) + warps * span
}

/// The Keccak-f lanes of a prepared grind predicate (`cuda/whir/grind.cuh`).
pub(super) const GRIND_INPUT_WORDS: usize = 25;
/// Control words of a grind: the claim cursor, the least hit and the check count.
pub(super) const GRIND_CONTROL_WORDS: usize = 3;
/// The rate lanes the nonce may overwrite.
const GRIND_RATE_LANES: usize = 17;
/// The most difficulty bits the grind kernel's mask admits.
const GRIND_MAX_BITS: u32 = 25;

pub(crate) const GRIND_FIELDS: usize = (GRIND_INPUT_WORDS + GRIND_CONTROL_WORDS).div_ceil(2);

/// Grinds `site` from the prepared Keccak lanes in the "WHIR open" region's
/// grind part: one launch finds the least passing nonce in
/// `[0, bits.nonce_bound())`, and a 24-byte readback returns the control words.
pub(super) fn grind_on(
    stream: &Stream,
    arena: &WhirArena,
    site: GrindSite,
    snapshot: &PreparedPow,
) -> Result<Option<u32>, Failure> {
    let bits = u32::from(site.bits.get());
    let nonce_word = snapshot.nonce_word_index();
    if bits == 0 || bits > GRIND_MAX_BITS || nonce_word >= GRIND_RATE_LANES {
        return refuse(FoldedWhirError::Geometry);
    }
    let end = site.bits.nonce_bound();
    let (predicate, control) = (
        arena.open_grind.offset,
        arena.open_grind.offset + GRIND_INPUT_WORDS as u64 * 8,
    );
    // Size the grid to expected work (`2 * 2^bits`) rather than the `128 * 2^bits`
    // exhaustion bound so medium-difficulty grinds avoid multi-wave launch overhead;
    // the search domain `bound = end` remains complete.
    let blocks = blocks_for(1_u64 << (bits + 1))
        .map_err(geometry)?
        .min(GRIND_BLOCKS);
    let launch = ArenaLaunch::Grind {
        predicate,
        control,
        bound: end,
        mask: (1 << bits) - 1,
        nonce_word: u32::try_from(nonce_word).map_err(geometry)?,
        blocks,
    };
    arena.admit(&[launch]).map_err(backend)?;
    let mut input = [0; GRIND_INPUT_WORDS + GRIND_CONTROL_WORDS];
    let (lanes, initial) = input.split_at_mut(GRIND_INPUT_WORDS);
    lanes.copy_from_slice(snapshot.lanes());
    initial.copy_from_slice(&[0, end, 0]);
    stream.upload(predicate, &input).map_err(backend)?;
    run(stream, &[launch])?;
    let mut reply = [0; GRIND_CONTROL_WORDS];
    stream.download(control, &mut reply).map_err(backend)?;
    let nonce = grind_reply(end, blocks, reply).map_err(backend)?;
    // `end <= 2^32`, so a hit below it fits.
    nonce.map(u32::try_from).transpose().map_err(geometry)
}

/// The least nonce of a grind over `[0, end)` from its control words, after the
/// consistency checks of `GrindPlan::validate_reply` (`src/whir/launch.rs`):
/// every nonce below the hit, or the whole range on a miss, was checked, and
/// the claim cursor stayed within what the grid's warps can claim.
pub(super) fn grind_reply(
    end: u64,
    blocks: u32,
    [cursor, minimum, checks]: [u64; GRIND_CONTROL_WORDS],
) -> Result<Option<u64>, FoldedWhirError> {
    let cursor_bound = grind_cursor_bound(0..end, blocks, GRIND_BATCH);
    if minimum > end
        || checks > end
        || cursor > cursor_bound
        || cursor < minimum
        || (minimum == end && checks != end)
        || (minimum < end && checks <= minimum)
    {
        return Err(FoldedWhirError::GrindReply);
    }
    Ok((minimum < end).then_some(minimum))
}
