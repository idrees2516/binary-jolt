use super::{
    Refusal, Shape, Storage, BITZ_FRONT, COMMIT, EXPAND, MEMORY_BYTECODE, MEMORY_READ,
    MEMORY_VALUE, OPEN, OUTER, REDUCE_CYCLES, ROUTER_CYCLES, ROUTER_SLOTS,
};
use crate::device::expand::ExpandLayout;
use crate::device::plan::{align_up, ArenaPlan, Region, ALIGN};
use crate::device::whir::{
    AUX_CODEWORD, AUX_GROUPS, AUX_OPEN, AUX_TREE, COMMIT_SAMPLES, STATIC_CODEWORD, STATIC_GROUPS,
    STATIC_OPEN, STATIC_ROWS, STATIC_TREE,
};

/// RTX 5090 capacity after a margin for the CUDA context and kernel images.
pub const DEVICE_BYTES: u64 = 31 << 30;

/// Headroom the device fit check reserves outside the packed arena and paired external overhead.
pub const ARENA_RESERVE_BYTES: u64 = 256 << 20;

fn arena_budget(overhead: u64) -> Result<u64, Refusal> {
    let ceiling = DEVICE_BYTES - ARENA_RESERVE_BYTES;
    ceiling.checked_sub(overhead).ok_or(Refusal::Exceeds {
        peak: overhead,
        capacity: ceiling,
    })
}

/// Estimated compact checkpoint and tape bytes per eight cycles (168 MiB at
/// log T 26). The first-read census will replace this coefficient.
const CHECKPOINT_TAPE_BYTES_PER_EIGHT_CYCLES: u64 = 21;

/// Family record width estimate in bytes.
pub(super) const RECORD_BYTES: u64 = 128;

/// Estimated expanded trace bytes per cycle when a shape has not declared
/// expansion: eight words and the bytecode index.
const EXPANDED_BYTES_PER_CYCLE: u64 = 8 * 8 + 4;

/// Places the shape's live regions and admits the exact size that the device
/// will allocate. The census and batch lanes refine each estimated region.
pub fn fits(shape: &Shape) -> Result<ArenaPlan, Refusal> {
    if shape.whir.is_some() {
        return place(shape, OPEN).or_else(|_| place(shape, COMMIT));
    }
    place(shape, COMMIT)
}

pub(crate) fn fits_regenerating(shape: &Shape) -> Result<ArenaPlan, Refusal> {
    place(shape, COMMIT)
}

fn place(shape: &Shape, codeword_last: u32) -> Result<ArenaPlan, Refusal> {
    if matches!(shape.storage, Storage::Oracles) {
        let plan = shape
            .tables
            .finish(Vec::new(), 16 * 1024 * 1024, [0; 3])
            .map_err(|_| Refusal::Overflow)?;
        return check_size(plan, shape);
    }
    if shape.committed_sheets == 0 {
        return Err(Refusal::NoSheets);
    }
    let sheets = u64::from(shape.committed_sheets);
    let trace = 1_u64.checked_shl(shape.log_t).ok_or(Refusal::Overflow)?;
    let scaled = |bytes: u64| trace.checked_mul(bytes).ok_or(Refusal::Overflow);
    let estimate = |declared, bytes| if declared { Ok(0) } else { scaled(bytes) };
    let all_sheets = |bytes: u64| scaled(bytes)?.checked_mul(sheets).ok_or(Refusal::Overflow);
    let rows = all_sheets(32)?;
    let whir = shape.whir.map_or(Ok([0; 4]), |whir| {
        let committed = u32::try_from(whir.log_rows)
            .ok()
            .and_then(|log_rows| 1_u64.checked_shl(log_rows));
        if committed != Some(trace.checked_mul(sheets).ok_or(Refusal::Overflow)?) {
            return Err(Refusal::CommitRows);
        }
        Ok([whir.codeword, whir.tree, whir.open, whir.open_region])
    })?;
    let [codeword, tree, open_leaves, open_region] = whir;
    let open_region = if shape.whir.is_some() {
        open_region
    } else {
        scaled(79)?
    };
    let commit_samples = shape.whir.map_or(0, |whir| whir.commit_samples);
    let records = shape
        .family_domain_exponents
        .iter()
        .copied()
        .chain(
            shape
                .integer_record_estimate
                .filter(|_| !shape.holds_record_rows()),
        )
        .try_fold(0_u64, |sum, exponent| {
            1_u64
                .checked_shl(exponent)
                .and_then(|domain| domain.checked_mul(RECORD_BYTES))
                .and_then(|bytes| sum.checked_add(bytes))
        })
        .ok_or(Refusal::Overflow)?;
    let compact = align_up(
        scaled(CHECKPOINT_TAPE_BYTES_PER_EIGHT_CYCLES)?
            .div_ceil(8)
            .max(ALIGN),
    )
    .ok_or(Refusal::Overflow)?;
    let upload_bytes = usize::try_from(compact)
        .map_err(|_| Refusal::Overflow)?
        .max(shape.expand.as_ref().map_or(0, ExpandLayout::upload_bytes));
    let expanded = shape.expand.is_some();
    let memory_trace = shape.memory_trace.is_some();
    let ram_addresses = estimate(memory_trace, 16)?;
    let compact_estimate = if expanded { 0 } else { compact };
    let continuation = !shape.continuation_cuts.is_empty();
    let memory_read = shape.memory.declared_read() || continuation;
    let memory_value = shape.memory.declared_value() || continuation;
    let memory_bytecode = shape.memory.declared_bytecode() || continuation;
    let ram_image_estimate = estimate(memory_read, 4)?;

    let trace_samples = if codeword_last == OPEN {
        commit_samples
    } else {
        0
    };
    let aux_samples = shape
        .auxiliary_extents()
        .map_or(0, |aux| aux.commit_samples);
    let samples_bytes = trace_samples.max(aux_samples);
    let (samples_first, samples_last) = match (trace_samples != 0, aux_samples != 0) {
        (true, true) => (COMMIT, BITZ_FRONT),
        (false, true) => (BITZ_FRONT, BITZ_FRONT),
        _ => (COMMIT, COMMIT),
    };

    // The RAM estimates assume K_ram = T/2, the reference block's shape.
    // Batch rows exclude the cross-batch tables listed separately.
    let statics = shape.whir.and_then(|trace| trace.statics);
    let reservations = [
        ("committed rows", rows, EXPAND, OPEN, false),
        ("family records", records, EXPAND, OPEN, true),
        (
            "checkpoint and value tape A",
            compact_estimate,
            EXPAND,
            OPEN,
            true,
        ),
        (
            "checkpoint and value tape B",
            compact_estimate,
            EXPAND,
            OPEN,
            true,
        ),
        ("initial RAM image", ram_image_estimate, EXPAND, OPEN, true),
        ("final RAM image", ram_image_estimate, EXPAND, OPEN, true),
        (
            "memory trace",
            estimate(expanded && memory_trace, 10)?,
            EXPAND,
            REDUCE_CYCLES,
            true,
        ),
        (
            "bytecode groups",
            estimate(expanded && memory_bytecode, 4)?,
            EXPAND,
            REDUCE_CYCLES,
            true,
        ),
        ("level-0 Merkle tree", tree, COMMIT, OPEN, false),
        (
            "WHIR commit codeword",
            codeword,
            COMMIT,
            codeword_last,
            false,
        ),
        (
            COMMIT_SAMPLES,
            samples_bytes,
            samples_first,
            samples_last,
            false,
        ),
        ("WHIR opening lane groups", open_leaves, OPEN, OPEN, false),
        (
            "cross-batch Inc",
            estimate(memory_read && memory_value, 16)?,
            ROUTER_CYCLES,
            MEMORY_VALUE,
            false,
        ),
        (
            "cross-batch RAM addresses",
            ram_addresses,
            MEMORY_READ,
            MEMORY_VALUE,
            false,
        ),
        (
            "spartan.outer",
            estimate(shape.outer.is_some(), 73)?,
            OUTER,
            OUTER,
            true,
        ),
        (
            "trace.expand",
            estimate(expanded, EXPANDED_BYTES_PER_CYCLE)?,
            OUTER,
            REDUCE_CYCLES,
            true,
        ),
        (
            "router.slots",
            estimate(shape.routers.slots.is_some() || continuation, 21)?,
            ROUTER_SLOTS,
            ROUTER_SLOTS,
            true,
        ),
        // The bigint banks and the record-proportional members are unsized.
        (
            "router.cycles native and links",
            estimate(shape.routers.cycles.is_some() || continuation, 63)?,
            ROUTER_CYCLES,
            ROUTER_CYCLES,
            true,
        ),
        (
            "memory.read",
            estimate(memory_read, 100)?,
            MEMORY_READ,
            MEMORY_READ,
            true,
        ),
        (
            "memory.value",
            estimate(memory_value, 24)?,
            MEMORY_VALUE,
            MEMORY_VALUE,
            true,
        ),
        (
            "memory.bytecode",
            estimate(memory_bytecode, 21)?,
            MEMORY_BYTECODE,
            MEMORY_BYTECODE,
            true,
        ),
        (
            "reduce.cycles native",
            estimate(shape.reduce.cycles.is_some() || continuation, 103)?,
            REDUCE_CYCLES,
            REDUCE_CYCLES,
            true,
        ),
        ("WHIR open", open_region, OPEN, OPEN, shape.whir.is_none()),
    ]
    .into_iter()
    .chain(statics.into_iter().flat_map(|s| {
        [
            (STATIC_ROWS, s.rows, EXPAND, u32::MAX, false),
            (STATIC_TREE, s.tree, EXPAND, u32::MAX, false),
            (STATIC_CODEWORD, s.codeword, EXPAND, u32::MAX, false),
            (STATIC_OPEN, s.open, OPEN, OPEN, false),
            (STATIC_GROUPS, s.groups, OPEN, OPEN, false),
        ]
    }))
    .chain(shape.auxiliary_extents().into_iter().flat_map(|aux| {
        [
            (AUX_CODEWORD, aux.codeword, BITZ_FRONT, OPEN, false),
            (AUX_TREE, aux.tree, BITZ_FRONT, OPEN, false),
            (AUX_GROUPS, aux.open, OPEN, OPEN, false),
            (AUX_OPEN, aux.open_region, OPEN, OPEN, false),
        ]
    }))
    .map(|(name, bytes, first, last, estimated)| Region {
        name,
        bytes,
        first,
        last,
        estimated,
    })
    .collect();

    let whir_readback_bytes = [
        shape.whir.as_ref().map_or(0, |trace| trace.readback_bytes),
        shape
            .auxiliary_extents()
            .map_or(0, |aux| aux.readback_bytes),
        statics.map_or(0, |s| s.replies),
    ];
    let mut plan = shape
        .tables
        .finish(reservations, upload_bytes, whir_readback_bytes)
        .map_err(|_| Refusal::Overflow)?;
    plan.whir_openings.clone_from(&shape.whir_openings);
    plan.trace_log_rows.clone_from(&shape.trace_log_rows);
    plan.variable_trace_rows = shape.variable_trace_rows;
    if shape.holds_record_rows() {
        plan.expose_committed_rows("committed rows")
            .map_err(|_| Refusal::Overflow)?;
    }
    check_size(plan, shape)
}

fn check_size(plan: ArenaPlan, shape: &Shape) -> Result<ArenaPlan, Refusal> {
    let peak = plan.bytes();
    let capacity = match shape.storage {
        Storage::Integrated => DEVICE_BYTES,
        Storage::Oracles => arena_budget(0)?,
        Storage::Working { oracle_bytes } => arena_budget(oracle_bytes)?,
    };
    if peak > capacity || peak == DEVICE_BYTES {
        return Err(Refusal::Exceeds { peak, capacity });
    }
    Ok(plan)
}

#[cfg(test)]
mod tests {
    #![expect(
        clippy::unwrap_used,
        reason = "fixtures use admitted T26 stream shapes and known reservations"
    )]

    use std::slice;

    use super::*;
    use crate::continuation_plan::SNAPSHOT_SLOTS;
    use crate::device::whir::{admits, trace_retains_codeword, CODEWORD};
    use crate::device::{ExpandCapacity, StreamArtifacts};
    use binary_jolt_arith::{Addon, Bytecode, Configuration, FamilyKind, Layout};
    use binary_jolt_pcs::backend::CheckedCommitShape;
    use binary_jolt_verifier::admission::{descriptor::rows, Admission, DescriptorPolicy};
    use binary_jolt_verifier::advice::AdviceRegion;
    use binary_jolt_verifier::bitz::bigint::BigintHeader;
    use binary_jolt_verifier::commitment::BitsGeometry;
    use binary_jolt_verifier::continuation::Role;
    use binary_jolt_verifier::key::{FamilyEntry, ProgramKey};
    use binary_jolt_verifier::preprocessing::VerifierPreprocessing;
    use binary_jolt_verifier::statement::FamilyDescriptor;
    use binary_jolt_verifier::whir::params::{ParameterSet, TraceOpening};
    use binary_jolt_verifier::whir::WhirBits;
    use binary_jolt_verifier::HashSuite;
    use common::jolt_device::{MemoryConfig, MemoryLayout};

    // keep: (a) full mask-63 T26 stream cut retains trace and auxiliary codewords under the 30.75 GiB ceiling and pins static offsets across cuts
    #[test]
    fn t26_mask63_stream_cut_retains_codeword_under_budget() {
        let config = Configuration::ALL_ON.with(Addon::Xbigint);
        let row = rows::scoped_eth_block_for(config, HashSuite::Sha3_256).unwrap();
        let admission = Admission::admit(DescriptorPolicy::release(), &row.encode()).unwrap();
        let bytes = include_bytes!(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../binary-jolt-verifier/src/statement/bigint/shapes/block-key.bin"
        ));
        let key =
            ProgramKey::<WhirBits>::from_bytes_descriptor(&(), row.digest(), bytes, &admission)
                .unwrap();
        let preprocessing = VerifierPreprocessing::committed(key, (), &admission);
        let meta = preprocessing.program().metadata();
        let layout = Layout::new_with_configuration(
            meta.geometry.log_K_bytecode(),
            25,
            meta.lowest_address,
            meta.profile.configuration(),
        )
        .unwrap();
        let bytecode = Bytecode::with_rows_for_test(Vec::new(), &layout);
        let exponents: Vec<u8> = FamilyEntry::exponent_slots(&meta.families)
            .map(|(entry, slot)| match FamilyKind::from_code(entry.kind) {
                Some(FamilyKind::StraddleLoad) => 16,
                Some(FamilyKind::StraddleStore) => 17,
                Some(FamilyKind::Keccak) if slot == 1 => 15,
                _ => 0,
            })
            .collect();
        let descriptor = |counts, integer_counts| {
            FamilyDescriptor::new(&layout, 26, &meta.families, &exponents)
                .unwrap()
                .with_bigint_counts(
                    &preprocessing,
                    &BigintHeader {
                        counts,
                        integer_counts,
                    },
                    Some(Role::Middle),
                )
                .unwrap()
        };
        let active_cut = descriptor(
            [74_776, 13_601, 504, 63, 0, 0, 0, 0, 108_652, 545],
            [220_450, 0, 0, 122_523, 0, 9648, 0, 3, 0, 0, 0, 0, 0],
        );
        let empty_cut = descriptor([0; 10], [0; 13]);

        // Match `ReleaseOracles::new` + `StreamSlots::new(Role::Middle, 25)` oracle charge.
        let memory = MemoryLayout::new(&MemoryConfig {
            max_input_size: 0,
            max_trusted_advice_size: 0,
            max_untrusted_advice_size: 32 << 20,
            max_output_size: 80,
            stack_size: 32 << 20,
            heap_size: 1536 << 20,
            program_size: Some(0),
        });
        let advice = AdviceRegion::new(&memory, 32 << 20).unwrap();
        let mut advice_shape = Shape::new(0, 1, Vec::new());
        advice_shape.storage = Storage::Oracles;
        advice_shape.continuation_advice(advice).unwrap();
        let oracle_bytes = fits(&advice_shape).unwrap().bytes()
            + fits(&Shape::release_snapshot_slot(25).unwrap())
                .unwrap()
                .bytes()
                * SNAPSHOT_SLOTS as u64;

        let mut artifacts = StreamArtifacts::default();
        let mut build_stream_cut = |families: &FamilyDescriptor| {
            let log_rows = families.placement().log_rows();
            let commit = CheckedCommitShape::trace(
                BitsGeometry { log_rows },
                ParameterSet::default(),
                TraceOpening::Committed {
                    statics: meta.geometry,
                },
            )
            .unwrap()
            .with_hash_suite(HashSuite::Sha3_256);
            let sheets = 1_u32 << (log_rows - 26);
            let mut shape = Shape::new(26, sheets, Vec::new());
            shape
                .commit_shapes_with_artifacts(slice::from_ref(&commit), Some(&mut artifacts))
                .unwrap();
            shape.external_oracles(oracle_bytes);
            let cut_families = [families];
            let capacity = ExpandCapacity::for_stream_descriptors(
                26,
                config.zicclsm(),
                bytecode.rows().len(),
                &cut_families,
            );
            shape.outer(1 << (26 - 12)).unwrap();
            shape
                .declare_strict_release_stream(
                    &cut_families,
                    &bytecode,
                    *preprocessing.program().binding_digest(),
                    Some(preprocessing.key().unwrap().descriptor_digest()),
                    HashSuite::Sha3_256,
                    config,
                    &mut artifacts,
                )
                .unwrap();
            shape.expand(capacity).unwrap();
            shape.memory_image(meta.geometry.log_image_words()).unwrap();
            (fits(&shape).unwrap(), commit)
        };

        let (plan, commit) = build_stream_cut(&active_cut);
        assert!(!plan
            .regions()
            .iter()
            .any(|(r, _)| r.name == "static program" || r.name == "scatter plan"));
        assert!(trace_retains_codeword(&plan));
        assert!(admits(&plan, &commit));
        assert!(plan.bytes() + oracle_bytes <= DEVICE_BYTES - ARENA_RESERVE_BYTES);

        let find = |name: &str| {
            plan.regions()
                .iter()
                .find(|(r, _)| r.name == name)
                .unwrap()
                .0
        };
        assert_eq!((find(CODEWORD).first, find(CODEWORD).last), (COMMIT, OPEN));
        assert_eq!(
            (find(AUX_CODEWORD).first, find(AUX_CODEWORD).last),
            (BITZ_FRONT, OPEN)
        );
        assert_eq!(
            (find(AUX_TREE).first, find(AUX_TREE).last),
            (BITZ_FRONT, OPEN)
        );
        assert_eq!(
            (find(AUX_GROUPS).first, find(AUX_GROUPS).last),
            (OPEN, OPEN)
        );
        assert_eq!((find(AUX_OPEN).first, find(AUX_OPEN).last), (OPEN, OPEN));
        assert_eq!(
            (find(COMMIT_SAMPLES).first, find(COMMIT_SAMPLES).last),
            (COMMIT, BITZ_FRONT)
        );

        let (empty_plan, empty_commit) = build_stream_cut(&empty_cut);
        assert!(trace_retains_codeword(&empty_plan));
        assert!(admits(&empty_plan, &empty_commit));
        assert!(empty_plan.bytes() + oracle_bytes <= DEVICE_BYTES - ARENA_RESERVE_BYTES);
        let static_offsets = |placed: &ArenaPlan| {
            let at = |name: &str| {
                placed
                    .regions()
                    .iter()
                    .find(|(r, _)| r.name == name)
                    .unwrap()
                    .1
            };
            [at(STATIC_CODEWORD), at(STATIC_ROWS), at(STATIC_TREE)]
        };
        assert_eq!(static_offsets(&plan), static_offsets(&empty_plan));
    }
}
