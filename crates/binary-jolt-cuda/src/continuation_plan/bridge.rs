use std::collections::HashSet;
use std::error::Error;

use binary_jolt_arith::family::capacity::tile_charge;
use binary_jolt_arith::integer::placement::RecordPlacement;
use binary_jolt_arith::straddle::Family as StraddleFamily;
use binary_jolt_arith::FamilyKind;
use binary_jolt_verifier::bitz::{
    bigint::BigintPlacement,
    bridge::{
        bigint::{registration_phase, RegisteredBigint},
        certificate::PointerCertificate,
        claims::{SourceGather, SourceId},
        coverage::{membership_phase, RegisteredCoverage},
        gf::sources,
        ports::{register_port_gathers, OffsetGather, PortGatherEndpoint},
        reads::ReadPlan,
        weights::{Omega, TableBits, WORD_BITS},
    },
    exponent::{batch::Batch, Terminal},
    front::advice_claims,
    generator::RowBases,
    leaves::{self, NormalizedLeaves},
    prepared::{ArithmeticShape, PreparedInteger},
    sparse::{EndpointValues, MemberKind, SparsePrologue},
};
use binary_jolt_verifier::grinding::{PhaseTable, RoundBatch, VectorProver};
use binary_jolt_verifier::hosting::Hosting;
use binary_jolt_verifier::stages::hosted::gf;
use binary_jolt_verifier::stages::link::keccak::ram::RamGatherPoint;
use binary_jolt_verifier::stages::reduce::cycles::family::FamilyMember;
use binary_jolt_verifier::statement::FamilyDescriptor;
use binary_jolt_verifier::transcript::BinaryJoltTranscript;
use jolt_field::{One, Zero, F128};
use jolt_transcript::ClearDomain;

use crate::device::schedule::{
    ram::ports::Prefix,
    reduce_family::{FamilyCapacity, FamilyProgram},
    router_cycles::{bridge::BridgeProjectionCapacity, HostedCyclesCapacity},
};

/// Schedule-derived hosted member counts per native sumcheck host batch.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct HostedMembers {
    pub(crate) outer: usize,
    pub(crate) cycles: usize,
    pub(crate) bytecode: usize,
    pub(crate) reduction: usize,
}

impl HostedMembers {
    pub(crate) fn from_hosting(hosting: &Hosting) -> Self {
        Self {
            outer: hosting.members(RoundBatch::Outer).count(),
            cycles: hosting.members(RoundBatch::Cycles).count(),
            bytecode: hosting.members(RoundBatch::Bytecode).count(),
            reduction: hosting.members(RoundBatch::Reduction).count(),
        }
    }
}

/// The admission-time capacity of the integer bridge across M, X, mixed, and empty cuts.
#[derive(Clone, Debug, Default)]
pub(crate) struct IntegerBridgeCapacity {
    pub(crate) prefix_members: usize,
    pub(crate) prefix_pairs: usize,
    pub(crate) projection: Option<BridgeProjectionCapacity>,
    pub(crate) ram_weight_fields: usize,
    pub(crate) hosted_cycles: Vec<HostedCyclesCapacity>,
    pub(crate) reduce_family: Option<FamilyCapacity>,
    pub(crate) hosted: HostedMembers,
}

impl IntegerBridgeCapacity {
    pub(crate) fn for_families(families: &FamilyDescriptor) -> Result<Self, Box<dyn Error>> {
        let mut capacity = Self::for_arithmetic(families)?;
        if !families.binary().is_empty() {
            capacity.add_products(families)?;
        }
        if !families.keccak_ports().is_empty() {
            capacity.add_hash_prefix(families)?;
        }
        if families.straddle_records().iter().any(Option::is_some) {
            capacity.add_straddles(families)?;
        }
        Ok(capacity)
    }

    pub(crate) fn for_arithmetic(families: &FamilyDescriptor) -> Result<Self, Box<dyn Error>> {
        let integer = PreparedInteger::for_record_census(families)?;
        let hosting = Hosting::for_staged_descriptor(families)?;
        let bigint = if families.has_bigint_records() {
            Some(
                families
                    .bigint_placement()
                    .zip(families.record_arithmetic(integer.as_ref()))
                    .ok_or("bigint placement requires admitted arithmetic")?,
            )
        } else {
            None
        };
        Self::plan(
            families.integer_placement().zip(integer.as_ref()),
            bigint,
            HostedMembers::from_hosting(&hosting),
        )
    }

    fn plan(
        native: Option<(&RecordPlacement, &PreparedInteger)>,
        bigint: Option<(&BigintPlacement, &ArithmeticShape)>,
        hosted: HostedMembers,
    ) -> Result<Self, Box<dyn Error>> {
        let native = native
            .and_then(|(placement, integer)| Some((placement, integer, placement.log_records()?)));
        let mut capacity = Self {
            hosted,
            ..Self::default()
        };
        let mut transcript = BinaryJoltTranscript::new_with_seed(&[0; 32].into(), &0_u64, [0; 32]);
        let (normalized, _) = match (bigint, native) {
            (Some((_, arithmetic)), _) => arithmetic_endpoints(arithmetic, &mut transcript)?,
            (None, Some((_, integer, _))) => bridge_endpoints(integer, &mut transcript)?,
            (None, None) => return Ok(capacity),
        };
        if let Some((placement, _)) = bigint {
            let phases = PhaseTable::for_phases([registration_phase(placement)])?;
            let mut vectors = VectorProver::for_statement(phases.planned_phases());
            let registered = RegisteredBigint::register(
                &ClearDomain,
                placement,
                &normalized.bigint_native,
                (&mut transcript, &mut vectors),
            )?;
            capacity.add_offsets(registered.gathers());
        }
        let Some((placement, integer, log_records)) = native else {
            if !normalized.native.is_empty() {
                return Err("X-only arithmetic must not emit native M endpoints".into());
            }
            return Ok(capacity);
        };
        let phases = PhaseTable::for_phases(membership_phase(placement))?;
        let mut membership = VectorProver::for_statement(phases.planned_phases());
        let bridge = RegisteredCoverage::register(
            &ClearDomain,
            placement,
            &normalized.native,
            (&mut transcript, &mut membership),
        )?;
        let gathers = bridge.gathers();
        let columns = gathers.len();
        if columns + 1 != integer.record_draws() {
            return Err("planned native sources disagree with the M bridge".into());
        }
        capacity.prefix_members += columns;
        capacity.prefix_pairs += gathers
            .iter()
            .map(|gather| projected_pairs(&gather.omega))
            .sum::<usize>();
        let live = placement.live() as usize;
        let cycles = 1_usize << placement.log_t();
        capacity.projection = Some(BridgeProjectionCapacity::for_gathers(gathers, live)?);
        let sparse_image_fields = gathers
            .iter()
            .map(|gather| support_rows(gather, live))
            // Cycle weights and the pushed reads each store a field and a
            // packed cycle index per supported record. Indices can share space,
            // and large sparse weight columns add a bucket index table.
            .map(|rows| {
                2 * packed_weights(rows) + HostedCyclesCapacity::bucket_fields(cycles, rows)
            })
            .sum::<usize>();
        let reads = integer.read_plan().len();
        let wire_fields = columns + reads;
        // All the source and read projections in the M bridge refer to
        // resident trace or bytecode columns (NativeColumns).
        let input_fields = 3
            + 8 * 256
            + sparse_image_fields
            + live.div_ceil(4)
            + 2 * columns
            + reads
            + wire_fields
            + 1;
        capacity.hosted_cycles.push(HostedCyclesCapacity {
            columns,
            input_fields,
            wire_fields,
            resident_wire_fields: 0,
        });
        capacity.reduce_family = Some(reduce_capacity(
            placement,
            log_records as usize,
            &normalized,
            &mut transcript,
        )?);
        Ok(capacity)
    }

    fn add_offsets(&mut self, gathers: &[OffsetGather]) {
        self.prefix_members += gathers.len();
        for gather in gathers {
            self.prefix_pairs += gather
                .weights
                .iter()
                .map(|weight| pairs(&weight.omega))
                .sum::<usize>();
            // RamPost reads the old word and its increment at each written lane.
            let views = 1 + usize::from(gather.source == SourceId::RamPost);
            for (_, _, omega) in gather.port_weights() {
                self.prefix_pairs += views * pairs(omega);
                self.ram_weight_fields += Prefix::weight_fields(omega);
            }
        }
    }

    fn add_hash_prefix(&mut self, families: &FamilyDescriptor) -> Result<(), Box<dyn Error>> {
        let mut endpoints = Vec::new();
        for table in families.keccak_ports() {
            let shape = &table.shape;
            let record = sample_point(2, shape.record_bits());
            let lane = sample_point(128, 5);
            let flags = [F128::zero(); 2];
            // The middle and input openings each read the partition, then one output writes it.
            for seed in [256, 384] {
                let bits = [F128::from_raw(seed); WORD_BITS];
                let point = RamGatherPoint::new(shape.partition(), &record, &lane, &bits)?;
                let mut pre = PortGatherEndpoint {
                    source: SourceId::RamPre,
                    value: F128::zero(),
                    weights: Vec::new(),
                };
                point.add_input(&ClearDomain, &mut pre, (F128::one(), F128::one()), &flags)?;
                endpoints.push(pre);
            }
            let bits = [F128::zero(); WORD_BITS];
            let output = RamGatherPoint::new(shape.partition(), &record, &lane, &bits)?;
            let lanes = [F128::zero(); 25];
            endpoints.push(output.output(&ClearDomain, F128::one(), &flags, &lanes)?);
        }
        let mut transcript = BinaryJoltTranscript::new_with_seed(&[0; 32].into(), &0_u64, [0; 32]);
        self.add_offsets(&register_port_gathers(
            &ClearDomain,
            &endpoints,
            &mut transcript,
        )?);
        Ok(())
    }

    fn add_products(&mut self, families: &FamilyDescriptor) -> Result<(), Box<dyn Error>> {
        let entries = families.records()?;
        let cycles = 1_usize
            .checked_shl(u32::try_from(families.log_T())?)
            .ok_or("binary cycle domain overflow")?;
        for (family, _) in gf::rounds(&entries) {
            let catalogue = sources(family);
            let columns = catalogue.len();
            let reads = ReadPlan::new(catalogue.iter().copied(), families.layout())?.len();
            let high = catalogue
                .iter()
                .filter(|source| source.reflected([(); 3]).is_some())
                .count();
            let rows = usize::try_from(entries.family_capacity(family))?.min(cycles);
            let buckets = HostedCyclesCapacity::bucket_fields(cycles, rows);
            let wire = columns + reads + high;

            // All word windows of a source share the packing row. Advice
            // contributes a scalar pair for each dyadic window of the live prefix.
            self.prefix_members += columns;
            self.prefix_pairs += columns - 1 + tile_charge(u32::try_from(rows)?) as usize;
            let fields = columns * (2 * packed_weights(rows) + buckets + 2)
                + high * (rows + buckets)
                + rows.div_ceil(4)
                + wire
                + columns
                + 1;
            self.extend_gather(columns, fields, wire);
        }
        Ok(())
    }

    /// Adds the straddle trace and RAM prefix gathers and scalar cycle-join
    /// budget, bounding every valid live rebind of `families`' capacities.
    pub(crate) fn add_straddles(
        &mut self,
        families: &FamilyDescriptor,
    ) -> Result<(), Box<dyn Error>> {
        let entries = families.records()?;
        let cycles = 1_usize
            .checked_shl(u32::try_from(families.log_T())?)
            .ok_or("straddle cycle domain overflow")?;
        let m_capacity: usize = match families.integer_placement() {
            Some(placement) => {
                let total: u64 = placement.capacities().iter().copied().sum();
                usize::try_from(total)?.min(cycles)
            }
            None => 0,
        };
        let mut occupied = 0_usize;
        let mut added_fields = 0_usize;
        for (family, exp) in StraddleFamily::ALL
            .into_iter()
            .zip(families.straddle_records())
        {
            if exp.is_none() {
                continue;
            }
            let kind = match family {
                StraddleFamily::StraddleLoad => FamilyKind::StraddleLoad,
                StraddleFamily::StraddleStore => FamilyKind::StraddleStore,
            };
            let max_tiles: usize = entries
                .iter()
                .filter(|entry| entry.ty().family() == kind)
                .map(|entry| tile_charge(entry.capacity()) as usize)
                .sum();
            let capacity = usize::try_from(entries.family_capacity(kind))?.min(cycles);
            // Each occupied straddle family emits one trace gather (1 pair/tile)
            // and one RAM gather (2 pairs/tile, c_mem share).
            self.prefix_members += 2;
            self.prefix_pairs += 3 * max_tiles;
            occupied += 1;
            added_fields += 2 * packed_weights(capacity)
                + HostedCyclesCapacity::bucket_fields(
                    cycles,
                    m_capacity.saturating_add(capacity).min(cycles),
                )
                + 3;
        }
        if occupied == 0 {
            return Ok(());
        }
        self.extend_gather(occupied, added_fields, occupied);
        Ok(())
    }

    fn extend_gather(&mut self, columns: usize, fields: usize, wire: usize) {
        self.projection = None;
        if let Some(existing) = self.hosted_cycles.first_mut() {
            existing.columns += columns;
            existing.input_fields += fields;
            existing.wire_fields += wire;
        } else {
            self.hosted_cycles.push(HostedCyclesCapacity {
                columns,
                input_fields: 3 + 8 * 256 + fields,
                wire_fields: wire,
                resident_wire_fields: 0,
            });
        }
    }
}

// The M projection emits a shared word row once per gather. Resident X consumes every row.
fn projected_pairs(omega: &Omega) -> usize {
    let mut rows = HashSet::new();
    let mut scalars = 0;
    for tensor in omega.table_tensors() {
        match tensor.bits() {
            TableBits::Word => rows.extend(tensor.bit_tables().map(<[F128]>::as_ptr)),
            TableBits::Scalar => scalars += 1,
        }
    }
    rows.len() + scalars
}

fn pairs(omega: &Omega) -> usize {
    omega
        .table_tensors()
        .iter()
        .map(|tensor| match tensor.bits() {
            TableBits::Word => tensor.low_records(),
            TableBits::Scalar => 1,
        })
        .sum()
}

fn packed_weights(rows: usize) -> usize {
    rows + rows.div_ceil(4)
}

fn support_rows(gather: &SourceGather, live: usize) -> usize {
    let mut ranges: Vec<_> = gather
        .omega
        .table_tensors()
        .iter()
        .map(|tensor| {
            let start = tensor.start().min(live);
            let end = (tensor.start() + (1 << tensor.local_log())).min(live);
            (start, end)
        })
        .collect();
    ranges.sort_unstable();
    let mut end = 0;
    ranges
        .into_iter()
        .map(|(start, next)| {
            let added = next.saturating_sub(start.max(end));
            end = end.max(next);
            added
        })
        .sum()
}

// Reuse the endpoint compilers with non-Boolean points. Distinct coordinate
// ranges keep independently drawn advice and pointer points from merging.
pub(crate) fn bridge_endpoints(
    integer: &PreparedInteger,
    transcript: &mut BinaryJoltTranscript,
) -> Result<(NormalizedLeaves, SparsePrologue), Box<dyn Error>> {
    arithmetic_endpoints(
        integer
            .arithmetic()
            .ok_or("M bridge has no admitted arithmetic")?,
        transcript,
    )
}

pub(crate) fn arithmetic_endpoints(
    arithmetic: &ArithmeticShape,
    transcript: &mut BinaryJoltTranscript,
) -> Result<(NormalizedLeaves, SparsePrologue), Box<dyn Error>> {
    let mut next = 2_u128;
    arithmetic_endpoints_with(arithmetic, transcript, |width| {
        let start = next;
        next += width as u128;
        sample_point(start, width)
    })
}

/// Compiles normalized arithmetic leaves using `next_point` for both proof-time
/// point vectors: the single BitZ exponent GKR opening (only level 0 reads the
/// original table) and the single `spartan.outer` batch whose hosted sparse
/// members take tail slices of one outer challenge vector.
pub(crate) fn arithmetic_endpoints_with(
    arithmetic: &ArithmeticShape,
    transcript: &mut BinaryJoltTranscript,
    mut next_point: impl FnMut(usize) -> Vec<F128>,
) -> Result<(NormalizedLeaves, SparsePrologue), Box<dyn Error>> {
    let layout = arithmetic.layout();
    let levels = &arithmetic.plan().schedule.levels;
    let batch = Batch::new(levels);
    let rows: Vec<_> = levels
        .as_slice()
        .iter()
        .map(|level| RowBases {
            bases: vec![F128::zero(); level.rows()],
            parities: vec![false; level.rows()],
        })
        .collect();
    let point = next_point(batch.column_log() + batch.row_log() + batch.slot_log());
    let leaves = vec![F128::one(); batch.forest_count()];
    let claims = batch.bit_claims(&point, &leaves, Terminal::Disclosed(&[]), &rows)?;
    let compiled = leaves::combine(layout, levels, &claims, transcript)?;
    let mut splits = Vec::new();
    for claim in compiled.claims() {
        let count = claim.split_count();
        if count != 0 {
            splits.push(claim.value() + claim.constant());
            splits.resize(splits.len() + count - 1, F128::zero());
        }
    }
    let (leaves, decoder) = compiled.bind(&splits, transcript)?.split_decoder();
    let prologue = SparsePrologue::draw(layout, &arithmetic.sparse, decoder.iter(), transcript)?;
    let endpoints: Vec<_> = prologue
        .members()
        .iter()
        .map(|member| match member.kind() {
            MemberKind::Comparison(relation) => {
                let mut values = [F128::zero(); 8];
                values[6] = F128::one();
                EndpointValues::comparison(values, relation.comparison.target)
            }
            MemberKind::Decoder(_) => EndpointValues::Decoder([F128::zero(); 3]),
        })
        .collect();
    let rounds = prologue
        .members()
        .iter()
        .map(|member| member.degrees().len())
        .max()
        .unwrap_or(0);
    let point = next_point(rounds);
    let points = prologue
        .members()
        .iter()
        .map(|member| &point[rounds - member.degrees().len()..]);
    Ok((
        leaves.normalize_endpoints(prologue.register(points, &endpoints, &ClearDomain)?)?,
        prologue,
    ))
}

fn sample_point(start: u128, width: usize) -> Vec<F128> {
    (0..width)
        .map(|index| F128::from_raw(start + index as u128))
        .collect()
}

fn reduce_capacity(
    placement: &RecordPlacement,
    log_records: usize,
    normalized: &NormalizedLeaves,
    transcript: &mut BinaryJoltTranscript,
) -> Result<FamilyCapacity, Box<dyn Error>> {
    let log_t = placement.log_t() as usize;
    let draws = PointerCertificate::planned_read_count(placement)
        .checked_sub(1)
        .ok_or("missing M bridge pointer")?;
    let certificate = PointerCertificate::new(
        placement,
        &sample_point(256, log_t),
        sample_point(384, log_records),
        &vec![F128::one(); draws],
    )?;
    // Keep the pointer endpoint disjoint from both arithmetic point vectors.
    let mut claims = certificate.claims(
        &sample_point(1 << 127, log_records),
        &vec![F128::zero(); certificate.read_count()],
    )?;
    claims.extend(advice_claims(placement, normalized)?);
    let geometry = placement.geometry();
    let family = FamilyMember::draw(
        claims,
        log_t,
        geometry.log_committed_sheets(),
        geometry.log_committed_sheets(),
        transcript,
    )?;
    let program = FamilyProgram::from_resident(&family, true)?;
    Ok(FamilyCapacity::for_program(&program))
}
