use binary_jolt_prover::state::ProofScope;
use binary_jolt_verifier::stages::memory::read::RamPortPlan;
use binary_jolt_verifier::stages::reduce::ports::PortFamilies;
use binary_jolt_verifier::statement::FamilyDescriptor;

use super::super::MemoryLayouts;
use super::{
    device_error, events, gf_capacity, shape_error, BinaryJoltProverError, CpuKernels, CudaSession,
    DeviceTable, DigitWord, MemoryReadInputs, PortLayout, RamPortCounts, ReadLayout, ResidentPorts,
    ScheduleError, Shape, TableId, BATCH, MEMORY_READ,
};
use crate::device::schedule::ram::ports::{
    CompactPortIdentity, CompactPortIngress, CompactPortLease, PortLease, Prefix,
};
use crate::device::MEMORY_VALUE;

#[derive(Debug)]
pub(super) struct Ingress {
    events: TableId<u64>,
    deltas: Option<TableId<u64>>,
}

// A record selects one active flavour. Only calls need separate delta storage.
// The radix scan uses the actual occupancy, never these padded capacities.
fn capacity(
    cycles: usize,
    plan: &RamPortPlan,
    ports: &PortFamilies,
) -> Result<(RamPortCounts, usize), ScheduleError> {
    let mut counts = RamPortCounts {
        families: plan.families().len(),
        writer_families: plan.writers().count(),
        ..RamPortCounts::default()
    };
    counts.protected = counts.writer_families != 0;
    let mut deltas = 0;
    for (family, geometry) in plan.families().iter().zip(ports.families()) {
        let records = usize::try_from(geometry.capacity().map_err(|_| shape_error())?)
            .map_err(|_| shape_error())?
            .min(cycles);
        let lowering = &family.lowering;
        let mut words = 0;
        let mut writes = 0;
        for flag in lowering.active_flavours() {
            let active = lowering.active().filter(|(f, _, _)| *f == flag);
            let (mut n, mut w) = (0, 0);
            for (_, _, port) in active {
                n += port.words;
                if port.increment.is_some() {
                    w += port.words;
                }
            }
            words = words.max(n);
            writes = writes.max(w);
        }
        counts.groups += records;
        counts.occurrences += words * records;
        counts.writers += writes * records;
        if family.writes {
            counts.writer_groups += records;
        }
        if lowering.straddle_family().is_none() {
            deltas += writes * records;
        }
    }
    counts.groups = counts.groups.min(cycles);
    counts.cycles = counts.groups;
    counts.writer_groups = counts.writer_groups.min(cycles);
    Ok((counts, deltas))
}

impl Shape {
    pub(crate) fn memory_read_for_families(
        &mut self,
        families: &FamilyDescriptor,
        plan: &RamPortPlan,
        ports: &PortFamilies,
        prefix_capacity: usize,
    ) -> Result<(), ScheduleError> {
        let layout = families.layout();
        let gf = gf_capacity(families);
        if plan.is_empty() {
            return self.declare_memory(
                BATCH,
                |slots| &mut slots.read,
                |shape| ReadLayout::configured(shape, layout, gf, None),
            );
        }
        let (counts, deltas) = capacity(1 << families.log_T(), plan, ports)?;
        let prefix_capacity =
            prefix_capacity.max(Prefix::capacity_for_families(families, plan.families(), 0)?);
        self.declare_memory(
            BATCH,
            |slots| &mut slots.read,
            |shape| {
                let port_layout = PortLayout::declare_with_compact(
                    shape,
                    layout.log_K_ram(),
                    plan,
                    ports,
                    counts,
                    prefix_capacity,
                )?;
                let mut read =
                    ReadLayout::configured(shape, layout, gf, Some((port_layout, counts)))?;
                let live = MEMORY_READ..=MEMORY_VALUE;
                read.ingress = Some(Ingress {
                    events: shape.table(6 * counts.groups, live.clone())?,
                    deltas: (deltas != 0)
                        .then(|| shape.table(deltas, live))
                        .transpose()?,
                });
                Ok(read)
            },
        )
    }
}

impl ReadLayout {
    pub(super) fn stage_ports<D: DigitWord>(
        &self,
        session: &CudaSession<'_>,
        kernels: &CpuKernels<'_, D>,
        inputs: &MemoryReadInputs<'_>,
    ) -> Result<Option<(PortLease, Option<CompactPortLease>)>, BinaryJoltProverError> {
        let Some(ingress) = &self.ingress else {
            return Ok(None);
        };
        let ports = self
            .ports
            .as_ref()
            .ok_or_else(|| device_error(shape_error()))?;
        let ctx = session.context();
        let proof = kernels.session().proof_scope();
        let encoded = match session.take_read_events(proof, inputs.witness, &ports.plan) {
            Some(encoded) if kernels.session().has_host_replay_trace() => encoded,
            _ => events::encode_reusing(
                kernels,
                inputs.witness,
                &ports.plan,
                session.take_read_port_scratch(),
            )?,
        };
        let prefix = inputs
            .port_prefix
            .map(|weights| Prefix::new(&ports.plan, &weights.as_prefix()))
            .transpose()
            .map_err(device_error)?
            .unwrap_or_default();
        let call_deltas = if encoded.deltas.is_empty() {
            None
        } else {
            let id = ingress.deltas.ok_or_else(|| device_error(shape_error()))?;
            Some(DeviceTable::from_host(ctx, id, &encoded.deltas).map_err(device_error)?)
        };
        let source = ResidentPorts {
            events: DeviceTable::from_host(ctx, ingress.events, encoded.records.as_flattened())
                .map_err(device_error)?,
            calls: encoded.calls,
            call_deltas,
            prefix,
        };
        session.return_read_port_buffers(encoded.records, encoded.deltas);
        let lease = ports
            .bind_live(proof, source, encoded.counts)
            .map_err(device_error)?;
        let compact = ports
            .reserve_compact(proof, inputs.witness.layout().lowest_address())
            .map_err(device_error)?;
        Ok(Some((lease, compact)))
    }
}

impl MemoryLayouts {
    pub(in crate::backend) fn clear_compact_ports(&self) {
        if let Some(ports) = self.read.as_ref().and_then(|read| read.ports.as_ref()) {
            ports.clear_compact_ingress();
        }
    }

    pub(in crate::backend) fn compact_port_reservation(
        &self,
        proof: ProofScope,
    ) -> Option<(CompactPortIdentity, u64)> {
        self.read
            .as_ref()?
            .ports
            .as_ref()?
            .compact_reservation(proof)
    }

    pub(in crate::backend) fn take_compact_port_ingress(
        &self,
        expected: CompactPortIdentity,
        invocation: u64,
    ) -> Result<CompactPortIngress, ScheduleError> {
        self.read
            .as_ref()
            .and_then(|read| read.ports.as_ref())
            .ok_or_else(shape_error)?
            .take_compact_ingress(expected, invocation)
    }
}
