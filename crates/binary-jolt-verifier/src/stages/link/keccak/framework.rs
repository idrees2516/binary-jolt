//! Record hosting and the complete native Keccak obligation bundle.

use super::{RoutedClaims, Routing};
use crate::bitz::bridge::ports::OffsetGather;
use crate::domain::StageDomain;
use crate::error::BinaryJoltVerifierError;
use crate::grinding::{StreamPhases, VectorChallenges};
use crate::proof::stream::{Source, Stream};
use crate::stages::engine::Endpoint;
use crate::stages::link::keccak_port::link::{
    self as port, keccak_address_event, EarlyLink, KeccakPortLinkDraw, KeccakPortProof,
    LinkGeometry, LinkMember, LinkOutput,
};
use crate::stages::link::keccak_port::KeccakPortShape;
use crate::stages::memory::bytecode::verify as bytecode;
use crate::stages::reduce::cycles::family::TensorClaim;
use crate::statement::KeccakPortFamily;
use jolt_field::F128;
use jolt_transcript::{ClearDomain, FieldTranscript};
use jolt_verifier::VerifierError;

pub fn error(reason: impl ToString) -> VerifierError {
    VerifierError::StageClaimSumcheckFailed {
        stage: "reduce.families:Keccak".to_owned(),
        reason: reason.to_string(),
    }
}

struct PartitionHost<'a, V> {
    shape: &'a KeccakPortShape,
    geometry: &'a LinkGeometry,
    prepared: Option<(KeccakPortLinkDraw, usize)>,
    endpoint: Option<Vec<TensorClaim<V>>>,
}

pub struct EarlyMembers<V = F128> {
    pub addresses: Vec<V>,
    partitions: Vec<Partition<V>>,
}

/// One partition's sent output order and its early members with their degrees and inputs.
type Partition<V> = (Vec<LinkOutput>, Vec<(LinkMember, Vec<usize>, V)>);

impl<V: Clone> EarlyMembers<V> {
    /// Each partition's sent outputs and early members, as batch
    /// `memory.bytecode` hosts them.
    pub fn senders(&self) -> Vec<bytecode::Partition<'_, V>> {
        (self.partitions.iter())
            .map(|(wire, members)| {
                let members = members.iter().map(|(m, d, c)| (m, &d[..], c.clone()));
                (&wire[..], members.collect())
            })
            .collect()
    }

    /// Builds the partition's early members and marks it prepared, after
    /// checking a typed record's `outputs` count against the partition.
    fn push<D: StageDomain<Value = V>>(
        &mut self,
        (partition, link): (&mut PartitionHost<'_, V>, &EarlyLink<'_, V>),
        (address, outputs): (V, Option<usize>),
        draw: KeccakPortLinkDraw,
        domain: &D,
    ) -> Result<(), BinaryJoltVerifierError> {
        let early = (partition.shape).early_members(link, address.clone(), &draw, domain)?;
        if outputs.is_some_and(|count| count != partition.shape.link_output_iter().count()) {
            return Err(port::error("Keccak early link dimensions").into());
        }
        partition.prepared = Some((draw, early.len()));
        let members = early.into_iter().map(|(m, c)| {
            let degrees = m.check().degrees();
            (m, degrees, c)
        });
        self.addresses.push(address);
        (self.partitions).push((partition.shape.link_outputs(), members.collect()));
        Ok(())
    }
}

pub struct KeccakChain<'a, V = F128> {
    partitions: Vec<PartitionHost<'a, V>>,
    native: Option<RoutedClaims<V>>,
    component: Option<&'a KeccakPortProof<'a>>,
}

impl<'a> KeccakChain<'a> {
    /// `memory.bytecode` hosts each occupied partition's early members.
    pub fn port<T: FieldTranscript<F128>>(
        tables: &'a [KeccakPortFamily],
        geometries: &'a [LinkGeometry],
        proof: &'a KeccakPortProof<'a>,
        (transcript, vectors): (&mut T, &mut impl VectorChallenges<T>),
    ) -> Result<Self, BinaryJoltVerifierError> {
        if tables.len() != proof.records.len() {
            return Err(error("Keccak record proof inventory mismatch").into());
        }
        let mut chain = Self::from_layout(tables, geometries)?;
        chain.component = Some(proof);
        let routing = chain.routing((transcript, vectors))?;
        chain.native = Some(routing.verify(&proof.native, (transcript, vectors))?);
        Ok(chain)
    }

    pub fn finish_host<E>(
        &mut self,
        r_3: &[F128],
        endpoints: &[Endpoint<E>],
    ) -> Result<(), BinaryJoltVerifierError> {
        let proof = self
            .component
            .ok_or_else(|| error("missing Keccak component"))?;
        let outputs = proof.records.iter().map(|record| record.outputs.as_slice());
        self.finish_records((r_3, endpoints), outputs, &mut ClearDomain)
    }

    /// Protects each record draw and binds the address shares before the
    /// host inputs, and returns each partition's early members.
    pub fn prepare_host<T: FieldTranscript<F128>>(
        &mut self,
        links: &[EarlyLink<'_>],
        r_bit: &[F128],
        r_3: &[F128],
        transcript: &mut T,
        vectors: &mut impl VectorChallenges<T>,
    ) -> Result<EarlyMembers, BinaryJoltVerifierError> {
        if self.partitions.len() != links.len() {
            return Err(error("Keccak early link inventory").into());
        }
        let proof = self
            .component
            .ok_or_else(|| error("missing Keccak component"))?;
        let mut early = EarlyMembers {
            addresses: Vec::new(),
            partitions: Vec::new(),
        };
        for ((partition, link), record) in self.partitions.iter_mut().zip(links).zip(&proof.records)
        {
            if partition.prepared.is_some() {
                return Err(error("Keccak record host prepared twice").into());
            }
            if link.r_bit != r_bit || link.r_3 != r_3 {
                return Err(error("Keccak early link at other points").into());
            }
            let draw = (partition.shape).open_link(record.address, transcript, vectors)?;
            let outputs = Some(record.outputs.len());
            early.push(
                (partition, link),
                (record.address, outputs),
                draw,
                &ClearDomain,
            )?;
        }
        Ok(early)
    }
}

impl<'a, V> KeccakChain<'a, V> {
    /// The layout alone determines routing and the number of record hosts.
    pub fn from_layout(
        tables: &'a [KeccakPortFamily],
        geometries: &'a [LinkGeometry],
    ) -> Result<Self, BinaryJoltVerifierError> {
        if tables.len() != geometries.len() {
            return Err(error("Keccak record proof inventory mismatch").into());
        }
        let partitions = tables
            .iter()
            .zip(geometries)
            .map(|(table, geometry)| PartitionHost {
                shape: &table.shape,
                geometry,
                prepared: None,
                endpoint: None,
            })
            .collect();
        Ok(Self {
            partitions,
            native: None,
            component: None,
        })
    }

    pub(crate) fn routing<T: FieldTranscript<F128>>(
        &self,
        channels: (&mut T, &mut impl VectorChallenges<T>),
    ) -> Result<Routing, BinaryJoltVerifierError> {
        let geometry = self
            .partitions
            .iter()
            .map(|partition| partition.geometry.routing(partition.shape))
            .collect::<Result<Vec<_>, _>>()?;
        Routing::joint(geometry, channels)
    }

    pub(crate) fn set_native(&mut self, native: RoutedClaims<V>) {
        self.native = Some(native);
    }

    pub fn verify_native_stream<
        'wire,
        S: Source<'wire>,
        T: FieldTranscript<F128>,
        D: StageDomain<Value = V>,
    >(
        &mut self,
        transcript: &mut T,
        phases: &mut StreamPhases,
        stream: &mut Stream<'wire, S>,
        domain: &mut D,
    ) -> Result<(), BinaryJoltVerifierError> {
        if self.native.is_none() {
            let routing =
                phases.with(stream, transcript, |t, vectors| self.routing((t, vectors)))?;
            self.native = Some(routing.verify_stream(transcript, phases, stream, domain)?);
        }
        Ok(())
    }

    pub(crate) fn register_ram<D: StageDomain<Value = V>>(
        &mut self,
        domain: &D,
        transcript: &mut impl FieldTranscript<F128>,
    ) -> Result<[OffsetGather<V>; 2], BinaryJoltVerifierError> {
        self.native
            .as_mut()
            .ok_or_else(|| error("Keccak GKR was not completed"))?
            .register_ram(domain, transcript)
    }

    pub(crate) fn draw_records<T: FieldTranscript<F128>, D: StageDomain<Value = V>>(
        &mut self,
        links: &[EarlyLink<'_, V>],
        transcript: &mut T,
        phases: &mut StreamPhases,
        stream: &mut Stream<'_>,
        domain: &mut D,
    ) -> Result<EarlyMembers<V>, BinaryJoltVerifierError>
    where
        V: Clone,
    {
        if self.partitions.len() != links.len() {
            return Err(error("Keccak early link inventory").into());
        }
        let mut early = EarlyMembers {
            addresses: Vec::new(),
            partitions: Vec::new(),
        };
        for (partition, link) in self.partitions.iter_mut().zip(links) {
            let draw = phases.with(stream, transcript, |t, v| partition.shape.draw_link(t, v))?;
            let [sent] = stream.values()?;
            domain.receive(&keccak_address_event(partition.shape.partition()));
            let address = domain.private(sent)?;
            transcript.append(&sent);
            early.push((partition, link), (address, None), draw, domain)?;
        }
        Ok(early)
    }

    pub(crate) fn finish_records<'v, E, D: StageDomain<Value = V>>(
        &mut self,
        (r_3, mut endpoints): (&[F128], &[Endpoint<E>]),
        outputs: impl ExactSizeIterator<Item = &'v [V]>,
        domain: &mut D,
    ) -> Result<(), BinaryJoltVerifierError> {
        if outputs.len() != self.partitions.len() {
            return Err(error("Keccak record output inventory").into());
        }
        for (partition, record) in self.partitions.iter_mut().zip(outputs) {
            let (draw, members) = partition
                .prepared
                .as_ref()
                .ok_or_else(|| error("Keccak record host not prepared"))?;
            let records = endpoints
                .split_off(..*members)
                .ok_or_else(|| error("Keccak record host endpoint inventory"))?;
            partition.endpoint = Some(partition.shape.finish_link(
                partition.geometry,
                r_3,
                draw,
                records,
                record,
                domain,
            )?);
        }
        if !endpoints.is_empty() {
            return Err(error("Keccak record host endpoint inventory").into());
        }
        Ok(())
    }

    pub fn finish(self) -> Result<RoutedClaims<V>, BinaryJoltVerifierError> {
        let mut claims = Vec::new();
        for partition in self.partitions {
            let endpoint = partition
                .endpoint
                .ok_or_else(|| error("Keccak record endpoint not completed"))?;
            claims.extend(endpoint);
        }
        let mut native = self
            .native
            .ok_or_else(|| error("Keccak GKR was not completed"))?;
        native.prepend_record_claims(claims);
        Ok(native)
    }
}
