//! The recorder and device see a flat batch. Keep the group lengths across
//! that boundary so fallback and publication can restore the same partition.

use super::BinaryProofState;
use crate::plane::DigitWord;
use crate::stages::hosted::device::{missing_completion, DeviceMemberTerminal, DevicePrefixExit};
use crate::stages::hosted::gf::{Forms, TakeForms};
use crate::stages::hosted::{HostedOutcome, HostedProver};
use binary_jolt_verifier::stages::router::cycles::{CycleMember, GatherReads};
use jolt_field::F128;
use jolt_kernels::ApplyState;
use jolt_sumcheck::SumcheckError;

type Members = Vec<Box<dyn HostedProver>>;

#[derive(Default)]
struct Queue {
    pending: Members,
    taken: usize,
    outcomes: Vec<HostedOutcome>,
}

// Each field appears once. The same order drives take, restore and publish.
macro_rules! host_queues {
    ($($(#[$doc:meta])* $host:ident $name:ident $field:ident { $($group:ident => $key:ident),+ }),+ $(,)?) => {
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        pub enum Host { $($host),+ }

        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        pub enum MemberGroup { $($($group),+),+ }

        $(
            $(#[$doc])*
            #[derive(Default)]
            struct $name { taken: Option<usize>, $($key: Queue),+ }
        )+

        #[derive(Default)]
        pub(super) struct HostQueues { product: Vec<Forms>, cycles: CycleQueue, $($field: $name),+ }

        impl HostQueues {
            fn group(&mut self, group: MemberGroup) -> &mut Queue {
                match group { $($(MemberGroup::$group => &mut self.$field.$key,)+)+ }
            }

            fn taken(&mut self, batch: Host) -> &mut Option<usize> {
                match batch { $(Host::$host => &mut self.$field.taken,)+ }
            }

            fn visit(&mut self, batch: Host, mut visit: impl FnMut(&mut Queue)) {
                match batch {
                    $(Host::$host => { $(visit(&mut self.$field.$key);)+ })+
                }
            }

            pub(super) fn has_pending(&self) -> bool {
                !self.product.is_empty() || self.cycles.has_pending()
                    $( $(|| !self.$field.$key.pending.is_empty())+ )+
            }
        }
    };
}

host_queues! {
    /// Transcript order matches OuterHosts, sparse checks before auxiliary.
    Outer OuterQueue outer { Sparse => sparse, Auxiliary => auxiliary, Products => products },
    /// The groups of `SlotsShape`, in its gather order.
    Slots SlotQueue slots {
        IntegerPrefix => integer, ProductPrefix => products, BigintPrefix => bigint,
        HashPrefix => hash, StraddlePrefix => straddle
    },
    /// Transcript order matches the bytecode `Shape`. M precedes binary and Xbigint precedes ports.
    Bytecode BytecodeQueue bytecode {
        Keccak => keccak, M => m, Binary => binary, Xbigint => xbigint, Ports => ports
    },
    /// The optional family is the sole member. Only growth defers its claim.
    Reduction ReduceQueue reduction { Family => family },
}

impl HostQueues {
    fn distribute<T>(
        &mut self,
        batch: Host,
        items: &mut Vec<T>,
        mut put: impl FnMut(&mut Queue, Vec<T>),
    ) -> Result<(), SumcheckError<F128>> {
        let taken = self.taken(batch);
        if *taken != Some(items.len()) {
            return Err(missing_completion("hosted batch member count"));
        }
        *taken = None;
        let mut items = items.drain(..);
        self.visit(batch, |queue| {
            let len = std::mem::take(&mut queue.taken);
            put(queue, items.by_ref().take(len).collect());
        });
        Ok(())
    }
}

impl<D: DigitWord> ApplyState<Forms> for BinaryProofState<D> {
    type Output = ();
    fn apply_state(&mut self, forms: Forms) {
        self.hosted.product.push(forms);
    }
}

impl<D: DigitWord> ApplyState<TakeForms> for BinaryProofState<D> {
    type Output = Vec<Forms>;
    fn apply_state(&mut self, _: TakeForms) -> Self::Output {
        std::mem::take(&mut self.hosted.product)
    }
}

pub struct HostMembers {
    pub group: MemberGroup,
    pub members: Members,
}

impl<D: DigitWord> ApplyState<HostMembers> for BinaryProofState<D> {
    type Output = ();
    fn apply_state(&mut self, request: HostMembers) {
        self.hosted
            .group(request.group)
            .pending
            .extend(request.members);
    }
}

/// Each group's queued members of a host, in its group order, as the
/// identity that the second field reads from a member.
pub struct QueuedMembers<I>(pub Host, pub fn(&dyn HostedProver) -> I);

impl<D: DigitWord, I> ApplyState<QueuedMembers<I>> for BinaryProofState<D> {
    type Output = Vec<Vec<I>>;
    fn apply_state(&mut self, QueuedMembers(batch, identity): QueuedMembers<I>) -> Self::Output {
        let mut groups = Vec::new();
        self.hosted.visit(batch, |queue| {
            groups.push(queue.pending.iter().map(|m| identity(m.as_ref())).collect());
        });
        groups
    }
}

/// A host accepts another take only after restore or publication, even for an empty batch.
pub struct TakeHosted(pub Host);

impl<D: DigitWord> ApplyState<TakeHosted> for BinaryProofState<D> {
    type Output = Result<Members, SumcheckError<F128>>;
    fn apply_state(&mut self, TakeHosted(batch): TakeHosted) -> Self::Output {
        if self.hosted.taken(batch).is_some() {
            return Err(missing_completion("hosted batch already taken"));
        }
        let mut members = Vec::new();
        self.hosted.visit(batch, |queue| {
            queue.taken = queue.pending.len();
            members.append(&mut queue.pending);
        });
        *self.hosted.taken(batch) = Some(members.len());
        #[cfg(any(test, feature = "test-utils"))]
        crate::stages::hosted::device::testing::observe(
            batch == Host::Outer,
            members.iter().map(Box::as_ref),
        );
        Ok(members)
    }
}

/// Returns an inspected batch to its original queues for CPU fallback.
pub struct RestoreHosted {
    pub batch: Host,
    pub members: Members,
}

impl<D: DigitWord> ApplyState<&mut RestoreHosted> for BinaryProofState<D> {
    type Output = Result<(), SumcheckError<F128>>;
    fn apply_state(&mut self, request: &mut RestoreHosted) -> Self::Output {
        self.hosted
            .distribute(request.batch, &mut request.members, |queue, mut members| {
                members.append(&mut queue.pending);
                queue.pending = members;
            })
    }
}

pub struct PublishHosted {
    pub batch: Host,
    pub outcomes: Vec<HostedOutcome>,
}

impl<D: DigitWord> ApplyState<PublishHosted> for BinaryProofState<D> {
    type Output = Result<(), SumcheckError<F128>>;
    fn apply_state(&mut self, mut request: PublishHosted) -> Self::Output {
        self.hosted
            .distribute(request.batch, &mut request.outcomes, |queue, outcomes| {
                queue.outcomes.extend(outcomes);
            })
    }
}

impl PublishHosted {
    /// Rebuilds the original outcomes from a device batch before publishing them.
    pub fn from_device(
        batch: Host,
        members: Members,
        batch_point: &[F128],
        terminals: Vec<DeviceMemberTerminal>,
        exit: Option<&DevicePrefixExit<'_>>,
    ) -> Result<Self, SumcheckError<F128>> {
        let outcomes = device_outcomes(members, batch_point, terminals, exit)?;
        Ok(Self { batch, outcomes })
    }
}

/// Rebuilds the original outcomes of a device batch's members, in order.
pub fn device_outcomes(
    members: Members,
    batch_point: &[F128],
    terminals: Vec<DeviceMemberTerminal>,
    exit: Option<&DevicePrefixExit<'_>>,
) -> Result<Vec<HostedOutcome>, SumcheckError<F128>> {
    if members.len() != terminals.len() {
        return Err(missing_completion("hosted batch terminal count"));
    }
    (terminals.into_iter().zip(members))
        .map(|(terminal, member)| terminal.complete(member, batch_point, exit))
        .collect()
}

pub struct TakeHostedOutcomes(pub MemberGroup);

impl<D: DigitWord> ApplyState<TakeHostedOutcomes> for BinaryProofState<D> {
    type Output = Vec<HostedOutcome>;
    fn apply_state(&mut self, TakeHostedOutcomes(group): TakeHostedOutcomes) -> Self::Output {
        std::mem::take(&mut self.hosted.group(group).outcomes)
    }
}

/// The `router.cycles` members with their verifier identities. The gather
/// may arrive before the links, so it waits in its own slot.
#[derive(Default)]
struct CycleQueue {
    ports: Vec<(CycleMember, Box<dyn HostedProver>)>,
    gather: Option<(GatherReads, Box<dyn HostedProver>)>,
    straddles: Vec<(CycleMember, Box<dyn HostedProver>)>,
    pieces: Option<Pieces>,
}

/// The gather's point and each source's piece until its consumer takes it.
type Pieces = (Vec<F128>, [Option<Vec<F128>>; 3]);

impl CycleQueue {
    fn has_pending(&self) -> bool {
        !self.ports.is_empty() || self.gather.is_some() || !self.straddles.is_empty()
    }
}

/// `router.cycles` members in hosting order with their identities, and the
/// joined gather's reads exactly when the gather is among them. Only the
/// registration sites in this crate pair a member with its identity; callers
/// elsewhere can read the pairs and restore the whole queue, not split it.
pub struct CycleMembers {
    identities: Vec<CycleMember>,
    members: Members,
    reads: Option<GatherReads>,
}

impl CycleMembers {
    pub(crate) fn new(
        entries: impl IntoIterator<Item = (CycleMember, Box<dyn HostedProver>)>,
        reads: Option<GatherReads>,
    ) -> Self {
        let (identities, members) = entries.into_iter().unzip();
        Self {
            identities,
            members,
            reads,
        }
    }

    pub fn identities(&self) -> &[CycleMember] {
        &self.identities
    }

    pub fn members(&self) -> &[Box<dyn HostedProver>] {
        &self.members
    }

    pub fn reads(&self) -> Option<&GatherReads> {
        self.reads.as_ref()
    }

    /// The members and the gather's reads, after the caller checked the
    /// identities. Nothing outside this crate can pair them again.
    pub fn into_members(self) -> (Members, Option<GatherReads>) {
        (self.members, self.reads)
    }
}

/// Queues `router.cycles` members by identity; a fallback restores a taken batch with it.
pub struct HostCycles(pub CycleMembers);

impl<D: DigitWord> ApplyState<HostCycles> for BinaryProofState<D> {
    type Output = Result<(), SumcheckError<F128>>;
    fn apply_state(&mut self, HostCycles(mut queued): HostCycles) -> Self::Output {
        let queue = &mut self.hosted.cycles;
        for (identity, member) in queued.identities.into_iter().zip(queued.members) {
            match identity {
                CycleMember::Flag(_) | CycleMember::Class(_) => {
                    queue.ports.push((identity, member));
                }
                CycleMember::Straddle(_) => queue.straddles.push((identity, member)),
                CycleMember::Gather => match (queued.reads.take(), &queue.gather) {
                    (Some(reads), None) => queue.gather = Some((reads, member)),
                    _ => return Err(missing_completion("router cycle gather")),
                },
            }
        }
        match queued.reads {
            Some(_) => Err(missing_completion("router cycle gather")),
            None => Ok(()),
        }
    }
}

pub struct TakeCycles;

impl<D: DigitWord> ApplyState<TakeCycles> for BinaryProofState<D> {
    type Output = CycleMembers;
    fn apply_state(&mut self, _: TakeCycles) -> Self::Output {
        let queue = &mut self.hosted.cycles;
        let (reads, gather) = queue.gather.take().unzip();
        let gather = gather.map(|member| (CycleMember::Gather, member));
        let ports = std::mem::take(&mut queue.ports).into_iter();
        let members =
            CycleMembers::new(ports.chain(gather).chain(queue.straddles.drain(..)), reads);
        #[cfg(any(test, feature = "test-utils"))]
        crate::stages::hosted::device::testing::observe(
            false,
            members.members.iter().map(Box::as_ref),
        );
        members
    }
}

/// The joined gather's source in [`GatherReads::split`] order.
#[derive(Clone, Copy)]
pub(crate) enum GatherSource {
    Integer,
    Bigint,
    Scalar,
}

/// Publishes the joined gather's point and its fields split by source.
pub(crate) struct PublishGather {
    pub point: Vec<F128>,
    pub pieces: [Vec<F128>; 3],
}

impl<D: DigitWord> ApplyState<PublishGather> for BinaryProofState<D> {
    type Output = ();
    fn apply_state(&mut self, request: PublishGather) {
        self.hosted.cycles.pieces = Some((request.point, request.pieces.map(Some)));
    }
}

/// One source's piece of the gather's fields, with the gather's point.
pub(crate) struct TakeGatherPiece(pub GatherSource);

impl<D: DigitWord> ApplyState<TakeGatherPiece> for BinaryProofState<D> {
    type Output = Option<(Vec<F128>, Vec<F128>)>;
    fn apply_state(&mut self, TakeGatherPiece(source): TakeGatherPiece) -> Self::Output {
        let (point, pieces) = self.hosted.cycles.pieces.as_mut()?;
        Some((point.clone(), pieces[source as usize].take()?))
    }
}
