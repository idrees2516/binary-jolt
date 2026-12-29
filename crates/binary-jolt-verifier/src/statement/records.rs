//! Conversion at the boundary with placement engines that still take domain exponents.
use super::*;
use crate::{admission::descriptor::DomainError, bitz::bigint::BigintHeader};
use binary_jolt_arith::family::capacity::{
    Declared, RecordEntries, RecordEntry, RecordType, Reservation, Reservations,
};
use std::borrow::Cow;

/// The slot projection remains for schedules and pinned images. Only the
/// original declarations distinguish different classes of the same height.
#[derive(Clone, Copy)]
pub(crate) struct NativeRecords<'a> {
    pub exponents: &'a [u8],
    pub entries: Option<Entries<'a>>,
}

/// Borrowed declarations, read by admission for their capacities only.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Entries<'a> {
    Clear(&'a RecordEntries),
    #[cfg(any(test, feature = "shape-replay"))]
    Reserved(&'a Reservations),
}

impl Entries<'_> {
    pub(crate) fn flags(self) -> Flags {
        match self {
            Self::Clear(records) => Flags::from_records(records),
            #[cfg(any(test, feature = "shape-replay"))]
            Self::Reserved(records) => Flags::from_records(records),
        }
    }

    pub(crate) fn family_capacity(self, family: FamilyKind) -> u64 {
        match self {
            Self::Clear(records) => records.family_capacity(family),
            #[cfg(any(test, feature = "shape-replay"))]
            Self::Reserved(records) => records.family_capacity(family),
        }
    }
}

/// The declarations bound to a checked context: clear entries with their live
/// counts, or reservations whose counted classes carry none.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Declarations {
    Clear(Arc<RecordEntries>),
    #[cfg(any(test, feature = "shape-replay"))]
    Reserved(Arc<Reservations>),
}

impl Declarations {
    pub(super) fn entries(&self) -> Entries<'_> {
        match self {
            Self::Clear(records) => Entries::Clear(records),
            #[cfg(any(test, feature = "shape-replay"))]
            Self::Reserved(records) => Entries::Reserved(records),
        }
    }

    /// The clear entries. Reservations have no live counts to give.
    #[cfg_attr(
        not(any(test, feature = "shape-replay")),
        expect(
            clippy::unnecessary_wraps,
            reason = "only the shape path binds reservations, which have no clear form"
        )
    )]
    pub(crate) fn clear(&self) -> Result<&Arc<RecordEntries>, BinaryJoltVerifierError> {
        match self {
            Self::Clear(records) => Ok(records),
            #[cfg(any(test, feature = "shape-replay"))]
            Self::Reserved(_) => Err(BinaryJoltVerifierError::HiddenValue {
                check: "live record counts",
            }),
        }
    }
}

/// An entry type of the declarations that a header binds.
pub(crate) trait HeaderEntry: Declared {
    fn declarations(records: Arc<RecordEntries<Self>>) -> Declarations;
    /// The view that admission reads.
    fn entries(records: &RecordEntries<Self>) -> Entries<'_>;
}

impl HeaderEntry for RecordEntry {
    fn declarations(records: Arc<RecordEntries>) -> Declarations {
        Declarations::Clear(records)
    }
    fn entries(records: &RecordEntries) -> Entries<'_> {
        Entries::Clear(records)
    }
}

#[cfg(any(test, feature = "shape-replay"))]
impl HeaderEntry for Reservation {
    /// A list without counted classes is its own clear form.
    fn declarations(records: Arc<Reservations>) -> Declarations {
        let clear = (records.iter()).map(|r| RecordEntry::new(r.ty(), r.capacity(), None));
        match clear
            .collect::<Result<Vec<_>, _>>()
            .and_then(RecordEntries::new)
        {
            Ok(clear) => Declarations::Clear(Arc::new(clear)),
            Err(_) => Declarations::Reserved(records),
        }
    }
    /// Straddle tiles come from capacities.
    fn entries(records: &Reservations) -> Entries<'_> {
        Entries::Reserved(records)
    }
}

impl<'a> From<&'a [u8]> for NativeRecords<'a> {
    fn from(exponents: &'a [u8]) -> Self {
        Self {
            exponents,
            entries: None,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct Flags([u32; RecordType::COUNT]);

impl Default for Flags {
    fn default() -> Self {
        Self([0; RecordType::COUNT])
    }
}

fn flag_id(kind: u16, slot: usize) -> Option<usize> {
    match FamilyKind::from_code(kind)? {
        FamilyKind::GfMultiply => Some(0),
        FamilyKind::Keccak => Some(1 + slot),
        FamilyKind::CarrylessMultiply => Some(3),
        FamilyKind::StraddleLoad => Some(4),
        FamilyKind::StraddleStore => Some(5),
        FamilyKind::IntegerM | FamilyKind::Bigint | FamilyKind::Trap | FamilyKind::Rmw => None,
    }
}

impl Flags {
    /// Heights alone cannot distinguish a split across multiple classes.
    pub(crate) fn is_partial(&self) -> bool {
        self.0
            .iter()
            .enumerate()
            .any(|(id, &b)| b != 0 && (id >= 6 || !b.is_power_of_two()))
    }

    pub(crate) fn from_slots(
        slots: impl Iterator<Item = (FamilyEntry, u8)>,
    ) -> Result<Self, ProofDecodeError> {
        let mut flags = Self::default();
        let mut previous = None;
        for (entry, exponent) in slots {
            let slot = usize::from(previous == Some(entry.kind));
            previous = Some(entry.kind);
            if let Some(n) = exponent.checked_sub(1) {
                let id = flag_id(entry.kind, slot).ok_or(DomainError::Declarations)?;
                *flags.0.get_mut(id).ok_or(DomainError::Declarations)? = 1u32
                    .checked_shl(u32::from(n))
                    .ok_or(DomainError::Declarations)?;
            }
        }
        Ok(flags)
    }

    pub(crate) fn from_records<'a, E: Declared + 'a>(
        records: impl IntoIterator<Item = &'a E>,
    ) -> Self {
        let mut flags = Self::default();
        let reservations = records.into_iter().map(|entry| entry.reservation());
        for entry in reservations.filter(|entry| !entry.ty().is_integer()) {
            if let Some(slot) = flags.0.get_mut(usize::from(entry.ty().id())) {
                *slot = entry.capacity();
            }
        }
        flags
    }

    pub(super) fn capacity(&self, kind: u16, slot: usize) -> u64 {
        let Some(id) = flag_id(kind, slot) else {
            return 0;
        };
        if kind == FamilyKind::Keccak.code() {
            return self.0.get(id).copied().map_or(0, u64::from);
        }
        self.0
            .iter()
            .enumerate()
            .filter_map(|(i, &capacity)| {
                (capacity != 0 && RecordType::from_id(i as u8)?.family().code() == kind)
                    .then_some(u64::from(capacity))
            })
            .sum()
    }

    pub(super) fn dyadic_tables(&self) -> bool {
        (0..6).filter_map(RecordType::from_id).all(|ty| {
            let slot = if let RecordType::Keccak(partition) = ty {
                partition.index()
            } else {
                0
            };
            let cap = self.capacity(ty.family().code(), slot);
            cap == 0 || cap.is_power_of_two()
        })
    }

    pub(crate) fn exponent(&self, kind: u16, slot: usize) -> u8 {
        let capacity = self.capacity(kind, slot);
        if capacity == 0 {
            return 0;
        }
        (capacity - 1).bit_width() as u8 + 1
    }

    #[cfg(test)]
    pub(crate) fn entries(
        self,
        counts: &BigintHeader,
        capacities: &BigintHeader,
    ) -> Result<RecordEntries, ProofDecodeError> {
        self.with_arithmetic(counts, capacities, None)
    }

    /// Each type in ID order with its capacity, integer ones from `capacities`.
    fn capacities(
        self,
        capacities: &BigintHeader,
    ) -> impl Iterator<Item = Option<(RecordType, u32)>> + '_ {
        let mut integer = capacities.integer_counts.iter().chain(&capacities.counts);
        (self.0.into_iter().enumerate()).map(move |(id, native)| {
            let ty = RecordType::from_id(id as u8)?;
            let capacity = if ty.is_integer() {
                (*integer.next()?).try_into().ok()?
            } else {
                native
            };
            Some((ty, capacity))
        })
    }

    /// The capacities alone, for the checks that read no live count.
    pub(crate) fn reservations(
        self,
        capacities: &BigintHeader,
    ) -> Result<Reservations, ProofDecodeError> {
        let entries = (self.capacities(capacities))
            .filter(|class| !matches!(class, Some((_, 0))))
            .map(|class| class.and_then(|(ty, capacity)| Reservation::new(ty, capacity).ok()));
        (entries.collect::<Option<Vec<_>>>())
            .and_then(|entries| Reservations::new(entries).ok())
            .ok_or_else(|| DomainError::Declarations.into())
    }

    fn with_arithmetic(
        self,
        counts: &BigintHeader,
        capacities: &BigintHeader,
        original: Option<&Declarations>,
    ) -> Result<RecordEntries, ProofDecodeError> {
        #[cfg(test)]
        crate::proof::header_probe::record_reconstruction();
        let clear = original.map(Declarations::clear).transpose();
        let original = clear.map_err(|_| ProofDecodeError::ProofShape)?;
        let mut live = counts.integer_counts.iter().chain(&counts.counts);
        let mut entries = Vec::new();
        for class in self.capacities(capacities) {
            let (ty, capacity) = class.ok_or(DomainError::Declarations)?;
            let live = if ty.is_integer() {
                Some(*live.next().ok_or(DomainError::Declarations)?)
            } else {
                let count = original
                    .and_then(|records| records.get(ty))
                    .and_then(|entry| entry.count());
                ty.has_count()
                    .then_some(u64::from(count.unwrap_or(capacity)))
            };
            if capacity != 0 || live.is_some_and(|count| count != 0) {
                entries.push(
                    RecordEntry::new(
                        ty,
                        capacity,
                        live.map(u32::try_from)
                            .transpose()
                            .map_err(|_| DomainError::Declarations)?,
                    )
                    .map_err(|_| DomainError::Declarations)?,
                );
            }
        }
        RecordEntries::new(entries).map_err(|_| DomainError::Declarations.into())
    }
}

impl FamilyDescriptor {
    pub(crate) fn live_counts(&self) -> BigintHeader {
        BigintHeader {
            integer_counts: self
                .integer
                .as_ref()
                .map(|m| *m.counts())
                .unwrap_or_default(),
            counts: self
                .bigint
                .as_ref()
                .map(|b| *b.counts())
                .unwrap_or_default(),
        }
    }

    pub(crate) fn flags(&self) -> Result<Flags, ProofDecodeError> {
        if let Some(flags) = self.partial_flags {
            return Ok(flags);
        }
        self.declarations.as_ref().map_or_else(
            || Flags::from_slots(self.families.iter().copied()),
            |declarations| Ok(declarations.entries().flags()),
        )
    }

    fn placed_capacities(&self) -> Result<BigintHeader, ProofDecodeError> {
        if self.bigint.is_some() {
            return self.bigint_capacities();
        }
        Ok(BigintHeader {
            counts: Default::default(),
            integer_counts: self
                .integer
                .as_ref()
                .map(|m| *m.capacities())
                .unwrap_or_default(),
        })
    }

    /// The bound reservations of a shape header, which carry no live counts.
    #[cfg(any(test, feature = "shape-replay"))]
    pub(crate) fn reservations(&self) -> Option<&Reservations> {
        match self.declarations.as_ref()? {
            Declarations::Reserved(records) => Some(records),
            Declarations::Clear(_) => None,
        }
    }

    fn clear_declarations(&self) -> Option<&RecordEntries> {
        let clear = self.declarations.as_ref().map(Declarations::clear);
        clear.and_then(Result::ok).map(Arc::as_ref)
    }

    fn placed_records(&self) -> Result<RecordEntries, ProofDecodeError> {
        self.flags()?.with_arithmetic(
            &self.live_counts(),
            &self.placed_capacities()?,
            self.declarations.as_ref(),
        )
    }

    /// Keep native capacities and counts when arithmetic placement changes.
    /// Reservations carry no count to keep, and placement cannot change them.
    pub(crate) fn refresh_records(&mut self) -> Result<(), ProofDecodeError> {
        if self.clear_declarations().is_some() {
            self.bind_records(Declarations::Clear(Arc::new(self.placed_records()?)));
        }
        Ok(())
    }

    fn bind_records(&mut self, records: Declarations) {
        if let Some(registration) = &mut self.registration {
            registration.placement_digest = None;
        }
        self.declarations = Some(records);
    }

    /// Reconstruct a producer declaration when the caller only supplied geometry.
    /// Reservations without live counts have none.
    pub fn records(&self) -> Result<Cow<'_, RecordEntries>, ProofDecodeError> {
        if self.declarations.is_some() {
            let clear = self
                .clear_declarations()
                .ok_or(ProofDecodeError::ProofShape)?;
            return Ok(Cow::Borrowed(clear));
        }
        self.placed_records().map(Cow::Owned)
    }
}

impl<S: BitsCommitmentScheme> CheckedInputs<'_, S> {
    /// Bind a census to the geometry admitted for its capacities. Legacy
    /// callers that do not yet retain raw flag counts can omit this step.
    pub fn with_record_entries(
        mut self,
        entries: RecordEntries,
    ) -> Result<Self, BinaryJoltVerifierError> {
        if let Some(declarations) = &self.families.declarations {
            let bound = declarations.clear()?.as_ref();
            if bound == &entries {
                return Ok(self);
            }
            let geometry = |e: &RecordEntry| (e.ty(), e.capacity());
            if !bound.iter().map(geometry).eq(entries.iter().map(geometry)) {
                return Err(BinaryJoltVerifierError::InvalidHeader(
                    DomainError::Declarations,
                ));
            }
        }
        let row = self
            .admitted_registration()
            .ok_or(DomainError::NotAdmitted)?;
        row.check_capacities(self.trace_exponent().get(), &entries)
            .map_err(BinaryJoltVerifierError::InvalidHeader)?;
        if Flags::from_records(&entries) != self.families.flags()? {
            return Err(BinaryJoltVerifierError::InvalidHeader(
                DomainError::Declarations,
            ));
        }
        let placed = self.families.live_counts();
        let capacities = self.families.placed_capacities()?;
        let mut live = placed;
        let mut entries_by_id = entries.iter().filter(|e| e.ty().is_integer());
        for (index, (slot, &b)) in live
            .integer_counts
            .iter_mut()
            .chain(&mut live.counts)
            .zip(capacities.integer_counts.iter().chain(&capacities.counts))
            .enumerate()
        {
            if b == 0 {
                continue;
            }
            let entry = entries_by_id
                .next()
                .filter(|e| usize::from(e.ty().id()) == 6 + index && u64::from(e.capacity()) == b)
                .ok_or(BinaryJoltVerifierError::InvalidHeader(
                    DomainError::Declarations,
                ))?;
            *slot = u64::from(entry.count().ok_or(ProofDecodeError::ProofShape)?);
        }
        if entries_by_id.next().is_some() {
            return Err(BinaryJoltVerifierError::InvalidHeader(
                DomainError::Declarations,
            ));
        }
        if live != placed {
            self.preprocessing.check_bigint_single(
                row,
                self.statement,
                self.trace_exponent(),
                &live,
                true,
            )?;
            self = self.bind_shape_counts(&live, &capacities)?;
        }
        self.bind_records(Declarations::Clear(Arc::new(entries)))?;
        Ok(self)
    }

    /// The declared capacities, under either declaration form.
    pub fn declared_capacities(&self) -> Result<Cow<'_, Reservations>, ProofDecodeError> {
        #[cfg(any(test, feature = "shape-replay"))]
        if let Some(reserved) = self.families.reservations() {
            return Ok(Cow::Borrowed(reserved));
        }
        Ok(Cow::Owned(self.records()?.reservations()))
    }

    /// The declarations under either form: clear entries with their live
    /// counts, or reservations.
    pub(crate) fn entries(&self) -> Result<Entries<'_>, ProofDecodeError> {
        #[cfg(any(test, feature = "shape-replay"))]
        if let Some(reserved) = self.families.reservations() {
            return Ok(Entries::Reserved(reserved));
        }
        self.records().map(Entries::Clear)
    }

    /// The clear declarations. Reservations without live counts have none.
    pub fn records(&self) -> Result<&RecordEntries, ProofDecodeError> {
        if self.families.declarations.is_some() {
            return (self.families.clear_declarations()).ok_or(ProofDecodeError::ProofShape);
        }
        self.records
            .get_or_init(|| self.families.placed_records())
            .as_ref()
            .map_err(Clone::clone)
    }

    pub(super) fn check_producer_capacities(
        &self,
        row: &RegistrationDescriptor,
        header: &BigintHeader,
    ) -> Result<(), BinaryJoltVerifierError> {
        let records = self
            .producer_records(header)
            .map_err(|_| DomainError::Declarations)?;
        row.check_capacities(self.trace_exponent().get(), &records)
            .map_err(BinaryJoltVerifierError::InvalidHeader)
    }

    pub(crate) fn producer_records(
        &self,
        counts: &BigintHeader,
    ) -> Result<RecordEntries, ProofDecodeError> {
        self.families
            .flags()?
            .with_arithmetic(counts, counts, self.families.declarations.as_ref())
    }

    pub(crate) fn bind_records(
        &mut self,
        records: Declarations,
    ) -> Result<(), BinaryJoltVerifierError> {
        self.families.bind_records(records);
        if self.families.straddle_records().iter().any(Option::is_some) {
            self.refresh_straddle_tiles()?;
        }
        Ok(())
    }
}
