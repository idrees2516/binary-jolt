//! Common prefix for independently transported Binary Jolt proofs and program keys.

use crate::{
    admission::descriptor::DomainError, commitment::ByteSink, error::ProofDecodeError,
    key::FamilyEntry,
};
use binary_jolt_arith::family::capacity::{
    Declared, RecordEntries, RecordEntry, RecordType, Reservation, Reservations,
};
use core::iter::{Flatten, Take};
use core::slice::Iter;
use thiserror::Error;

pub const FORMAT_EPOCH: u32 = 1;
pub const PREFIX_BYTES: usize = 9;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Error)]
pub enum FormatError {
    #[error("truncated format header")]
    Truncated,
    #[error("wrong object magic")]
    WrongMagic,
    #[error("wrong format epoch {received}, expected {expected}")]
    WrongEpoch { expected: u32, received: u32 },
    #[error("unknown object kind {0}")]
    UnknownKind(u8),
    #[error("object kind {0} is outside the trusted route")]
    DisallowedKind(u8),
    #[error("unsupported protocol policy")]
    UnsupportedPolicy,
}

pub(crate) fn read_epoch(bytes: &[u8]) -> Result<&[u8], FormatError> {
    let (epoch, rest) = bytes.split_first_chunk().ok_or(FormatError::Truncated)?;
    let received = u32::from_le_bytes(*epoch);
    if received != FORMAT_EPOCH {
        return Err(FormatError::WrongEpoch {
            expected: FORMAT_EPOCH,
            received,
        });
    }
    Ok(rest)
}

fn write_prefix(out: &mut Vec<u8>, magic: &[u8; 4], epoch: u32, kind: u8) {
    out.extend_from_slice(magic);
    out.extend_from_slice(&epoch.to_le_bytes());
    out.push(kind);
}

macro_rules! kinds {
    ($name:ident, $magic:literal, $($kind:ident = $id:literal),+ $(,)?) => {
        #[repr(u8)]
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        pub enum $name { $($kind = $id),+ }

        impl $name {
            pub fn write(self, out: &mut Vec<u8>) {
                write_prefix(out, $magic, FORMAT_EPOCH, self as u8);
            }

            pub fn inspect(bytes: &[u8]) -> Result<(Self, &[u8]), FormatError> {
                let (magic, bytes) = bytes.split_first_chunk::<4>().ok_or(FormatError::Truncated)?;
                if magic != $magic {
                    return Err(FormatError::WrongMagic);
                }
                let (id, payload) = read_epoch(bytes)?.split_first().ok_or(FormatError::Truncated)?;
                let kind = match *id {
                    $($id => Self::$kind,)+
                    other => return Err(FormatError::UnknownKind(other)),
                };
                Ok((kind, payload))
            }

            pub fn read(self, bytes: &[u8]) -> Result<&[u8], FormatError> {
                let (kind, payload) = Self::inspect(bytes)?;
                if kind != self {
                    return Err(FormatError::DisallowedKind(kind as u8));
                }
                Ok(payload)
            }
        }
    };
}

kinds!(
    ProofKind,
    b"BJPF",
    // The aggregate lane's batch proofs: the aggproof statement's digest
    // rides the transport, the walks' proof behind it. No verifier route
    // admits it yet — the admission surface stays closed until the
    // on-chain settlement verifier lands — but the format can carry it.
    Aggregate = 1,
    RegisteredNative = 2,
    Integer = 3,
    Bigint = 4,
    StagedNative = 5,
    Arithmetic = 6,
    Advised = 7,
    ZkExecution = 8,
);
kinds!(KeyKind, b"BJKY", Registered = 2);

/// Staged and split native headers carry only native declarations. Their integer records
/// come from the checked context. Arithmetic headers have no block.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum RecordBlock {
    All,
    Flags,
}

pub(crate) struct PendingRecords<E = RecordEntry>([Option<E>; RecordType::COUNT], u8);

impl<E: Declared> PendingRecords<E> {
    pub(crate) fn iter(&self) -> impl Iterator<Item = &E> {
        self.into_iter()
    }

    pub(crate) fn finish(self) -> Result<RecordEntries<E>, ProofDecodeError> {
        RecordEntries::new(self.iter().copied()).map_err(|_| ProofDecodeError::ProofShape)
    }
}

impl<'a, E> IntoIterator for &'a PendingRecords<E> {
    type Item = &'a E;
    type IntoIter = Flatten<Take<Iter<'a, Option<E>>>>;

    fn into_iter(self) -> Self::IntoIter {
        self.0.iter().take(usize::from(self.1)).flatten()
    }
}

/// Reads `byte(n)` with `n` at most `max`, then `n` entries in strictly
/// increasing ID order, each through `read` with the order and `enabled`
/// filter applied.
fn read_list<E: Declared>(
    bytes: &mut &[u8],
    mut read: impl FnMut(&mut &[u8], &dyn Fn(RecordType) -> bool) -> Result<E, ProofDecodeError>,
    enabled: impl Fn(RecordType) -> bool,
    max: usize,
    mut check: impl FnMut(E) -> Result<(), ProofDecodeError>,
) -> Result<PendingRecords<E>, ProofDecodeError> {
    let (&len, rest) = bytes.split_first().ok_or(ProofDecodeError::Truncated)?;
    let mut records = PendingRecords([None; RecordType::COUNT], len);
    let slots = records
        .0
        .get_mut(..usize::from(len))
        .filter(|_| usize::from(len) <= max)
        .ok_or(ProofDecodeError::ProofShape)?;
    *bytes = rest;
    let mut previous = None;
    for slot in slots.iter_mut() {
        let entry = read(bytes, &|ty| {
            previous.is_none_or(|id| ty.id() > id) && enabled(ty)
        })?;
        check(entry)?;
        previous = Some(entry.reservation().ty().id());
        *slot = Some(entry);
    }
    Ok(records)
}

fn read_reservation(
    bytes: &mut &[u8],
    enabled: impl FnOnce(RecordType) -> bool,
) -> Result<Reservation, ProofDecodeError> {
    let (&id, rest) = bytes.split_first().ok_or(ProofDecodeError::Truncated)?;
    let ty = RecordType::from_id(id).ok_or(ProofDecodeError::ProofShape)?;
    if !enabled(ty) {
        return Err(ProofDecodeError::ProofShape);
    }
    *bytes = rest;
    let (capacity, rest) = rest
        .split_first_chunk()
        .ok_or(ProofDecodeError::Truncated)?;
    let reservation = Reservation::new(ty, u32::from_le_bytes(*capacity))
        .map_err(|_| ProofDecodeError::ProofShape)?;
    *bytes = rest;
    Ok(reservation)
}

/// Reads a zero-knowledge reservation list: `byte(n)` with `n` at most the
/// number of enabled types, then `byte(id) || LE32(capacity)` per entry, with
/// no live counts. On an error `bytes` starts at the field that failed.
pub fn read_reservations(
    bytes: &mut &[u8],
    enabled: impl Fn(RecordType) -> bool,
) -> Result<Reservations, ProofDecodeError> {
    let max = (0..=u8::MAX)
        .filter_map(RecordType::from_id)
        .filter(|&ty| enabled(ty))
        .count();
    read_list(
        bytes,
        |bytes, ok| read_reservation(bytes, ok),
        enabled,
        max,
        |_| Ok(()),
    )?
    .finish()
}

impl RecordBlock {
    fn entries<E: Declared>(self, records: &RecordEntries<E>) -> impl Iterator<Item = &E> + Clone {
        records
            .iter()
            .filter(move |entry| self == Self::All || !entry.reservation().ty().is_integer())
    }

    pub fn encoded_len(self, records: &RecordEntries) -> usize {
        1 + self
            .entries(records)
            .map(|entry| if entry.count().is_some() { 9 } else { 5 })
            .sum::<usize>()
    }

    pub fn write<E: Declared>(self, records: &RecordEntries<E>, out: &mut impl ByteSink) {
        let entries = self.entries(records);
        const _: () = assert!(RecordType::COUNT <= u8::MAX as usize);
        out.append(&[entries.clone().count() as u8]);
        for &entry in entries {
            let reservation = entry.reservation();
            out.append(&[reservation.ty().id()]);
            out.append(&reservation.capacity().to_le_bytes());
            if let Some(count) = entry.live_count() {
                out.append(&count.to_le_bytes());
            }
        }
    }

    /// A staged proof must match the flag projection of its checked context.
    /// Compare as we read so the verifier need not allocate another entry list.
    pub fn read_bound<'a>(
        self,
        bytes: &'a [u8],
        context: &RecordEntries,
    ) -> Result<&'a [u8], ProofDecodeError> {
        let (&len, mut rest) = bytes.split_first().ok_or(ProofDecodeError::Truncated)?;
        let entries = self.entries(context);
        if usize::from(len) != entries.clone().count() {
            return Err(DomainError::Declarations.into());
        }
        for expected in entries {
            if self.read_entry(&mut rest, |ty| ty == expected.ty())? != *expected {
                return Err(DomainError::Declarations.into());
            }
        }
        Ok(rest)
    }

    /// Reads the sparse prefix. The enclosing header checks the remaining
    /// fields and the stream boundary.
    pub fn read<'a>(
        self,
        bytes: &'a [u8],
        families: &[FamilyEntry],
    ) -> Result<(RecordEntries, &'a [u8]), ProofDecodeError> {
        let mut rest = bytes;
        let records = self
            .read_checked(
                &mut rest,
                |ty| {
                    families
                        .iter()
                        .any(|family| family.kind == ty.family().code())
                },
                |_| Ok(()),
            )?
            .finish()?;
        if !FamilyEntry::admit_records(families, &records) {
            return Err(DomainError::Declarations.into());
        }
        Ok((records, rest))
    }

    pub(crate) fn read_checked(
        self,
        bytes: &mut &[u8],
        enabled: impl Fn(RecordType) -> bool,
        check: impl FnMut(RecordEntry) -> Result<(), ProofDecodeError>,
    ) -> Result<PendingRecords, ProofDecodeError> {
        read_list(
            bytes,
            |bytes, ok| self.read_entry(bytes, ok),
            enabled,
            RecordType::COUNT,
            check,
        )
    }

    fn read_entry(
        self,
        bytes: &mut &[u8],
        enabled: impl FnOnce(RecordType) -> bool,
    ) -> Result<RecordEntry, ProofDecodeError> {
        let reservation = read_reservation(bytes, |ty| {
            !(self == Self::Flags && ty.is_integer()) && enabled(ty)
        })?;
        let ty = reservation.ty();
        let (count, tail) = if ty.has_count() {
            let (count, tail) = bytes
                .split_first_chunk()
                .ok_or(ProofDecodeError::Truncated)?;
            (Some(u32::from_le_bytes(*count)), tail)
        } else {
            (None, *bytes)
        };
        let entry = RecordEntry::new(ty, reservation.capacity(), count)
            .map_err(|_| ProofDecodeError::ProofShape)?;
        *bytes = tail;
        Ok(entry)
    }
}

#[cfg(test)]
#[path = "format_tests.rs"]
mod tests;
