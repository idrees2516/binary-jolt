use binary_jolt_pcs::backend::TerminalFold;

use super::super::launch::ScalarPass;
use super::{
    backend, blocks_for, bridge, bytes, fields, geometry, refuse, ArenaLaunch, Failure, FoldPlace,
    FoldedWhirError, LevelZeroFold, Stream, WhirArena,
};

/// Scalar folds of a bridge, an induced level or the terminal proof values.
pub(in crate::device::whir) struct ScalarFold {
    place: FoldPlace,
    len: u64,
    rounds: usize,
    completed: usize,
}

impl ScalarFold {
    pub(in crate::device::whir) fn prepare_zero(
        stream: &Stream,
        arena: &WhirArena,
        request: &LevelZeroFold,
    ) -> Result<(Self, Vec<ArenaLaunch>), Failure> {
        let (place, launch) = bridge(stream, arena, request)?;
        Ok((
            Self::new(place, request.message_len() as u64, request.rounds())?,
            vec![launch],
        ))
    }

    pub(in crate::device::whir) fn new(
        place: FoldPlace,
        len: u64,
        rounds: usize,
    ) -> Result<Self, Failure> {
        if !len.is_power_of_two() || rounds >= len.ilog2() as usize {
            return refuse(FoldedWhirError::Geometry);
        }
        Ok(Self {
            place,
            len,
            rounds,
            completed: 0,
        })
    }

    pub(in crate::device::whir) fn rounds(&self) -> usize {
        self.rounds
    }

    pub(in crate::device::whir) fn closing_window(&self) -> bool {
        self.rounds == self.len.ilog2() as usize
    }

    fn input(&self) -> (u64, u64) {
        self.completed
            .checked_sub(1)
            .map_or(self.place.first, |at| self.place.targets[at % 2])
    }

    pub(in crate::device::whir) fn passes(
        &self,
        arena: &WhirArena,
        bind: bool,
    ) -> Result<Vec<ArenaLaunch>, Failure> {
        let banks = &arena.banks;
        let len = self.len >> self.completed;
        let fused = bind && self.completed + 1 < self.rounds;
        let blocks = blocks_for(if fused { len / 4 } else { len / 2 }).map_err(geometry)?;
        let partials = if blocks == 1 {
            banks.record
        } else {
            banks.partials
        };
        let pass = if bind {
            ScalarPass::Fold {
                output: self.place.targets[self.completed % 2],
                challenge: banks.params,
                partials: fused.then_some(partials),
            }
        } else {
            ScalarPass::Coefficients { partials }
        };
        let (message, weight) = self.input();
        let launch = ArenaLaunch::Scalar {
            message,
            from_rows: self.completed == 0 && self.place.from_rows,
            weight,
            pass,
            len,
            blocks,
        };
        let reduce = ArenaLaunch::ScalarReduce {
            partials,
            record: banks.record,
            blocks,
        };
        let records = pass.partials().is_some();
        let launches = [launch, reduce];
        let launches = &launches[..=usize::from(records && blocks > 1)];
        arena.admit(launches).map_err(backend)?;
        Ok(launches.to_vec())
    }

    pub(in crate::device::whir) fn next(
        &mut self,
        arena: &WhirArena,
    ) -> Result<Vec<ArenaLaunch>, Failure> {
        if self.completed >= self.rounds
            || (self.closing_window() && self.completed + 1 == self.rounds)
        {
            return refuse(FoldedWhirError::Geometry);
        }
        let launches = self.passes(arena, true)?;
        self.completed += 1;
        Ok(launches)
    }

    pub(in crate::device::whir) fn finish_kept(
        &self,
        arena: &WhirArena,
    ) -> Result<((u64, u64), usize), Failure> {
        if self.completed != self.rounds {
            return refuse(FoldedWhirError::Geometry);
        }
        let pair = self.input();
        let banks = &arena.banks;
        let len = usize::try_from(self.len >> self.completed).map_err(geometry)?;
        let byte_len = bytes(len, 16).map_err(backend)?;
        let source = if self.completed == 0 && self.place.from_rows {
            arena.rows
        } else {
            banks.fold
        };
        if !source.holds(pair.0, byte_len) || !banks.fold.holds(pair.1, byte_len) {
            return refuse(FoldedWhirError::Geometry);
        }
        Ok((pair, len))
    }

    pub(in crate::device::whir) fn finish_terminal(
        self,
        stream: &Stream,
        arena: &WhirArena,
        rounds: usize,
    ) -> Result<(Self, TerminalFold), Failure> {
        let (_, len) = self.finish_kept(arena)?;
        if len.ilog2() as usize != rounds {
            return refuse(FoldedWhirError::Geometry);
        }
        Self::closing(stream, self.place, self.completed, rounds, None)
    }

    pub(super) fn closing(
        stream: &Stream,
        place: FoldPlace,
        completed: usize,
        rounds: usize,
        overflow: Option<(u64, usize)>,
    ) -> Result<(Self, TerminalFold), Failure> {
        if rounds == 0 || rounds >= 32 {
            return refuse(FoldedWhirError::Geometry);
        }
        // A one-round later level reserves just one output bank. Reuse its
        // dead inputs for the first closing bind. Level-zero rows stay immutable.
        let place = if completed == 0 {
            place
        } else {
            let held = place.targets[(completed - 1) % 2];
            let next = if place.from_rows {
                place.targets[completed % 2]
            } else {
                place.first
            };
            FoldPlace {
                first: held,
                from_rows: false,
                targets: [next, held],
            }
        };
        let len = 1_usize << rounds;
        let fold = Self {
            place,
            len: len as u64,
            rounds,
            completed: 0,
        };
        let (at, count) = overflow.unwrap_or_default();
        let mut message = vec![0; 2 * len];
        let mut overflow = vec![0; 2 * count];
        let mut reads = [
            (place.first.0, message.as_mut_slice()),
            (at, overflow.as_mut_slice()),
        ];
        stream.download_many(&mut reads).map_err(backend)?;
        Ok((
            fold,
            TerminalFold {
                message: fields(message),
                overflow: fields(overflow),
                record: None,
            },
        ))
    }
}
