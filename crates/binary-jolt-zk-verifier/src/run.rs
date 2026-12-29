//! The run binding of a flat package, the cut records its chunks bind, the
//! instances of the boundary sessions that create the cut identities, and
//! the root spacing of an instance (`specs/zk-formats.md`, "Reserved package
//! and last-node formats" and "Root spacing and private leaves").

use binary_jolt_verifier::transcript::{Digest256, PayloadBuffer, PayloadError};
use binary_jolt_zk_common::{CutObject, Role, Side, LANE_RATE_BYTES};

use crate::entry::instance::{push_raw, push_words};

/// The bytes of the session ID that open an instance's absorb phase.
const SESSION_ID: usize = 32;

/// The caller's halt policy: the panic-selected halt alone, or that halt at an exact public PC.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Halt {
    Panic,
    Exact(u64),
}

/// The public policies and the chunk count `N` of one flat run.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Run {
    pub halt: Halt,
    pub chunks: u32,
}

impl Run {
    /// `Q = W(halt_policy) || [W(address)] || W(1)`, whose last word requires nonempty private
    /// advice with no caller pin.
    pub fn q(&self) -> Vec<u64> {
        match self.halt {
            Halt::Panic => vec![0, 1],
            Halt::Exact(address) => vec![1, address, 1],
        }
    }
}

/// A completed independent identity `J = commitment_nonce || W(component_set) || root || answers`.
#[derive(Clone, Copy, Debug)]
pub struct Identity<'a> {
    pub nonce: &'a [u8; 16],
    pub set: u8,
    pub root: &'a [u8; 32],
    pub answers: &'a [u8],
}

impl Identity<'_> {
    /// Pushes `J`, its root through `roots` in an instance and raw in a hash preimage.
    pub(crate) fn push(
        &self,
        out: &mut PayloadBuffer,
        roots: Option<&mut Roots>,
    ) -> Result<(), PayloadError> {
        push_raw(out, self.nonce)?;
        push_words(out, &[self.set.into()])?;
        match roots {
            Some(roots) => roots.push(out, self.root)?,
            None => out.push(&Digest256(*self.root)),
        }
        push_raw(out, self.answers)
    }
}

/// The boundary identities of a cut in creation order: outgoing then incoming, RAM before state.
#[derive(Clone, Copy, Debug)]
pub enum Pair<'a> {
    /// Variant 1: the state digest and the RAM identity of each side.
    Hash {
        digest: &'a [u8; 32],
        ram: [Identity<'a>; 2],
    },
    /// Variant 2: the RAM and state identities of each side.
    Tables([[Identity<'a>; 2]; 2]),
}

/// The boundary data of cut `index`, which separates chunks `index − 1` and `index`.
#[derive(Clone, Copy, Debug)]
pub struct Cut<'a> {
    pub index: u32,
    pub pair: Pair<'a>,
}

impl<'a> Cut<'a> {
    /// The identities of `P_i` with their side and object, in creation order.
    pub fn sessions(&self) -> Vec<(Side, CutObject, Identity<'a>)> {
        let sides = [Side::Outgoing, Side::Incoming];
        match self.pair {
            Pair::Hash { ram, .. } => sides
                .into_iter()
                .zip(ram)
                .map(|(side, j)| (side, CutObject::Ram, j))
                .collect(),
            Pair::Tables(tables) => sides
                .into_iter()
                .zip(tables)
                .flat_map(|(side, [ram, state])| {
                    [(side, CutObject::Ram, ram), (side, CutObject::State, state)]
                })
                .collect(),
        }
    }

    /// `T_i = W(i, a, v) || [state_digest]` at the RAM exponent `log_ram`.
    pub(crate) fn push_t(&self, out: &mut PayloadBuffer, log_ram: u64) -> Result<(), PayloadError> {
        let (variant, digest) = match self.pair {
            Pair::Hash { digest, .. } => (1, Some(digest)),
            Pair::Tables(_) => (2, None),
        };
        push_words(out, &[self.index.into(), log_ram, variant])?;
        if let Some(digest) = digest {
            out.push(&Digest256(*digest));
        }
        Ok(())
    }

    /// `T_i || P_i`.
    pub(crate) fn push(
        &self,
        out: &mut PayloadBuffer,
        log_ram: u64,
        roots: &mut Roots,
    ) -> Result<(), PayloadError> {
        self.push_t(out, log_ram)?;
        for (.., j) in self.sessions() {
            j.push(out, Some(roots))?;
        }
        Ok(())
    }
}

/// Chunk `index` of a run and its adjacent cuts: input for every chunk but the first,
/// output for every chunk but the last.
#[derive(Clone, Copy, Debug)]
pub struct Chunk<'a> {
    pub index: u32,
    pub run: Run,
    pub input: Option<Cut<'a>>,
    pub output: Option<Cut<'a>>,
}

impl Chunk<'_> {
    /// The role that the index and `N` fix, once the cuts are the chunk's own: cut
    /// `index` as input and cut `index + 1` as output. `None` unless `index < N` and
    /// `2 ≤ N ≤ horizon`.
    pub fn role(&self, horizon: u32) -> Option<Role> {
        let (j, n) = (self.index, self.run.chunks);
        if !(2..=horizon).contains(&n) || j >= n {
            return None;
        }
        let next = j + 1;
        let own = |cut: Option<Cut<'_>>, index: u32, present: bool| {
            cut.map(|cut| cut.index) == present.then_some(index)
        };
        let cuts = own(self.input, j, j > 0) && own(self.output, next, next < n);
        cuts.then_some(match j {
            0 => Role::First,
            _ if next == n => Role::Last,
            _ => Role::Middle,
        })
    }
}

/// The instance of the boundary session that creates `session`, one of `cut`'s
/// [`Cut::sessions`]: `commitment_nonce || R || K || E || T_i || W(side, object,
/// logical_words, bit_coordinates, row_coordinates)`. The RAM table has `2^a`
/// words and the state table 64.
pub fn boundary_instance(
    digests: [&[u8; 32]; 3],
    (cut, log_ram): (&Cut<'_>, u8),
    (side, object, identity): (Side, CutObject, Identity<'_>),
) -> Result<PayloadBuffer, PayloadError> {
    let a = u64::from(log_ram);
    let rows = a
        .checked_sub(2)
        .filter(|_| a < 64)
        .ok_or(PayloadError::WordRange)?;
    let [words, bits, rows] = match object {
        CutObject::Ram => [1 << a, a + 6, rows],
        CutObject::State => [64, 12, 4],
    };
    let mut out = PayloadBuffer::new();
    push_raw(&mut out, identity.nonce)?;
    for digest in digests {
        out.push(&Digest256(*digest));
    }
    cut.push_t(&mut out, a)?;
    let codes = [side.code(), object.object().code(), words, bits, rows];
    push_words(&mut out, &codes)?;
    Ok(out)
}

/// The root ends of an instance's absorb phase, which the session ID opens, most recent last.
#[derive(Debug, Default)]
pub struct Roots([Option<usize>; 3]);

impl Roots {
    /// Pushes `root` after `max(0, h + 128 − e)` zero bytes, where `e` is the root's last offset
    /// without fill and `h` the end of the third most recent root. Every instance field is
    /// word-aligned, so the fill is whole words.
    pub fn push(&mut self, out: &mut PayloadBuffer, root: &[u8; 32]) -> Result<(), PayloadError> {
        let end = SESSION_ID + out.as_bytes().len() + 31;
        let [h, second, last] = self.0;
        let fill = h.map_or(0, |h| (h + LANE_RATE_BYTES).saturating_sub(end));
        push_words(out, &vec![0; fill / 8])?;
        out.push(&Digest256(*root));
        self.0 = [second, last, Some(end + fill)];
        Ok(())
    }
}
