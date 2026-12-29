//! Batch `router.slots` with the bridge's gathers in its six word-bit rounds
//! (`docs/book/src/protocol/bitz.md`, "The bridge to the trace").
//!
//! One coefficient scales the whole registered gather against the native
//! claim. The six low slot rounds reduce
//! `Σ_b [Σ_u F_slots(b,u) + α Σ_j G_j(b)]`; `G_j` is a six-variable member
//! and is not broadcast over the routing coordinates. After the sixth
//! challenge the proof's `c_native` is absorbed and the remaining eleven
//! rounds continue on it.

use super::claims::{SourceGather, SourceId};
use super::classes::MEMBERSHIP_SOURCES;
use super::gf::sources;
use super::ports::prefix::ExitShape;
use super::straddle::{slot, trace_source};
use super::weights::WORD_BITS;
use crate::commitment::BitsCommitmentScheme;
use crate::error::BinaryJoltVerifierError;
use crate::stages::hosted::gf::rounds;
use crate::statement::{CheckedInputs, FamilyDescriptor};
use jolt_verifier::VerifierError;

mod stream;
pub use stream::{output, plan, verify_stream, Slots, Verified};

const STAGE: &str = "router.slots";

fn error(reason: String) -> VerifierError {
    VerifierError::StageClaimSumcheckFailed {
        stage: STAGE.to_owned(),
        reason,
    }
}

/// The gathers' degree in each word-bit round: a weight times a source, both
/// multilinear in the bit coordinates.
pub const GATHER_DEGREES: [usize; WORD_BITS] = [2; WORD_BITS];

/// The prefix gathers per group, in gather order, and the exit they share,
/// all from public data.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct SlotsShape {
    /// One M gather per composition source.
    pub integer: usize,
    /// The gathers of each binary product family.
    pub products: Vec<usize>,
    /// Two RAM gathers and two membership gathers.
    pub bigint: usize,
    pub hash: usize,
    /// Straddle families, each with a trace gather and a RAM gather.
    pub straddles: usize,
    pub exit: ExitShape,
    /// Each gather's source, in gather order: what identifies a gather.
    pub sources: Vec<SourceId>,
}

impl SlotsShape {
    pub fn new<B: BitsCommitmentScheme>(
        checked: &CheckedInputs<'_, B>,
    ) -> Result<Self, BinaryJoltVerifierError> {
        let families = checked.families();
        let integer = if checked.layout().configuration().m() {
            checked.prepared_integer()?.composition().sources()
        } else {
            &[]
        };
        let products: Vec<_> = rounds(checked.declared_capacities()?.as_ref())
            .map(|(family, _)| sources(family))
            .collect();
        let bigint: &[SourceId] = if families.has_bigint_records() {
            &[
                SourceId::RamPre,
                SourceId::RamPost,
                MEMBERSHIP_SOURCES[0],
                MEMBERSHIP_SOURCES[1],
            ]
        } else {
            &[]
        };
        let hash: &[SourceId] = if families.keccak_ports().is_empty() {
            &[]
        } else {
            &[SourceId::RamPre, SourceId::RamPost]
        };
        let straddles: Vec<_> = (checked.port_families().families().iter())
            .filter_map(|g| g.family.lowering.straddle_family())
            .map(|family| [trace_source(slot(family)), SourceId::RamPre])
            .collect();
        let sources = (integer.iter().chain(products.iter().copied().flatten()))
            .chain(bigint.iter().chain(hash))
            .chain(straddles.iter().flatten())
            .copied()
            .collect();
        Ok(Self {
            integer: integer.len(),
            products: products.iter().map(|sources| sources.len()).collect(),
            bigint: bigint.len(),
            hash: hash.len(),
            straddles: straddles.len(),
            exit: Self::exit(families),
            sources,
        })
    }

    /// One increment per ported Xbigint class and Keccak partition, and
    /// memory when one of those or a straddle is present.
    pub fn exit(families: &FamilyDescriptor) -> ExitShape {
        let bigint = families.bigint_placement();
        let providers = families.keccak_ports().len() + bigint.map_or(0, |p| p.ported().count());
        ExitShape {
            memory: providers != 0 || families.straddle_records().iter().any(Option::is_some),
            increments: providers,
        }
    }

    /// Whether `gathers` are this shape's: their count and their sources in
    /// order, and at least one when the exit carries memory.
    pub fn admits<V>(&self, gathers: &[SourceGather<V>]) -> bool {
        let sources = gathers.iter().map(|gather| gather.source);
        gathers.len() == self.gathers()
            && sources.eq(self.sources.iter().copied())
            && !(gathers.is_empty() && self.exit.memory)
    }

    pub fn gathers(&self) -> usize {
        self.groups().iter().sum()
    }

    /// The gather count of each group, in gather order.
    pub fn groups(&self) -> [usize; 5] {
        let products = self.products.iter().sum();
        [
            self.integer,
            products,
            self.bigint,
            self.hash,
            2 * self.straddles,
        ]
    }
}
