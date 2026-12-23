//! The dual SIMD R1CS of the fixed SHA-256 compression netlist.
//!
//! The netlist's gates become the rows of one flat R1CS over the shared
//! bit-value witness. The witness has one coordinate per boundary bit, one per
//! wire bit and one constant, in that order, so a row's three affine forms over
//! boundary and wires are exactly the row's R1CS matrix entries: the relation
//! `a·b ⊕ c ⊕ o = 0` reads `(A·z)(B·z) ⊕ C·z = 0` with `A`, `B` and `C` the
//! forms' coordinate vectors and `C` carrying the output wire's coordinate.
//! A gate with a constant `b` form rides the constant coordinate as its `B`
//! row, so every gate, wire and check alike, is one row of the same shape.
//!
//! The word level is the packing of the bit level: one `u16` word holds the
//! same coordinate's bit for [`SEGMENT`] consecutive instances — one
//! power-of-two subcube of the instance cube — and the word-level residual
//! of a row is the packing of the segment's sixteen bit residuals, exact
//! through the reverse multiplication-friendly embedding's projection. The
//! prover's tables ride this packing where it is exact (the round-zero
//! products and the packed residual checks of the tests); the soundness
//! statement stays on the bit level, as the crate's README records.

use binary_jolt_sha256_gkr::netlist::{Netlist, Term};
use binary_jolt_sha256_gkr::sha256::{compress, netlist, BOUNDARY_WORDS, IV};
use binary_jolt_sha256_gkr::witness::Boundary;

/// Instances one word-level segment covers: the RMFE packing width.
pub const SEGMENT: usize = binary_jolt_sha256_gkr::packed::PACK;

/// The dual SIMD R1CS of the fixed netlist.
#[derive(Clone, Debug)]
pub struct DualR1cs {
    net: Netlist,
    /// Flat offset of each layer's bus, `wire_bases[layer - 1]`.
    wire_bases: Vec<usize>,
    /// Total wire bits across the layers.
    wires_total: usize,
}

impl Default for DualR1cs {
    fn default() -> Self {
        Self::new()
    }
}

impl DualR1cs {
    /// The dual R1CS of the fixed SHA-256 compression netlist.
    #[must_use]
    pub fn new() -> Self {
        Self::from_netlist(&netlist())
    }

    /// The dual R1CS of any layered netlist of the same model.
    #[must_use]
    pub fn from_netlist(net: &Netlist) -> Self {
        let mut wire_bases = Vec::with_capacity(net.layers.len());
        let mut offset = 0;
        for layer in &net.layers {
            wire_bases.push(offset);
            offset += layer.wires;
        }
        Self {
            net: net.clone(),
            wire_bases,
            wires_total: offset,
        }
    }

    /// The netlist the rows came from.
    #[must_use]
    pub fn netlist(&self) -> &Netlist {
        &self.net
    }

    /// Rows of the flat system: one per gate, wire and check alike.
    #[must_use]
    pub fn rows(&self) -> usize {
        self.net.layers.iter().map(|l| l.gates.len()).sum()
    }

    /// The boundary bits of the witness, the flat coordinates `0..` this.
    #[must_use]
    pub fn boundary_bits(&self) -> usize {
        self.net.boundary_words * 32
    }

    /// Total wire bits of the witness.
    #[must_use]
    pub fn wires_total(&self) -> usize {
        self.wires_total
    }

    /// The flat witness's coordinate count: boundary bits, wire bits, constant.
    #[must_use]
    pub fn coords(&self) -> usize {
        self.boundary_bits() + self.wires_total + 1
    }

    /// The constant coordinate, last.
    #[must_use]
    pub fn const_coord(&self) -> usize {
        self.coords() - 1
    }

    /// The flat coordinate of a boundary bit or wire bit.
    #[must_use]
    pub fn coord_of(&self, term: &Term) -> usize {
        match *term {
            Term::Boundary { word, bit } => word * 32 + bit,
            Term::Wire { layer, slot } => self.boundary_bits() + self.wire_bases[layer - 1] + slot,
        }
    }

    /// The flat coordinate of a layer's wire slot.
    #[must_use]
    pub fn wire_coord(&self, layer: usize, slot: usize) -> usize {
        self.boundary_bits() + self.wire_bases[layer - 1] + slot
    }

    /// The flat witness of one instance: boundary bits, wire bits, constant.
    #[must_use]
    pub fn flat_witness(&self, boundary: &[bool], buses: &[Vec<bool>]) -> Vec<bool> {
        let mut bits = Vec::with_capacity(self.coords());
        bits.extend_from_slice(boundary);
        for bus in buses {
            bits.extend_from_slice(bus);
        }
        bits.push(true);
        bits
    }

    /// The boundary row of one padding instance: the initial chaining value
    /// under a zero block, the padding the witness generation treats like any
    /// honest call.
    #[must_use]
    pub fn padding_row() -> [u32; BOUNDARY_WORDS] {
        let trace = compress(&IV, &[0; 16]);
        let mut row = [0u32; BOUNDARY_WORDS];
        row[..8].copy_from_slice(&IV);
        row[24..88].copy_from_slice(&trace.a);
        row[88..152].copy_from_slice(&trace.e);
        row[152..200].copy_from_slice(&trace.w[16..64]);
        row[200..208].copy_from_slice(&trace.out);
        row
    }

    /// Pad a boundary to `log_padded` instances with honest padding rows.
    ///
    /// Batches below one segment still run the word level, so the protocol
    /// works over the segment-padded batch; the padding is the same honest
    /// zero-block compression the witness generator uses.
    ///
    /// # Errors
    /// Returns [`crate::ProveError::InputLength`] when the boundary already
    /// has more rows than the padded batch.
    pub fn pad_boundary(
        &self,
        boundary: &Boundary,
        log_padded: usize,
    ) -> Result<Boundary, crate::ProveError> {
        let padded = 1usize << log_padded;
        if boundary.words.len() > padded {
            return Err(crate::ProveError::InputLength);
        }
        let mut words = boundary.words.clone();
        while words.len() < padded {
            words.push(Self::padding_row());
        }
        Ok(Boundary { words })
    }
}
