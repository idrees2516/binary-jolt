//! The netlist model: AND gates between GF(2)-affine maps, in layers, over words
//! of a fixed width.
//!
//! A netlist has one boundary of `word_bits`-wide words and `depth` layers of
//! gates. A gate computes `o = a·b ⊕ c`, where `a`, `b` and `c` are affine forms
//! over the boundary bits and the wire outputs of shallower layers. A gate's layer
//! is `1 +` the deepest wire any of its three forms reads, so every layer reads
//! only shallower wires. A gate with `out = Some` contributes a wire to its
//! layer's bus; a gate with `out = None` is a check gate whose value the protocol
//! constrains to zero. A gate with a constant `b` form is linear and costs no
//! AND.
//!
//! This generalises [`binary-jolt-sha256-gkr`]'s model from thirty-two-bit words
//! to any width `word_bits` (thirty-two and sixty-four across the precompile
//! families), which is the only change the wider families need: the terms address
//! boundary bits as `word * word_bits + bit`.

/// One summand of an affine form.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Term {
    /// Bit `bit` of boundary word `word`.
    Boundary {
        /// Boundary word index.
        word: usize,
        /// Bit index within the word, least significant first.
        bit: usize,
    },
    /// Wire slot `slot` of layer `layer`'s bus.
    Wire {
        /// Layer the wire belongs to.
        layer: usize,
        /// Wire slot within the layer's bus.
        slot: usize,
    },
}

/// An affine form over GF(2): the XOR of some terms plus a constant flip.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Form {
    /// Sorted, duplicate-free terms.
    pub terms: Vec<Term>,
    /// The constant bit.
    pub flip: bool,
}

impl Form {
    /// The constant form `c`.
    #[must_use]
    pub fn constant(c: bool) -> Self {
        Self {
            terms: Vec::new(),
            flip: c,
        }
    }

    /// One boundary bit.
    #[must_use]
    pub fn bit(word: usize, bit: usize) -> Self {
        Self {
            terms: vec![Term::Boundary { word, bit }],
            flip: false,
        }
    }

    /// The XOR of two forms.
    #[must_use]
    pub fn xor(&self, other: &Self) -> Self {
        let mut terms = self.terms.clone();
        terms.extend_from_slice(&other.terms);
        let mut form = Self {
            terms,
            flip: self.flip ^ other.flip,
        };
        form.normalize();
        form
    }

    /// Sort the terms and cancel those that occur an even number of times,
    /// so equal forms compare equal and evaluate as their XOR.
    fn normalize(&mut self) {
        self.terms.sort_unstable();
        let mut kept: Vec<Term> = Vec::with_capacity(self.terms.len());
        for term in self.terms.drain(..) {
            match kept.last() {
                Some(last) if *last == term => {
                    let _ = kept.pop();
                }
                _ => kept.push(term),
            }
        }
        self.terms = kept;
    }

    /// Whether the form's value is fixed by the netlist alone.
    #[must_use]
    pub fn is_constant(&self) -> bool {
        self.terms.is_empty()
    }

    /// Evaluate on boundary bits and the wire buses, over words of
    /// `word_bits` bits: bit `bit` of word `word` sits at
    /// `word * word_bits + bit`.
    #[must_use]
    pub fn evaluate(&self, boundary: &[bool], buses: &[Vec<bool>], word_bits: usize) -> bool {
        let mut value = self.flip;
        for term in &self.terms {
            let bit = match *term {
                Term::Boundary { word, bit } => boundary[word * word_bits + bit],
                Term::Wire { layer, slot } => buses[layer - 1][slot],
            };
            value ^= bit;
        }
        value
    }
}

/// One gate: `o = a·b ⊕ c`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Gate {
    /// The gate's layer, `1 +` the deepest wire its forms read.
    pub layer: usize,
    /// First product input.
    pub a: Form,
    /// Second product input.
    pub b: Form,
    /// The affine part.
    pub c: Form,
    /// The wire slot this gate contributes to its layer's bus, or `None` for a
    /// check gate.
    pub out: Option<usize>,
}

impl Gate {
    /// The gate is an AND of two nonconstant forms.
    #[must_use]
    pub fn is_and(&self) -> bool {
        !self.a.is_constant() && !self.b.is_constant()
    }
}

/// A layer's gates, wire gates before check gates, and its wire count.
#[derive(Clone, Debug, Default)]
pub struct Layer {
    /// The layer's gates, ordered as the sumcheck's gate index space.
    pub gates: Vec<Gate>,
    /// Number of wire gates; the bus slots are `0..wires`.
    pub wires: usize,
}

/// A fixed layered netlist over words of a fixed width.
#[derive(Clone, Debug)]
pub struct Netlist {
    /// Bits per boundary word.
    pub word_bits: usize,
    /// Boundary words, each `word_bits` wide, least significant bit first.
    pub boundary_words: usize,
    /// Layers `1..=depth`.
    pub layers: Vec<Layer>,
}

impl Netlist {
    /// Number of layers.
    #[must_use]
    pub fn depth(&self) -> usize {
        self.layers.len()
    }

    /// Number of AND gates: gates whose two product inputs are both nonconstant.
    #[must_use]
    pub fn and_count(&self) -> usize {
        self.layers
            .iter()
            .flat_map(|layer| layer.gates.iter())
            .filter(|gate| gate.is_and())
            .count()
    }

    /// The boundary bit count the honest assignment populates: one bit per word
    /// below the width.
    #[must_use]
    pub fn boundary_bits(&self) -> usize {
        self.boundary_words * self.word_bits
    }

    /// The padded boundary bit count the table `Q` commits: the words padded to
    /// a power of two, each word's bits in place.
    #[must_use]
    pub fn boundary_pad_bits(&self) -> usize {
        self.boundary_words.next_power_of_two() * self.word_bits
    }

    /// The number of `word * word_bits + bit` coordinates the opening point
    /// carries.
    #[must_use]
    pub fn word_bit_vars(&self) -> usize {
        self.boundary_pad_bits().ilog2() as usize
    }

    /// Check gates per layer, as gate indices into the layer's `gates`.
    #[must_use]
    pub fn check_positions(&self) -> Vec<Vec<usize>> {
        self.layers
            .iter()
            .map(|layer| {
                layer
                    .gates
                    .iter()
                    .enumerate()
                    .filter(|(_, gate)| gate.out.is_none())
                    .map(|(index, _)| index)
                    .collect()
            })
            .collect()
    }

    /// Evaluate the netlist on one instance's boundary.
    ///
    /// Returns the wire buses, one bit vector per layer, and the check gates'
    /// values. An honest boundary yields all-zero check values.
    #[must_use]
    pub fn evaluate(&self, boundary: &[bool]) -> (Vec<Vec<bool>>, Vec<Vec<bool>>) {
        debug_assert_eq!(boundary.len(), self.boundary_bits());
        let mut buses: Vec<Vec<bool>> = Vec::with_capacity(self.layers.len());
        let mut checks: Vec<Vec<bool>> = Vec::with_capacity(self.layers.len());
        for layer in &self.layers {
            let mut bus = vec![false; layer.wires];
            let mut layer_checks = Vec::new();
            for gate in &layer.gates {
                let buses_so_far = &buses[..];
                let value = gate.a.evaluate(boundary, buses_so_far, self.word_bits)
                    & gate.b.evaluate(boundary, buses_so_far, self.word_bits)
                    ^ gate.c.evaluate(boundary, buses_so_far, self.word_bits);
                match gate.out {
                    Some(slot) => bus[slot] = value,
                    None => layer_checks.push(value),
                }
            }
            buses.push(bus);
            checks.push(layer_checks);
        }
        (buses, checks)
    }
}
