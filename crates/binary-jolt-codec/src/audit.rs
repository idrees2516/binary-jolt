//! The floor audit: the wire-codec audit pass against our 13.9 KiB floor.
//!
//! The audit walks a table of serialized fields — the floor's outer constraint
//! sumcheck messages and round records — and asks the paper's questions:
//!
//! - which serialized fields are determined by already-verified scalars, so
//!   degree-0 lift elision can omit and reconstruct them;
//! - which leaf-side commitment nodes can collapse to one 32-byte shake256
//!   digest under the leaf-chunk discipline;
//! - which short signed integer vectors carry concentrated Gaussian-like
//!   distributions, so ZigZag plus adaptive Golomb-Rice packs them at a
//!   fraction of fixed width.
//!
//! The report prices each lever in bytes — zero soundness content, compounding
//! across every tier we ship.

use crate::zigzag::encode_golomb_rice;

/// The distribution a serialized short signed integer vector follows, which
/// decides the packing lever.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ValueDistribution {
    /// Concentrated Gaussian-like: ZigZag plus Golomb-Rice territory.
    GaussianLike,
    /// Uniform-width: minimal two's-complement bit-packing territory.
    Uniform,
}

/// One serialized field of the floor, as the audit reads it.
#[derive(Clone, Debug)]
pub struct FloorField {
    /// The field's name, for the report.
    pub name: &'static str,
    /// The field's serialized bytes under the current fixed-width wire.
    pub bytes: usize,
    /// Whether the field's serialized values are determined by already-verified
    /// scalars, the elision question.
    pub determined: bool,
    /// The value distribution of the field's vectors.
    pub distribution: ValueDistribution,
    /// The field's short signed integer vectors, when the distribution is not
    /// uniform, as Golomb-Rice shapes: the audit prices them exactly.
    pub samples: Vec<Vec<i64>>,
    /// The field's leaf-side commitment nodes, in bytes per node, when the
    /// field carries a final-layer node table the digest can bind.
    pub leaf_nodes: Option<usize>,
}

impl FloorField {
    /// A round-record or sumcheck-message field carrying `samples`.
    #[must_use]
    pub fn short_vectors(
        name: &'static str,
        determined: bool,
        distribution: ValueDistribution,
        samples: Vec<Vec<i64>>,
    ) -> Self {
        Self {
            name,
            bytes: samples
                .iter()
                .map(|vector| vector.len() * 8)
                .sum::<usize>()
                .max(1),
            determined,
            distribution,
            samples,
            leaf_nodes: None,
        }
    }

    /// A final-layer node field of `nodes` nodes of `node_bytes` bytes each.
    #[must_use]
    pub fn leaf_layer(name: &'static str, nodes: usize, node_bytes: usize) -> Self {
        Self {
            name,
            bytes: nodes * node_bytes,
            determined: false,
            distribution: ValueDistribution::Uniform,
            samples: Vec::new(),
            leaf_nodes: Some(nodes),
        }
    }
}

/// The audit's verdict on one field.
#[derive(Clone, Debug)]
pub struct FieldSavings {
    /// The field's name.
    pub name: &'static str,
    /// The field's serialized bytes today.
    pub bytes: usize,
    /// The bytes degree-0 lift elision saves.
    pub elision_bytes: usize,
    /// The bytes the leaf-chunk digest saves.
    pub digest_bytes: usize,
    /// The bytes ZigZag plus adaptive Golomb-Rice saves.
    pub golomb_bytes: usize,
}

impl FieldSavings {
    /// The total bytes the three levers save on this field.
    #[must_use]
    pub fn total(&self) -> usize {
        self.elision_bytes + self.digest_bytes + self.golomb_bytes
    }
}

/// The audit report.
#[derive(Clone, Debug)]
pub struct AuditReport {
    /// The per-field verdicts.
    pub fields: Vec<FieldSavings>,
}

impl AuditReport {
    /// The floor's serialized bytes as audited.
    #[must_use]
    pub fn floor_bytes(&self) -> usize {
        self.fields.iter().map(|field| field.bytes).sum()
    }

    /// The elision lever's bytes.
    #[must_use]
    pub fn elision_bytes(&self) -> usize {
        self.fields.iter().map(|field| field.elision_bytes).sum()
    }

    /// The digest lever's bytes.
    #[must_use]
    pub fn digest_bytes(&self) -> usize {
        self.fields.iter().map(|field| field.digest_bytes).sum()
    }

    /// The Golomb-Rice lever's bytes.
    #[must_use]
    pub fn golomb_bytes(&self) -> usize {
        self.fields.iter().map(|field| field.golomb_bytes).sum()
    }

    /// The three levers together.
    #[must_use]
    pub fn total_bytes(&self) -> usize {
        self.elision_bytes() + self.digest_bytes() + self.golomb_bytes()
    }
}

/// Runs the audit over `fields`.
///
/// The elision lever prices four bytes per determined serialized word-group —
/// the paper's lane saves four bytes per lift against the same class of
/// determined coefficient; the digest lever prices each leaf-layer field at
/// thirty-two bytes plus the opened chunks' recomputation, replacing the whole
/// node table; the Golomb-Rice lever prices each short vector exactly, by
/// encoding it.
#[must_use]
pub fn audit_floor(fields: &[FloorField]) -> AuditReport {
    let mut verdicts = Vec::with_capacity(fields.len());
    for field in fields {
        // The elision lever: four bytes per determined serialized value — the
        // degree-0 word of each record, reconstructed by the verifier.
        let elision_bytes = if field.determined {
            field.samples.iter().map(|vector| vector.len() * 4).sum()
        } else {
            0
        };
        // The digest lever: one 32-byte binding replaces the whole node table;
        // the opened chunks travel the opening's own reveal.
        let digest_bytes = field
            .leaf_nodes
            .map_or(0, |_| field.bytes.saturating_sub(32));
        // The Golomb-Rice lever: each short vector priced exactly, by encoding it.
        let golomb_bytes = match field.distribution {
            ValueDistribution::GaussianLike => field
                .samples
                .iter()
                .map(|vector| vector.len() * 8 - encode_golomb_rice(vector).len())
                .sum(),
            ValueDistribution::Uniform => 0,
        };
        verdicts.push(FieldSavings {
            name: field.name,
            bytes: field.bytes,
            elision_bytes,
            digest_bytes,
            golomb_bytes,
        });
    }
    AuditReport { fields: verdicts }
}

#[cfg(test)]
mod tests {
    use super::{audit_floor, FloorField, ValueDistribution};

    // keep: (a) concentrated tails price at a fraction of fixed width
    #[test]
    fn concentrated_tails_are_priced() {
        let concentrated = vec![
            0_i64, 1, -1, 2, 0, -2, 1, 0, 3, -1, 0, 0, -3, 2, 1, 0, -4, 1, 0, 2,
        ];
        let field = FloorField::short_vectors(
            "round records",
            false,
            ValueDistribution::GaussianLike,
            vec![concentrated.clone()],
        );
        let report = audit_floor(&[field]);
        let verdict = &report.fields[0];
        assert!(verdict.golomb_bytes > 0, "Golomb-Rice saves on the tail");
        // The Tucked lane's claim: the encoded tail is less than half the fixed
        // width, so the saving is more than half the field.
        assert!(
            verdict.golomb_bytes * 2 > concentrated.len() * 8,
            "the saving is the claimed fraction class"
        );
    }

    // keep: (b) determined fields price the four-byte elision
    #[test]
    fn determined_fields_price_elision() {
        let field = FloorField::short_vectors(
            "sumcheck messages",
            true,
            ValueDistribution::Uniform,
            vec![vec![1_i64; 64]],
        );
        let report = audit_floor(&[field]);
        assert_eq!(report.fields[0].elision_bytes, 64 * 4);
    }

    // keep: (c) leaf layers price at the digest substitution
    #[test]
    fn leaf_layers_price_the_digest() {
        // A multi-KiB node table: 128 nodes of 32 bytes = 4 KiB.
        let field = FloorField::leaf_layer("final layer nodes", 128, 32);
        let report = audit_floor(&[field]);
        let verdict = &report.fields[0];
        assert_eq!(verdict.digest_bytes, 4096 - 32, "the digest replaces the table");
    }

    // keep: (d) the report totals across levers
    #[test]
    fn report_totals_across_levers() {
        let fields = vec![
            FloorField::short_vectors(
                "outer sumchecks",
                false,
                ValueDistribution::GaussianLike,
                vec![vec![0_i64, 1, -1, 2, -2, 0, 1, 3]],
            ),
            FloorField::short_vectors(
                "round records",
                true,
                ValueDistribution::Uniform,
                vec![vec![7_i64; 32]],
            ),
            FloorField::leaf_layer("leaf nodes", 64, 32),
        ];
        let report = audit_floor(&fields);
        assert_eq!(
            report.total_bytes(),
            report.elision_bytes() + report.digest_bytes() + report.golomb_bytes()
        );
        assert!(report.total_bytes() > 0);
    }
}
