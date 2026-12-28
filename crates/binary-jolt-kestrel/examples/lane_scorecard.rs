//! The KestrelF2 adapter lane's scorecard: the four-numbers-per-change bench
//! discipline the campaign reports run on, applied to the lattice lane.
//!
//! The numbers per cell: the proof bytes (the opening's canonical wire, the
//! Table 17 codecs through the `binary-jolt-codec` crate), the prove wall
//! clock (the streaming commit plus the fold-and-reveal opening), the verify
//! wall clock (the O(κ·r) recompute — the flat-lattice verification wall,
//! measured in plain sight), and the peak resident bytes (O(1)-memory
//! committing from a seed: the leaf column, the root, the working column).
//!
//! The scorecard also runs the wire-codec audit against the floor's data
//! shapes and prints the lane's host-class policy pick, so a run reports
//! the whole lane: the numbers, the floor audit, and the class the
//! release-default machinery would hold this host in.

use std::time::Instant;

use binary_jolt_kestrel::flat::{AjtaiParams, AjtaiPublic, OwnedColumns};
use binary_jolt_kestrel::lane::{release_lane, CommitmentLane, HostClass};
use binary_jolt_kestrel::ring::RingElt;
use binary_jolt_kestrel::wire::{encode_opening, encode_root};
use binary_jolt_codec::audit::{audit_floor, FloorField, ValueDistribution};

fn main() {
    let lane_size = std::env::args()
        .nth(1)
        .and_then(|argument| argument.parse::<usize>().ok())
        .unwrap_or(64);
    let kappa = AjtaiParams::DEFAULT_KAPPA;

    println!("== KestrelF2 adapter lane scorecard (the four numbers per change)");
    println!("   lane size: {lane_size} witness columns, kappa = {kappa}");

    let params = AjtaiParams {
        kappa,
        rows: 8,
        columns: lane_size,
        seed: [0x42_u8; 32],
        witness_bound: 1024,
    };
    let public = AjtaiPublic::new(&params);

    // The witness: seeded small-coefficient columns, the narrow-value profile.
    let mut state = 0x5eed_cafe_u64;
    let columns = (0..lane_size)
        .map(|_| {
            (0..params.rows)
                .map(|_| {
                    let mut coefficients = [0_u64; 128];
                    for coefficient in coefficients.iter_mut() {
                        state = state
                            .wrapping_mul(6_364_136_223_846_793_005)
                            .wrapping_add(1_442_695_040_888_963_407);
                        *coefficient = (state >> 40) % 1_024;
                    }
                    RingElt::from_coefficients(coefficients)
                })
                .collect::<Vec<_>>()
        })
        .collect::<Vec<_>>();
    let mut witness = OwnedColumns::new(columns);

    // Number one: the prove wall clock — the streaming commit, then the
    // fold-and-reveal opening.
    let commit_start = Instant::now();
    let commitment = public.commit(&mut witness.clone());
    let open_start = Instant::now();
    let opening = public.open(&commitment, &mut witness);
    let verify_start = Instant::now();
    let verified = public.verify(&opening).is_ok();
    let verify_ms = verify_start.elapsed().as_secs_f64() * 1_000.0;
    let commit_ms = open_start.duration_since(commit_start).as_secs_f64() * 1_000.0;
    let open_ms = verify_start.duration_since(open_start).as_secs_f64() * 1_000.0;
    assert!(verified, "the honest opening verifies");

    // Number two: the proof bytes — the canonical wire of the opening plus
    // the root, through the Table 17 codecs.
    let opening_bytes = encode_opening(&opening).expect("encode").len();
    let root_bytes = encode_root(&commitment).expect("encode").len();

    // Number three: the peak resident bytes of the working set — the leaf
    // column, the root, and the one witness column the stream holds.
    let leaf_bytes = opening.leaf.len() * 128 * 8;
    let column_bytes = params.rows * 128 * 8;
    let root_resident = kappa * 128 * 8;
    let peak_bytes = leaf_bytes + column_bytes + root_resident;

    // Number four: the floor audit on the lane's own data shapes.
    let report = audit_floor(&floor_fields(&opening));

    println!(
        "   prove: commit {:.2} ms + open {:.2} ms = {:.2} ms",
        commit_ms,
        open_ms,
        commit_ms + open_ms
    );
    println!("   verify: {verify_ms:.2} ms (the O(sqrt(M)) recompute)");
    println!("   proof: opening {opening_bytes} B + root {root_bytes} B = {} B", opening_bytes + root_bytes);
    println!("   peak working set: {peak_bytes} B (O(1) beyond the leaf)");
    println!(
        "   floor audit: {} of {} bytes across the levers",
        report.total_bytes(),
        report.floor_bytes()
    );
    for field in &report.fields {
        println!(
        "     - {:>18}: {} B serialized, elision {} B, digest {} B, Golomb-Rice {} B",
        field.name, field.bytes, field.elision_bytes, field.digest_bytes, field.golomb_bytes
        );
    }
    println!(
        "   host-class policy: hash lane = {}, lattice lane = {} (security basis: {})",
        CommitmentLane::Hash.name(),
        CommitmentLane::Lattice.name(),
        CommitmentLane::Lattice.security_basis()
    );
    for class in [
        HostClass::WorkingSet,
        HostClass::Streamed,
        HostClass::LatticeProvisioned,
    ] {
        println!(
            "     - {:>19} -> {}",
            class.name(),
            release_lane(class).name()
        );
    }
}

/// The floor fields the audit reads: the lane's genuine concentrated tails —
/// the exact Kane-Nelson projection outputs of a narrow witness, the paper's
/// own `y_i` shape — the leaf layer the digest substitutes, and the
/// determined round records the elision lever prices.
fn floor_fields(
    opening: &binary_jolt_kestrel::flat::Opening,
) -> Vec<FloorField> {
    let mut fields = Vec::new();
    // The projection outputs: KN(32, 32, M) applied to a narrow witness —
    // the concentrated Gaussian-like tail the Tucked lane packs.
    let matrix = binary_jolt_kestrel::kn::KaneNelson::sample(
        b"lane-scorecard/projection",
        [7_u8; 32],
        64,
    );
    let witness: Vec<i64> = (0..64).map(|index| (index % 11) as i64 - 5).collect();
    let projection = matrix.apply(&witness);
    fields.push(FloorField::short_vectors(
        "projection outputs",
        false,
        ValueDistribution::GaussianLike,
        vec![projection],
    ));
    // The leaf layer: the digest's substitution candidate.
    fields.push(FloorField::leaf_layer("leaf layer", opening.leaf.len(), 128 * 8));
    // The round records: determined-field shape, the elision lever's class.
    fields.push(FloorField::short_vectors(
        "round records",
        true,
        ValueDistribution::Uniform,
        vec![vec![7_i64; 64]],
    ));
    fields
}
