use super::*;
use binary_jolt_arith::Configuration;
use binary_jolt_verifier::admission::descriptor::{rows, RegistrationDescriptor};
use binary_jolt_verifier::admission::DescriptorPolicy;

// keep: (c) the integer pad bits follow the shape stream: at
// (t, n_bc, A, J) = (5, 3, 8, 22) on one sheet, bits 20 and 21 land at (main + 3, 127) and
// (main + 4, 0), and a read of 21 weights is refused.
#[test]
fn integer_pad_bits_follow_the_shape_stream() {
    let mut fields = rows::fixture(Configuration::RV64I, 1)
        .unwrap()
        .fields()
        .clone();
    fields.commitment_backend = 3;
    fields.parameter_set = 128;
    fields.sizes.trace_bits = 0xffff_fffe;
    let bytes = RegistrationDescriptor::from_fields_unchecked(fields).encode();
    let row = DescriptorPolicy::experimental().admit(&bytes).unwrap();
    let schedule = row.descriptor().private_trace_schedule(5, 0).unwrap();
    let at = Coordinates::new(&schedule, (5, 0, 3, 8, 22), 0).unwrap();
    let weights: Vec<_> = (1..=22).map(F128::from_raw).collect();
    let read = |weights: &[F128]| {
        let weights = weights.to_vec();
        at.read(&TraceRead::Integer { weights })
    };
    let mut placed = Vec::new();
    for stream in read(&weights).unwrap().streams {
        stream.visit(|cell, bit, weight| placed.push((cell, bit, weight)));
    }
    let main = at.main;
    let last = [(main + 3, 127, weights[20]), (main + 4, 0, weights[21])];
    assert_eq!(placed[20..], last);
    assert!(matches!(read(&weights[..21]), Err(OpeningError::Layout)));
}
