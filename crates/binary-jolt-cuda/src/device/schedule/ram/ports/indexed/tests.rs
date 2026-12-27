use super::super::append_rules;
use super::{invalid, Family, PortCall, ScheduleError};
use binary_jolt_isa::{BigintFlavour, KeccakCall};
use binary_jolt_verifier::stages::reduce::ports::FamilyLowering;

// keep: (c) Exercise fused stores, signed loads, all call flavours and both delayed PAD words.
#[test]
#[expect(
    unsafe_code,
    reason = "synchronous host instantiation of the replay hooks"
)]
fn raw_history_from_fragment_cursors() -> Result<(), ScheduleError> {
    unsafe extern "C" {
        fn binary_jolt_z_history_host(rows: *const [u32; 8], count: usize) -> u32;
    }
    let mut rows = Vec::new();
    for family in Family::ALL {
        append_rules(&mut rows, &FamilyLowering::straddle(family), 0, 0)?;
    }
    let calls = KeccakCall::ALL
        .into_iter()
        .map(PortCall::Keccak)
        .chain(BigintFlavour::all().map(PortCall::Bigint));
    for call in calls {
        let lowering = FamilyLowering::new(&[call]).ok_or_else(invalid)?;
        append_rules(&mut rows, &lowering, 0, 0)?;
    }
    // SAFETY: each row has eight words. The synchronous host fixture bounds every read by count.
    let status = unsafe { binary_jolt_z_history_host(rows.as_ptr(), rows.len()) };
    assert_eq!(status, 0);
    Ok(())
}
