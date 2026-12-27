#![expect(
    clippy::indexing_slicing,
    clippy::unwrap_used,
    reason = "fixed test plans with checked fixture construction"
)]

use super::{PortLinkDraws, PortLinks, PortRegister};
use crate::claims::bytecode_read::{
    BytecodeConsumer, BytecodeReadAddressInputClaims, FamilyOccupancy,
};
use crate::key::FamilyEntry;
use crate::error::{BinaryJoltVerifierError, ProofDecodeError};
use crate::proof::{stream::Stream, LinkPresence, RouterCycleValues};
use crate::stages::router::cycles::straddle::{StraddleFamilyValues, StraddleValues};
use crate::stages::router::cycles::{read_links, read_straddle, Cells, CyclesShape};
use crate::stages::memory::bytecode::MemoryBytecodeBatchSumchecks;
use crate::stages::memory::read::RamPortPlan;
use crate::stages::router::cycles::RouterCyclesBatchSumchecks;
use crate::statement::FamilyDescriptor;
use crate::transcript::recorded_fixture;
use binary_jolt_arith::{Addon, Configuration, Layout, PortBytecode, PortFixture};
use binary_jolt_isa::{KeccakCall, PortCall};
use common::constants::RAM_START_ADDRESS;
use jolt_field::{One, Zero, F128};
use jolt_verifier::stages::relations::ConcreteSumcheck;

pub(crate) const INC: F128 = F128::from_raw(0x1ec);
const KECCAKF: u32 = 0xc200_000b;
const BIGINT_THREE_PORTS: u32 = 0xc400_000b;
const BIGINT_TWO_PORTS: u32 = 0xc400_100b;

impl Cells<F128> for Stream<'_> {
    fn take(&mut self, width: usize) -> Result<Vec<F128>, BinaryJoltVerifierError> {
        self.vector(width)
    }
}

type Straddle = [Option<F128>; 2];

/// Reads the link inputs and then the native and port output cells, as the
/// batch hooks do, from a raw stream. Returns the straddle links and counts,
/// which `read_straddle` takes after the gather.
pub(crate) fn read_cells(
    stream: &mut Stream<'_>,
    links: &PortLinks,
    presence: LinkPresence,
    exit: bool,
) -> Result<(RouterCycleValues, Straddle, Straddle), BinaryJoltVerifierError> {
    let z_links = stream.vector(links.flags.len() + links.classes.len())?;
    let [load, store] = presence.straddle;
    let straddle = [stream.optional(load)?, stream.optional(store)?];
    let (values, counts) = read_links(stream, (links, presence, exit), (&z_links, straddle))?;
    Ok((values, straddle, counts))
}

pub(crate) fn f(value: u128) -> F128 {
    F128::from_raw(value)
}

pub(crate) fn router(inc: Option<F128>, advice: F128) -> RouterCycleValues {
    RouterCycleValues {
        straddle: None,
        rs1_value: f(1),
        rs2_value: f(2),
        rd_pre_value: f(3),
        imm: f(4),
        fall_through_pc: f(5),
        pc_plus_imm: f(6),
        pc: f(7),
        next_pc: f(8),
        variant_bits: f(9),
        variant: f(10),
        advice: Some(advice),
        shift_kind: f(50),
        pos_ra_0: f(51),
        pos_ra_1: f(52),
        ram_read_value: f(53),
        access_kind: f(54),
        inc,
        key_kind: f(55),
        branch: f(56),
        should_branch: f(57),
        exit: None,
        ports: Default::default(),
    }
}

fn configuration() -> Configuration {
    Configuration::RV64I
        .with(Addon::Xkeccak)
        .with(Addon::Xbigint)
}

/// The plan and links of the port calls in `words`, each family at `e_P = e`,
/// and the port bytecode's configuration.
fn links(words: &[u32], e: u8) -> (RamPortPlan, PortLinks, Configuration) {
    let fixture = PortFixture::new(configuration()).unwrap();
    let layout = Layout::new_with_configuration(8, 6, 0, configuration()).unwrap();
    let source: Vec<_> = (0_u64..)
        .zip(words)
        .map(|(i, &word)| {
            fixture
                .decoder()
                .decode_instruction(word, RAM_START_ADDRESS + 4 * i, false)
                .unwrap()
        })
        .collect();
    let code = PortBytecode::preprocess(&source, &layout, fixture).unwrap();
    let exponents: Vec<_> = code
        .rows()
        .iter()
        .filter(|row| row.call.is_some())
        .map(|row| {
            let call = PortCall::from_advice_code(u32::try_from(row.imm).unwrap()).unwrap();
            (RamPortPlan::family(call), e)
        })
        .collect();
    let plan = RamPortPlan::of_bytecode(&code, &exponents).unwrap();
    let links = PortLinks::new(&plan, &exponents).unwrap();
    (plan, links, code.bytecode().configuration())
}

// keep: (d) the port link descriptors of a bytecode follow key order, then class order
#[test]
fn port_link_descriptors_follow_key_and_class_order() {
    let (_, links, _) = links(&[BIGINT_TWO_PORTS, KECCAKF, BIGINT_THREE_PORTS], 2);
    assert_eq!(links.flags.len(), 1);
    let keccak = &links.flags[0];
    assert_eq!(keccak.family, 513);
    assert_eq!(keccak.ports, [PortRegister::Rs1, PortRegister::Rs2]);
    let codes = [KeccakCall::KeccakF, KeccakCall::KeccakFXor]
        .map(|call| PortCall::Keccak(call).advice_code());
    assert_eq!(
        keccak.flavours.iter().map(|f| f.code).collect::<Vec<_>>(),
        codes
    );
    assert_eq!(
        keccak
            .flavours
            .iter()
            .map(|f| f.ports.clone())
            .collect::<Vec<_>>(),
        [vec![0], vec![0, 1]]
    );
    assert_eq!(keccak.record_bits, 1);
    assert_eq!(
        links
            .classes
            .iter()
            .map(|c| (c.family, c.registers.len(), c.record_bits))
            .collect::<Vec<_>>(),
        [(1536, 3, 1), (1537, 2, 1)]
    );
}

// keep: (c) under the port bytecode's configuration an empty plan sends no Advice(r_3), keeps the native router's draws and values, and leaves the bytecode Advice term public zero
#[test]
fn empty_port_families_send_no_advice_and_keep_the_bytecode_coefficient() {
    let (plan, empty, configuration) = links(&[KECCAKF, BIGINT_THREE_PORTS], 0);
    assert!(plan.is_empty() && empty.is_empty() && !empty.sends_advice());
    assert!(configuration.adv());
    let layout = Layout::new_with_configuration(1, 5, 0, configuration).unwrap();
    let entries = FamilyEntry::of(configuration);
    let descriptor = FamilyDescriptor::new(
        &layout,
        10,
        &entries,
        &vec![0; configuration.family_slots().count()],
    )
    .unwrap();
    let r_1: Vec<_> = (1..11).map(f).collect();
    let x: Vec<_> = (20..37).map(f).collect();
    let batch = |links: Option<&PortLinks>| {
        match links {
            Some(links) => RouterCyclesBatchSumchecks::with_port_families(
                &layout,
                r_1.clone(),
                x.clone(),
                &descriptor,
                links,
            ),
            None => RouterCyclesBatchSumchecks::with_families(
                &layout,
                r_1.clone(),
                x.clone(),
                &descriptor,
            ),
        }
        .unwrap()
    };
    let (native, ported) = (batch(None), batch(Some(&empty)));
    assert!(!native.variant.sends_advice() && !ported.variant.sends_advice());
    let shape = |batch, links| {
        let shape = CyclesShape::new(batch, &descriptor, links, configuration, None).unwrap();
        shape.native().to_vec()
    };
    assert_eq!(shape(&ported, &empty), shape(&native, &PortLinks::default()));
    let mut transcript = recorded_fixture(b"port-links");
    let native_draws = native.draw_challenges(&mut transcript).unwrap();
    let mut ported_transcript = recorded_fixture(b"port-links");
    assert_eq!(
        ported.draw_challenges(&mut ported_transcript).unwrap(),
        native_draws
    );
    assert_eq!(
        empty.draw(&mut ported_transcript).unwrap(),
        PortLinkDraws::default()
    );
    assert_eq!(ported_transcript.events(), transcript.events());

    let occupancy = FamilyOccupancy {
        advice: ported.variant.sends_advice(),
        ..FamilyOccupancy::EMPTY
    };
    let absent = MemoryBytecodeBatchSumchecks::<F128>::for_geometry(3, &layout)
        .unwrap()
        .bytecode_read_address
        .with_occupancy(occupancy);
    let sent = absent.clone().with_occupancy(FamilyOccupancy {
        advice: true,
        ..occupancy
    });
    let challenges = absent
        .draw_challenges(&mut recorded_fixture(b"port-links"))
        .unwrap();
    let sent_challenges = sent
        .draw_challenges(&mut recorded_fixture(b"port-links"))
        .unwrap();
    assert_eq!(sent_challenges, challenges);
    let advice = challenges
        .consumers()
        .into_iter()
        .find_map(|(consumer, value)| (consumer == BytecodeConsumer::Advice).then_some(value))
        .unwrap();
    assert!(!advice.is_zero());
    let inputs = BytecodeReadAddressInputClaims {
        exit: Some(F128::zero()),
        ..Default::default()
    };
    let mut advice_inputs = inputs.clone();
    advice_inputs.advice = Some(F128::one());
    let difference = sent.input_claim(&advice_inputs, &challenges).unwrap()
        - absent.input_claim(&inputs, &challenges).unwrap();
    assert_eq!(difference, advice);

    let (_, occupied, _) = links(&[KECCAKF], 2);
    assert!(occupied.sends_advice());
    let occupied = batch(Some(&occupied));
    assert!(occupied.variant.sends_advice());
    let links = PortLinks::default();
    let sent = |batch| CyclesShape::with_presence(batch, &links, Default::default(), None);
    assert_eq!(
        sent(&occupied).unwrap().native_sent(),
        sent(&native).unwrap().native_sent() + 1
    );
}

// keep: (e) both straddle families decode their own count, link and weight,
// and a cut in the shared pair or either weight is refused at that group's start
#[test]
fn straddle_reads_reject_the_second_family_cut() {
    let bytes: Vec<u8> = (1..=4).flat_map(|v| f(v).to_raw().to_le_bytes()).collect();
    let (links, counts) = ([Some(f(70)), Some(f(80))], [Some(f(10)), Some(f(11))]);
    let read = |len| read_straddle(&mut Stream::new(&bytes[..len], 0), links, counts);
    let family = |count, link, weight| Some(StraddleFamilyValues { count, link, weight });
    let both = [family(f(10), f(70), f(3)), family(f(11), f(80), f(4))];
    let expected = StraddleValues {
        cells: Some([f(1), f(2)]),
        families: both,
    };
    assert_eq!(read(bytes.len()).unwrap(), Some(expected));
    for cut in 0..bytes.len() {
        let start = [0, 32, 48].into_iter().rfind(|&start| start <= cut);
        let refused = read(cut);
        let truncated = ProofDecodeError::Truncated;
        assert!(matches!(refused, Err(BinaryJoltVerifierError::Wire { at, error }) if Some(at) == start && error == truncated), "{cut}");
    }
}
