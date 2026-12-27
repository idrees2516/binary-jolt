//! The stage verifier over a domain whose values are not field elements.
use super::fixture::{self, Prepared};
use super::sends::request;
use crate::backend::BinaryJoltBackend;
use crate::prover::prove;
use crate::witness_fixtures::asm;
use binary_jolt_arith::{Addon, Configuration};
use binary_jolt_integer::{with_modulus, ProofPrime, Residue};
use binary_jolt_keccak::SEND_STAGE;
use binary_jolt_transcript::event::EventId;
use binary_jolt_verifier::bitz::piop::PiopSend;
use binary_jolt_verifier::domain::{PrimeDomain, PrimeWork, StageDomain};
use binary_jolt_verifier::error::BinaryJoltVerifierError;
use binary_jolt_verifier::program::ProgramMode;
use binary_jolt_verifier::proof::inspect_checked;
use binary_jolt_verifier::transcript::RecordedTranscript;
use binary_jolt_verifier::verifier::{replay_bytes_in, replay_stages_in};
use jolt_field::{Ring, F128};
use jolt_transcript::{ClaimDomain, ClearDomain, Encoding, RuntimePrimeChallenge};
use std::borrow::Cow;
use tracer::emulator::elf_analyzer::test_elf::{build_elf64, StrtabOrder};

#[derive(Clone)]
struct Hidden;

/// Counts the wire values it reads, its auxiliary products and the product
/// pairs of its terminal checks, and runs the BitZ front over `P`. With
/// `reject`, it rejects the width-two reads of Keccak GKR events.
#[derive(Default)]
struct Opaque<P> {
    reads: usize,
    auxiliary: usize,
    pairs: usize,
    prime: P,
    reject: bool,
    keccak: bool,
}

impl<P> ClaimDomain<F128> for Opaque<P> {
    type Value = Hidden;
    type Error = ();
    fn constant(&self, _: F128) -> Hidden {
        Hidden
    }
    fn add(&self, _: &Hidden, _: &Hidden) -> Hidden {
        Hidden
    }
    fn scale(&self, _: &Hidden, _: F128) -> Hidden {
        Hidden
    }
    fn define_auxiliary(&mut self, value: Hidden) -> Result<Hidden, ()> {
        Ok(value)
    }
    fn product(&mut self, x: Hidden, _: Hidden) -> Result<Hidden, ()> {
        self.auxiliary += 1;
        Ok(x)
    }
    fn products_into(
        &mut self,
        _: (Hidden, Hidden),
        rest: Vec<(Hidden, Hidden)>,
        _: Hidden,
    ) -> Result<(), ()> {
        self.pairs += 1 + rest.len();
        Ok(())
    }
    fn check_zero(&mut self, _: Hidden) -> Result<(), ()> {
        Ok(())
    }
}

impl<P: for<'q> PrimeDomain<'q>> StageDomain for Opaque<P> {
    fn private(&mut self, _: F128) -> Result<Hidden, BinaryJoltVerifierError> {
        self.reads += 1;
        Ok(Hidden)
    }
    fn error(
        (): (),
        mismatch: impl FnOnce() -> BinaryJoltVerifierError,
    ) -> BinaryJoltVerifierError {
        mismatch()
    }
    fn prime<W: PrimeWork>(&mut self, work: W) -> Result<W::Output, BinaryJoltVerifierError> {
        Ok(work.run(&mut self.prime))
    }
    fn coefficients<'a>(
        &mut self,
        wire: &'a [F128],
    ) -> Result<Cow<'a, [Hidden]>, BinaryJoltVerifierError> {
        if self.reject && self.keccak && wire.len() == 2 {
            return Err(BinaryJoltVerifierError::HiddenValue { check: "round" });
        }
        self.reads += wire.len();
        Ok(Cow::Owned(vec![Hidden; wire.len()]))
    }
    fn receive(&mut self, event: &EventId<'_>) {
        self.keccak = event.stage == SEND_STAGE;
    }
}

/// The PIOP's events, sent residues, products and checks.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct Tally {
    events: usize,
    sends: usize,
    products: usize,
    checks: usize,
}

impl<'q> ClaimDomain<Residue<'q>> for Tally {
    type Value = Hidden;
    type Error = ();
    fn constant(&self, _: Residue<'q>) -> Hidden {
        Hidden
    }
    fn add(&self, _: &Hidden, _: &Hidden) -> Hidden {
        Hidden
    }
    fn scale(&self, _: &Hidden, _: Residue<'q>) -> Hidden {
        Hidden
    }
    fn define_auxiliary(&mut self, _: Hidden) -> Result<Hidden, ()> {
        Err(())
    }
    fn product(&mut self, x: Hidden, _: Hidden) -> Result<Hidden, ()> {
        self.products += 1;
        Ok(x)
    }
    fn products_into(
        &mut self,
        _: (Hidden, Hidden),
        _: Vec<(Hidden, Hidden)>,
        _: Hidden,
    ) -> Result<(), ()> {
        Err(())
    }
    fn check_zero(&mut self, _: Hidden) -> Result<(), ()> {
        self.checks += 1;
        Ok(())
    }
}

impl<'q> PrimeDomain<'q> for Tally {
    fn private(&mut self, _: Residue<'q>) -> Hidden {
        self.sends += 1;
        Hidden
    }
    fn error(
        (): (),
        mismatch: impl FnOnce() -> BinaryJoltVerifierError,
    ) -> BinaryJoltVerifierError {
        mismatch()
    }
    fn receive(&mut self, _: PiopSend) {
        self.events += 1;
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Term {
    One,
    Send(usize),
    Product(usize),
}

/// Canonical coefficients over the terms, under the recorded modulus.
type Form = Vec<(Term, u128)>;

fn canonical(x: Residue<'_>) -> u128 {
    u128::from_le_bytes(x.encode().as_ref().try_into().unwrap())
}

/// Records each check as an equation in the sent residues and the products.
#[derive(Default)]
struct Recording {
    q: u128,
    events: usize,
    sends: Vec<u128>,
    products: Vec<(Form, Form)>,
    checks: Vec<Form>,
}

/// `form` at the sent residues `sends` and the products before it.
fn eval<'q>(
    fq: &ProofPrime<'q>,
    (sends, products): (&[u128], &[Residue<'q>]),
    form: &Form,
) -> Residue<'q> {
    form.iter().fold(fq.zero(), |sum, &(term, c)| {
        let value = match term {
            Term::One => fq.one(),
            Term::Send(i) => fq.from_canonical(sends[i]).unwrap(),
            Term::Product(j) => products[j],
        };
        fq.add(sum, fq.mul(fq.from_canonical(c).unwrap(), value))
    })
}

impl Recording {
    fn tally(&self) -> Tally {
        Tally {
            events: self.events,
            sends: self.sends.len(),
            products: self.products.len(),
            checks: self.checks.len(),
        }
    }

    /// Whether every recorded equation holds at the sent values.
    fn holds(&self) -> bool {
        with_modulus(self.q, |fq| {
            let mut products = Vec::new();
            for (x, y) in &self.products {
                let at = |form| eval(&fq, (&self.sends, &products), form);
                products.push(fq.mul(at(x), at(y)));
            }
            let at = |form| eval(&fq, (&self.sends, &products), form);
            self.checks.iter().all(|check| at(check) == fq.zero())
        })
        .unwrap()
    }
}

impl<'q> ClaimDomain<Residue<'q>> for Recording {
    type Value = Form;
    type Error = ();
    fn constant(&self, value: Residue<'q>) -> Form {
        vec![(Term::One, canonical(value))]
    }
    fn add(&self, x: &Form, y: &Form) -> Form {
        [x.as_slice(), y].concat()
    }
    fn scale(&self, x: &Form, s: Residue<'q>) -> Form {
        let scaled = |c| canonical(Residue::<'q>::from_u128(c) * s);
        x.iter().map(|&(term, c)| (term, scaled(c))).collect()
    }
    fn define_auxiliary(&mut self, _: Form) -> Result<Form, ()> {
        Err(())
    }
    fn product(&mut self, x: Form, y: Form) -> Result<Form, ()> {
        self.products.push((x, y));
        Ok(vec![(Term::Product(self.products.len() - 1), 1)])
    }
    fn products_into(&mut self, _: (Form, Form), _: Vec<(Form, Form)>, _: Form) -> Result<(), ()> {
        Err(())
    }
    fn check_zero(&mut self, value: Form) -> Result<(), ()> {
        self.checks.push(value);
        Ok(())
    }
}

impl<'q> PrimeDomain<'q> for Recording {
    fn private(&mut self, wire: Residue<'q>) -> Form {
        self.q = Residue::<'q>::modulus();
        self.sends.push(canonical(wire));
        vec![(Term::Send(self.sends.len() - 1), 1)]
    }
    fn error(
        (): (),
        mismatch: impl FnOnce() -> BinaryJoltVerifierError,
    ) -> BinaryJoltVerifierError {
        mismatch()
    }
    fn receive(&mut self, _: PiopSend) {
        self.events += 1;
    }
}

fn program(configuration: Configuration, mode: ProgramMode, body: &[u32]) -> Prepared {
    let elf = build_elf64(
        &[body, &[asm::jolt_success()]].concat(),
        &[],
        StrtabOrder::GnuLd,
    );
    fixture::prepare_elf(&elf, configuration, mode, &[])
}

fn proof(prepared: &Prepared) -> Vec<u8> {
    let backend = BinaryJoltBackend::optimized();
    prove(
        &prepared.preprocessing,
        &prepared.statement,
        &prepared.witness,
        &backend,
    )
    .unwrap()
}

/// Where the stages of an honest proof end over an opaque domain.
enum End {
    /// The full clear verifier's column-point draw.
    ColumnDraw,
    /// Sheet growth: the column partials, with no column-point draw.
    ColumnPartials,
}

/// Replays the stages of an honest proof of `prepared` over an opaque domain
/// and checks that they end at the column-point draw if `column_draw`, and
/// otherwise at the end of the full clear transcript.
fn reaches_the_openings<P: for<'q> PrimeDomain<'q> + Default>(
    prepared: &Prepared,
    proof: &[u8],
    column_draw: bool,
) -> Opaque<P> {
    let mut opaque = Opaque::<P>::default();
    let (hidden, _) =
        replay_stages_in::<RecordedTranscript, _, _>(request(prepared, proof), &mut opaque)
            .unwrap();
    let full =
        replay_bytes_in::<RecordedTranscript, _, _>(request(prepared, proof), &mut ClearDomain)
            .unwrap();
    let end = hidden.events().len();
    let column_point = (full.draws().iter())
        .rfind(|draw| draw.caller.file().ends_with("verifier/openings.rs"))
        .map(|draw| draw.event + 1);
    assert_eq!(column_point, column_draw.then_some(end));
    assert!(column_draw || end == full.events().len());
    assert_eq!(hidden.events(), &full.events()[..end]);
    assert!(opaque.reads > 0 && opaque.auxiliary + opaque.pairs > 0);
    opaque
}

// keep: (c) each proof below reaches the openings over an opaque domain at the
// pinned counts, and M's integer PIOP and exponent target checks hold at its
// sent residues; (b) with shared ticks, a domain's rejected Keccak round read
// wins over the round nonce it leaves unread
#[test]
fn stages_run_over_an_opaque_domain() {
    let plain = [asm::addi(5, 0, 1), asm::addi(6, 5, 1)];
    let zbc = [
        asm::auipc(20, 0),
        asm::addi(20, 20, -8),
        asm::addi(2, 0, 3),
        asm::addi(4, 0, 5),
        fixture::binary_word(0x33, 5, 1, 12, 2, 4),
        fixture::binary_word(0xb, 0x60, 0, 8, 2, 4),
    ];
    let keccak = [
        asm::addi(10, 0, 1),
        asm::slli(10, 10, 31),
        asm::addi(10, 10, 1024),
        0xc200_000b,
    ];
    let straddle = [
        asm::auipc(5, 1),
        asm::addi(6, 0, 7),
        asm::sh(5, 6, 7),
        asm::lh(10, 5, 7),
    ];
    let (public, committed) = (ProgramMode::Public, ProgramMode::Committed);
    let rv64i = Configuration::RV64I;
    let mul = [
        asm::addi(3, 0, 3),
        asm::addi(4, 0, 5),
        0x0231_82b3,
        0x0241_e2b3,
    ];
    let shared = [mul, keccak].concat();
    let rows: [(_, _, &[u32], _, _); 7] = [
        (rv64i, public, &plain, End::ColumnDraw, None),
        (rv64i, committed, &plain, End::ColumnDraw, None),
        (
            rv64i.with(Addon::Zbc).with(Addon::Xgf128),
            public,
            &zbc,
            End::ColumnDraw,
            None,
        ),
        (
            rv64i.with(Addon::Xkeccak),
            public,
            &keccak,
            End::ColumnPartials,
            Some((1895, 39, 74)),
        ),
        (
            rv64i.with(Addon::Zicclsm),
            committed,
            &straddle,
            End::ColumnDraw,
            Some((1001, 31, 64)),
        ),
        (
            rv64i.with(Addon::M),
            public,
            &mul,
            End::ColumnDraw,
            Some((539, 24, 47)),
        ),
        (
            rv64i.with(Addon::M).with(Addon::Xkeccak),
            public,
            &shared,
            End::ColumnPartials,
            Some((2027, 46, 88)),
        ),
    ];
    for (configuration, mode, body, end, counts) in rows {
        let prepared = program(configuration, mode, body);
        let proof = proof(&prepared);
        let opaque = match end {
            End::ColumnDraw => reaches_the_openings::<Tally>(&prepared, &proof, true),
            End::ColumnPartials => reaches_the_openings::<Tally>(&prepared, &proof, false),
        };
        if let Some(counts) = counts {
            assert_eq!((opaque.reads, opaque.auxiliary, opaque.pairs), counts);
        }
        if body == shared.as_slice() {
            let verifier = prepared.preprocessing.verifier();
            let checked = inspect_checked(&proof, verifier, &prepared.statement).unwrap();
            assert!(checked.chains().unwrap().has_shared_ticks());
            let mut rejects = Opaque::<Tally> {
                reject: true,
                ..Opaque::default()
            };
            let result = replay_stages_in::<RecordedTranscript, _, _>(
                request(&prepared, &proof),
                &mut rejects,
            );
            assert!(matches!(
                result,
                Err(BinaryJoltVerifierError::HiddenValue { check: "round" })
            ));
        }
        if configuration == rv64i.with(Addon::M) {
            let recorded = reaches_the_openings::<Recording>(&prepared, &proof, true);
            assert!(recorded.prime.holds());
            let last = recorded.prime.sends.len() - 1;
            let target = recorded.prime.checks.last().unwrap().as_slice();
            assert!(matches!(target, &[(Term::Send(send), 1), (Term::One, _)] if send == last));
            let tally = Tally {
                events: 13,
                sends: 35,
                products: 4,
                checks: 3,
            };
            assert_eq!([opaque.prime, recorded.prime.tally()], [tally; 2]);
        }
    }
}
