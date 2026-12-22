//! The from-scratch tower and the ate pairing walk against the Python-verified
//! ground truth: every layer's arithmetic, the generators, the Miller loop's output
//! and the final exponentiation's — the textbook ate pairing `f_{|z|}(P)^((p^12-1)/r)`,
//! whose output the Python model confirms has order `r`. The blst library computes the
//! same pairing through a different Miller-line convention and an optimized final
//! exponentiation, so its intermediate values differ; the generators are pinned from
//! blst's serializations.

use binary_jolt_bls12381_gkr::fp2::Fp2;
use binary_jolt_bls12381_gkr::fp6::{Fp12, Fp6};
use binary_jolt_bls12381_gkr::pairing;
use binary_jolt_bls12381_gkr::FINAL_EXPONENT;

/// The G1 generator's coordinates, the blst serialization.
const G1: (&str, &str) = (
    "0x17f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bb",
    "0x08b3f481e3aaa0f1a09e30ed741d8ae4fcf5e095d5d00af600db18cb2c04b3edd03cc744a2888ae40caa232946c5e7e1",
);

/// The G2 generator's coordinates, the blst serializations of the two `Fp2` words each.
const G2: ([&str; 2], [&str; 2]) = (
    [
        "0x024aa2b2f08f0a91260805272dc51051c6e47ad4fa403b02b4510b647ae3d1770bac0326a805bbefd48056c8c121bdb8",
        "0x13e02b6052719f607dacd3a088274f65596bd0d09920b61ab5da61bbdc7f5049334cf11213945d57e5ac7d055d042b7e",
    ],
    [
        "0x0ce5d527727d6e118cc9cdc6da2e351aadfd9baa8cbdd3a76d429a695160d12c923ac9cc3baca289e193548608b82801",
        "0x0606c4a02ea734cc32acd2b02bc28b99cb3e287e85a763af267492ab572e99ab3f370d275cec1da1aaa9075ff05f79be",
    ],
);

/// The Miller loop's output over the generators, the Python-verified value: twelve words.
const MILLER: [&str; 12] = [
    "144abb1a97a3d65527f2a479175a569855eeda1a0e616cfdc258bdb1c8b9fa096ad09965fd55f9801343d28e92e6640b",
    "13413bd2925a9e1b08112f7f4e35d5813c459301afd9b9fbc9764fa22aa315cc2dce1b336faff13a4d7f97b73a87a737",
    "1061bed179b9d8d27ccb35aeb12e95b39e524f50fa674db41c90542ffa28c661a2f75846365765403354400ca26e00f2",
    "1927491641e856fb775de263f806a58db114870fe05a58c85edfce0b8378c53c486244480d13fee441ebbe35dde4520e",
    "01a542de4684f6373e2a21d822117173950bff0915eb782c284b2afa32c9ffed3a168c2ac29c427e095a2f06f209db39",
    "170e1174852d019b09b0da3c14841d6cdd4b79171b9e3e6a1e7efbd5d2a6de5e2cd8853e4f98d0e32156c3319c9f3191",
    "08e9b8ecf2062cc25d7b96c2d6a0eced586e9514b44c8e24981fcc3f3616544badd4b8ad2322faf9c6cadd6ba76ff225",
    "062404c63b14c63f4f04ea36ef3273bfb6c1a989f479e3408f394c6b77561439505026865930f33f84d377368440b46b",
    "16eb41cedc4f48468ed032827dda664e5a438a8326db3a58077038a73ea68695f8e5e9edef0166151f4ad3615e90fefb",
    "0d44425546d929d91dc76e5b6ffe39f45ba4943145b68ff245486dc938f498264e1835583f9945ae30304d89b5b945ac",
    "0d13f189aed8d56e2abcc00f3f88c557cda59c8df5feb6146a7c2f3d23b717955271309cb8cb3710deea7cc684596720",
    "0938d7ecbc1acd872d07244ae9f42320525ba7f16b3bf8283bbf930dfce998ee0c078a6ecbf2b287423150dd6d47cdb9",
];

/// The final exponentiation's output over the generators, the Python-verified value.
const PAIRED: [&str; 12] = [
    "11619b45f61edfe3b47a15fac19442526ff489dcda25e59121d9931438907dfd448299a87dde3a649bdba96e84d54558",
    "153ce14a76a53e205ba8f275ef1137c56a566f638b52d34ba3bf3bf22f277d70f76316218c0dfd583a394b8448d2be7f",
    "095668fb4a02fe930ed44767834c915b283b1c6ca98c047bd4c272e9ac3f3ba6ff0b05a93e59c71fba77bce995f04692",
    "16deedaa683124fe7260085184d88f7d036b86f53bb5b7f1fc5e248814782065413e7d958d17960109ea006b2afdeb5f",
    "09c92cf02f3cd3d2f9d34bc44eee0dd50314ed44ca5d30ce6a9ec0539be7a86b121edc61839ccc908c4bdde256cd6048",
    "111061f398efc2a97ff825b04d21089e24fd8b93a47e41e60eae7e9b2a38d54fa4dedced0811c34ce528781ab9e929c7",
    "01ecfcf31c86257ab00b4709c33f1c9c4e007659dd5ffc4a735192167ce197058cfb4c94225e7f1b6c26ad9ba68f63bc",
    "08890726743a1f94a8193a166800b7787744a8ad8e2f9365db76863e894b7a11d83f90d873567e9d645ccf725b32d26f",
    "0e61c752414ca5dfd258e9606bac08daec29b3e2c57062669556954fb227d3f1260eedf25446a086b0844bcd43646c10",
    "0fe63f185f56dd29150fc498bbeea78969e7e783043620db33f75a05a0a2ce5c442beaff9da195ff15164c00ab66bdde",
    "10900338a92ed0b47af211636f7cfdec717b7ee43900eee9b5fc24f0000c5874d4801372db478987691c566a8c474978",
    "1454814f3085f0e6602247671bc408bbce2007201536818c901dbd4d2095dd86c1ec8b888e59611f60a301af7776be3d",
];

/// The field element of a big-endian hex string.
fn field_from_hex(hex: &str) -> [u32; 12] {
    let digits = hex.strip_prefix("0x").unwrap_or(hex);
    let mut out = [0u32; 12];
    for (k, chunk) in digits.as_bytes().rchunks(8).enumerate() {
        out[k] =
            u32::from_str_radix(core::str::from_utf8(chunk).expect("hex"), 16).expect("hex limbs");
    }
    out
}

/// The field element as a big-endian hex string.
fn field_hex(x: &[u32; 12]) -> String {
    x.iter()
        .rev()
        .map(|w| format!("{w:08x}"))
        .collect::<Vec<_>>()
        .join("")
}

/// One `Fp12` element from twelve big-endian hex words, the blst serialization's order:
/// `c0.c0.fp0, c0.c0.fp1, c0.c1.fp0, …, c1.c2.fp1`.
fn fp12_from_hex(words: [&str; 12]) -> Fp12 {
    let mut out: Fp12 = [Fp6::default(), Fp6::default()];
    for (k, word) in words.iter().enumerate() {
        let duodecic = k / 6;
        let quadric = (k % 6) / 2;
        let index = k % 2;
        out[duodecic][quadric][index] = field_from_hex(word);
    }
    out
}

/// The `Fp12` element as a comparable string, the twelve words in tower order.
fn fp12_hex(a: &Fp12) -> String {
    let mut words: Vec<String> = Vec::new();
    for sextic in a {
        for quadric in sextic {
            for f in quadric {
                words.push(field_hex(f));
            }
        }
    }
    words.join(" ")
}

#[test]
fn the_miller_loop_matches_the_model() {
    let q_x: Fp2 = [field_from_hex(G2.0[0]), field_from_hex(G2.0[1])];
    let q_y: Fp2 = [field_from_hex(G2.1[0]), field_from_hex(G2.1[1])];
    let p = (field_from_hex(G1.0), field_from_hex(G1.1));
    let (miller, records) = pairing::miller_loop((&q_x, &q_y), (&p.0, &p.1));
    assert!(!records.is_empty());
    let expected = fp12_from_hex(MILLER);
    assert_eq!(fp12_hex(&miller), fp12_hex(&expected));
}

#[test]
fn the_final_exponentiation_matches_the_model() {
    let miller = fp12_from_hex(MILLER);
    let (paired, records) = pairing::final_exp(&miller, &FINAL_EXPONENT);
    assert!(!records.is_empty());
    let expected = fp12_from_hex(PAIRED);
    assert_eq!(fp12_hex(&paired), fp12_hex(&expected));
}
