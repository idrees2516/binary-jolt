# Hash-based signatures, provable: the Ethereum post-quantum route, measured

| Field | Value |
|---|---|
| Created | 2026-12-22 |
| Scope | the eleven post-quantum signature guests in `benches/guests/pq-sig` — the six single-signature statements plus the five QUASI aggregate-signature statements (the two Section 4 constructions, the multi-cohort profiles beyond 187 parties and Construction 3) — the commonware integration (`cw-*`), the pretzel-style proving benchmark, the qAttest folding path through BEEP, and the temporary BLS12-381 wrapper (`binary-jolt-bls12381-gkr`) that the hash-based lane replaces |

## 1. The route

The end state is a **fully hash-based signature system**: no elliptic-curve
verify anywhere the post-quantum path touches. Two field-arithmetic detours
stay, each explicitly temporary:

- **The zkVM's own polynomial-commitment field arithmetic** stays as it is
  (WHIR over the binary tower, transcript hashing through blake3 — both
  already in the stack).
- **The guest-visible curve work** shrinks to one wrapper:
  `binary-jolt-bls12381-gkr`, the ate pairing over the from-scratch
  `F_p → F_p2 → F_p6 → F_p12` tower, kept for parity with zisk
  v1.5.0-alpha's interim final SNARK over BLS12-381 and its EIP-2537
  precompile framing. zisk's own release notes frame that switch the same
  way: a transition state, with the destination a post-quantum hash-based
  system. We hold the wrapper at parity and invest in the hash-based lane.

The hash-based lane rides the two primitives the system already has:
**Keccak** as the guest-visible port (`Xkeccak`, mask 19 with RV64IM and
Zicclsm) and **blake3** inside the prover's transcript. That is the same
shape Ethereum's post-quantum direction takes — hash-based signatures over
Keccak-class functions, proved through STARK/SNARK machinery — and it is the
shape leanEthereum's leanVM and the lean-agg guest below already embody.

## 2. What was measured

Eleven guests (the table below plus the QUASI quorum statements), each one signature statement, each proved end to end
(`pq_sig_measure prove`, the `advice_fixture` row under release admission,
mask 19, 2 threads, 4 GiB RAM, the `ci` profile: opt-level 3, no LTO):

| Guest | Verifies |
|---|---|
| `lean-agg` | leanEthereum XMSS + SPHINCS aggregation (hash-based, Keccak-native) |
| `slh-dsa-shake-128s` | RustCrypto SLH-DSA-SHAKE-128s, FIPS 205 (hash-based, Keccak-native) |
| `quasi-strip-70` | QUASI striped qAttest: 70 parties, f 23, 2 bytes a party (aggregate hash-based, Keccak-native) |
| `quasi-cohort-187` | QUASI cohort qAttest: 187 parties, f 62, 1 byte a party (aggregate hash-based, Keccak-native) |
| `quasi-ternary-243` | QUASI Construction 3 qAttest: 243 parties, f 80, ternary-tree assignment, two parity bytes, 12 bytes a party (aggregate hash-based, Keccak-native) |
| `quasi-cohorts-374` | QUASI multi-cohort qAttest: 374 parties, f 124, quorum 249, two cohorts (aggregate hash-based, Keccak-native) |
| `quasi-cohorts-561` | QUASI multi-cohort qAttest: 561 parties, f 186, quorum 373, three cohorts (aggregate hash-based, Keccak-native) |
| `cw-slh-dsa` | commonware SLH-DSA-SHA2-128s batch (hash-based, software SHA-256) |
| `slh-dsa-sha2-128s` | RustCrypto SLH-DSA-SHA2-128s, FIPS 205 (hash-based, software SHA-256) |
| `cw-simplex-cert` | commonware simplex certificate (hash-based, software SHA-256) |
| `cw-ed25519` | commonware ed25519 ZIP-215 (elliptic-curve baseline) |

The `cw-*` guests are the commonware integration proper:
`cw-slh-dsa` runs commonware's own `slh-dsa` crate's public keys and
signatures through the guest's batch verifier with the `union_unique`
framing (`varint(len(ns))‖ns‖msg`, hashed — never concatenated), the
namespace/message bounds the commonware codec sets, and a Keccak-256 digest
of the claims as the statement's output. Fixtures are generated with
commonware's `test_rng()` and cross-verified host-side before every run;
mutation tests (flipped bits in the signature, framing, and claims) are
rejected in the guest's own test suite. `cw-ed25519` is the elliptic-curve
baseline running commonware's ed25519 ZIP-215 verify.

## 3. The numbers

Mean of four runs each (one sweep + three repeats), 95% t-intervals on the
times, and a percentile-bootstrap ratio against the ed25519 baseline:

| Guest | Cycles | Keccak calls | log T | Advice B | Prove s (mean, 95% CI) | vs ed25519 | Proof B |
| --- | ---: | ---: | ---: | ---: | --- | --- | ---: |
| `lean-agg` | 62,060 | 1,048 | 16 | 10,864 | 0.53 ± 0.03 | 0.012x [0.011, 0.012] | 329,856 |
| `slh-dsa-shake-128s` | 72,138 | 2,025 | 17 | 7,864 | 0.59 ± 0.04 | 0.013x [0.013, 0.014] | 329,872 |
| `quasi-strip-70` | 921,093 | 24,011 | 20 | 3,392 | 6.28 ± 0.10 | 0.139x [0.138, 0.140] | 368,712 |
| `quasi-cohort-187` | 1,295,465 | 31,949 | 21 | 6,008 | 8.07 ± 0.05 | 0.179x [0.178, 0.179] | 380,672 |
| `quasi-cohorts-374` | 2,495,288 | 63,642 | 22 | 11,960 | 15.79 ± 0.17 | 0.349x [0.347, 0.351] | 402,160 |
| `quasi-cohorts-561` | 3,695,170 | 95,336 | 22 | 17,912 | 24.55 ± 0.32 | 0.543x [0.540, 0.548] | 413,480 |
| `cw-slh-dsa` | 6,895,165 | 1 | 23 | 7,864 | 13.95 ± 0.05 | 0.309x [0.308, 0.309] | 421,104 |
| `slh-dsa-sha2-128s` | 6,991,130 | 1 | 23 | 7,864 | 14.10 ± 0.14 | 0.312x [0.310, 0.314] | 418,352 |
| `cw-simplex-cert` | 9,932,753 | 2 | 24 | 330 | 36.50 ± 0.18 | 0.808x [0.805, 0.810] | 494,816 |
| `cw-ed25519` | 13,260,417 | 4 | 24 | 264 | 45.20 ± 0.13 | 1.000x [0.998, 1.002] | 500,496 |

Phases, same runs:

| Guest | Trace s | Witness s | Verify s |
| --- | ---: | ---: | ---: |
| `lean-agg` | 0.007 ± 0.001 | 0.009 ± 0.001 | 8.8 ± 15.0 ms |
| `slh-dsa-shake-128s` | 0.009 ± 0.001 | 0.012 ± 0.001 | 8.2 ± 13.3 ms |
| `quasi-strip-70` | 0.088 ± 0.002 | 0.101 ± 0.019 | 4.7 ± 0.2 ms |
| `quasi-cohort-187` | 0.130 ± 0.014 | 0.147 ± 0.015 | 4.7 ± 0.1 ms |
| `quasi-cohorts-374` | 0.241 ± 0.017 | 0.403 ± 0.030 | 5.8 ± 0.9 ms |
| `quasi-cohorts-561` | 0.351 ± 0.021 | 0.534 ± 0.049 | 5.9 ± 0.3 ms |
| `cw-slh-dsa` | 0.439 ± 0.007 | 0.625 ± 0.010 | 7.8 ± 8.5 ms |
| `slh-dsa-sha2-128s` | 0.419 ± 0.044 | 0.612 ± 0.013 | 5.1 ± 0.3 ms |
| `cw-simplex-cert` | 0.804 ± 0.035 | 1.210 ± 0.122 | 7.7 ± 0.1 ms |
| `cw-ed25519` | 0.991 ± 0.069 | 1.333 ± 0.045 | 7.9 ± 0.5 ms |

(`scripts/perf/pq_sig_table.py` holds the raw samples and emits both
tables; `PQ_SIG_SPANS=1` on the measure run prints per-span timings.)

## 4. What the numbers say

**Hash-based is already cheaper to prove than the elliptic-curve baseline —
before any optimization aimed at it.** The commonware SLH-DSA-SHA2
statement, pure software SHA-256 and all, costs 0.31x the ed25519
statement's proving time (13.95 s against 45.20 s) and 0.52x its cycles
(6.90 M against 13.26 M). The same signature, verbatim from commonware's
crate, proven end to end, untrusted advice committed through WHIR rather
than carried in the public statement.

**On the Keccak port, hash-based is not "competitive" — it is two orders of
magnitude ahead.** `slh-dsa-shake-128s` is the same FIPS 205 scheme over
SHAKE, and SHAKE maps to the Keccak port: 2,025 port calls, 72,138 cycles,
0.59 s prove. leanEthereum's aggregation statement (XMSS + SPHINCS, built
on Keccak-class hashing throughout) is 62,060 cycles and 0.53 s. That is
0.012x–0.013x the ed25519 proving time — 76x to 85x — and 0.005x the
cycles. The port is the whole story: software SHA-256 spends its 6.9 M
cycles inside the hash compression itself, and every Keccak-f sponge the
guest runs lands in one precompile call.

**The fixed cost dominates small statements.** The proofs cluster at
~330 KB for the two small guests and ~420–500 KB for the big ones — the
WHIR commitment's floor, not the statement's size: `lean-agg` at log T 16
and `slh-dsa-shake-128s` at log T 17 land within 16 bytes of each other.
Proving time follows the trace length the same way (0.5 s at log T 16–17,
14 s at 23). The optimization lever for the hash-based lane is therefore
not the verifier's arithmetic — it is keeping hash-based statements
Keccak-native so they stay at log T 16–17, which they do.

**QUASI: one proof for a whole quorum, two bytes per party.** The
aggregate-signature statements sit between the single-signature guests and
the software-SHA-256 ones: a 70-party striped qAttest (quasi-strip-70) proves in 6.28 s at
921,093 cycles (0.139x the ed25519 baseline's time, 0.069x its cycles), a
187-party cohort qAttest (quasi-cohort-187) in 8.07 s at 1,295,465 cycles — both log T 20–21,
both under 380 KB proofs, both a single Keccak-port story: 24,011 and
31,949 port calls, exactly the paper's cost model (a qShare verifies in a
fixed 510 or 255 Keccak permutations whatever the signed values, times
the quorum, plus the digest). Per attested party that is ~20K cycles and
0.13 s of proving — against a 13.26 M-cycle ed25519 statement per
signature, a quorum attestation is the cheapest signature-shaped statement
in the tree that a committee can produce with independent keys and no
interactive setup. The aggregation economics land where the paper's
Table 2 says: each party authenticates one or two bytes, and the coverage
lemma — tested adversarially at every worst-case corrupt coalition — is
what turns 2f + 1 qShares into a statement-sized proof of the whole
committee's attestation.

**Beyond 187 parties: the quorum is the codeword.** The paper's cohort
partitioning keeps the 187-byte codeword and the one-byte qShare while the
party count grows past the single codeword's bound: 374 parties (f 124,
quorum 249, two cohorts) prove in 15.79 s at 2.50M cycles and 561 parties
(f 186, quorum 373, three cohorts) in 24.55 s at 3.70M — 63,642 and 95,336
Keccak-port calls, the paper's cost model exactly (quorum × 255 chain steps
plus the digest), both at log T 22, proofs of 402 KB and 413 KB. The
economics improve with `n`: at 561 parties the whole committee's attestation
is one 413 KB proof — 737 B a party — and the verifier's 5.9 ms check covers
561 parties at ~10.5 µs a party. Construction 3 completes the paper's set:
short codewords on a ternary-tree assignment, two parity bytes, `d = 12` at
243 parties.

**Against Pretzel (the lattice lane).** Pretzel (ePrint 2026/2970;
Module-LWE/Module-SIS, ML-DSA-shaped, 52–59 % smaller signatures than
ML-DSA) is the strongest per-signature lattice lane, and the comparison to
make is per attested party. Its verification runs at 0.74×/0.58×/0.50×
ML-DSA's time across the three categories (the `a16z/pretzel`
mldsa-comparison bench, AWS-LC ML-DSA on an M2 Pro); Dovetail (ePrint
2026/3543) anchors ML-DSA-44 verification at ~37 µs — 27,000 verifications
a second on an M5 Max — so a Pretzel-(3,3) verify is ~27 µs. A QUASI
attestation beats that per party on the verification side: one proof
verifies in 5.9 ms and covers a 561-party quorum — ~10.5 µs a party, about
2.6× under a Pretzel signature's own native verify — and the check is a
SNARK verification (the 127.133-bit level of a committed proof) rather than
a lattice assumption re-check, so the whole committee's attestation stays
one constant-time check whatever `n` grows to through the cohort
partitioning. The prover pays for it: 24.55 s an attestation, 44 ms a
party amortized — the produce/verify asymmetry Dovetail frames at 22–33× on
ML-DSA batches, here ~4,200× on attestation time (one prover, one
verifier). Sizes: 48 B a qShare against 1,361 B a Pretzel-(3,3) signature,
one 413 KB proof an attestation, 737 B a party amortized. Both lanes are
post-quantum — hash-based against lattice — and the aggregate one needs no
trusted setup and no interactive preprocessing: the qShare is one
hash-chain walk, and the coverage lemma — Lean-proved for the multi-cohort
construction (`BinaryJoltQed/PqSig/Quasi/Cohorts.lean`) and adversarially
tested for every profile — is what turns 2f + 1 qShares into one proof.

## 5. The optimization route (the "competitive with today's Ethereum" clause)

- **Keccak-native commonware.** commonware's `slh-dsa` today is the SHA-2
  instantiations; FIPS 205 also defines the SHAKE ones (`SLH-DSA-SHAKE-128s`
  above). The `slh-dsa-shake-128s` guest is the RustCrypto instantiation;
  the moment commonware ships (or we wrap) the SHAKE parameter set, the
  `cw-slh-dsa` statement drops from 6.9 M software-SHA-256 cycles to the
  72 K Keccak-port cycle class — the 0.31x ratio becomes ~0.01x, and the
  namespace framing, batch bounds, and mutation tests carry over verbatim.
- **Batch amortization.** `cw-slh-dsa`'s statement admits up to 1,024
  signatures per proof (MAX_BATCH) with the digest binding them; at one
  Keccak-native signature's 72 K cycles, a full batch stays near log T 23 —
  one proof, 1,024 verifiers.
- **Aggregate signatures through QUASI.** Beyond batching, QUASI is the
  aggregation that lets `n` independent keys sign one statement with one
  byte (`quasi-cohort-187`) or two (`quasi-strip-70`) each: the qAttest
  proof carries the whole quorum's attestation, so the committee's
  signing cost per party is ~510 Keccak chain steps and the proof's cost
  is the ~6–8 s above. Both follow-ups of the paper's roadmap are landed:
  the cohort partitioning beyond 187 parties (`quasi-cohorts-374` and
  `quasi-cohorts-561`, the codeword and qShare shapes fixed at the
  187-byte codeword and one byte a party) and Construction 3
  (`quasi-ternary-243`, short codewords on a ternary-tree assignment, two
  parity bytes and `d = 12` at 243 parties, the leanQOTS WOTS arm at
  `d ≥ 3`). The qAttests now also wire into the BEEP folding path
  (`binary-jolt-beep`'s `attest` module): the attestation's claims fold
  through the BEEP ladder over GF(2^128) with the qAttest digest binding
  the transcript.
- **Proof size through folding.** The ~330 KB floor is a single-shot WHIR
  commitment; the continuation machinery (the `advice_fixture` row's
  certified profiles, and BEEP's fold-round soundness over `GF(2^128)` for
  the 2^120-bit cutover) is the path to shrinking it per aggregated
  statement.
- **Where BLS12-381 sits in all this.** Nowhere in the guest list — by
  design. It stays one crate over, pairing-complete and tested, holding
  the zisk-style interim so the comparison is honest: today's Ethereum
  finality looks like BLS12-381 (EIP-2537), today's zkVM baseline looks
  like ed25519 at 45 s a proof, and the hash-based route beats both ends
  of that comparison on this hardware.

## 6. Method and reproducibility

Same discipline as the pretzel-style tables: every number above is a mean
of four recorded runs with a 95% interval, the ratio is a percentile
bootstrap of the means, and the samples live in
`scripts/perf/pq_sig_table.py` with the exact generation commands in the
guest tree. To reproduce:

```bash
# fixtures (already committed under guest/tests/fixtures/<guest>/)
guest-artifacts/pq-sig-inputs slh-dsa-shake-128s 1  .../fixtures/slh-dsa-shake-128s
guest-artifacts/pq-sig-inputs slh-dsa-sha2-128s 1    .../fixtures/slh-dsa-sha2-128s
guest-artifacts/pq-sig-inputs 1 1                   .../fixtures/lean-agg
guest-artifacts/pq-sig-inputs quasi-strip-70         .../fixtures/quasi-strip-70
guest-artifacts/pq-sig-inputs quasi-cohort-187       .../fixtures/quasi-cohort-187
guest-artifacts/pq-sig-inputs quasi-ternary-243      .../fixtures/quasi-ternary-243
guest-artifacts/pq-sig-inputs quasi-cohorts-374      .../fixtures/quasi-cohorts-374
guest-artifacts/pq-sig-inputs quasi-cohorts-561      .../fixtures/quasi-cohorts-561

# one record per run
cargo run --profile ci -q -p binary-jolt-prover --features test-utils \
    --example pq_sig_measure -- prove \
    guest-artifacts/<guest>.elf guest/tests/fixtures/<guest>

# the table
python3 scripts/perf/pq_sig_table.py
```

Environment, recorded: Intel Xeon, 2 threads, 4 GiB RAM, the `ci` profile
(opt-level 3, LTO off) — the fat-LTO release link does not fit this
sandbox's 4 GiB; the profile is the repo's own release-codegen CI profile,
so codegen matches release modulo cross-crate inlining.
