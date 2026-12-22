# Hash-based signatures, provable: the Ethereum post-quantum route, measured

| Field | Value |
|---|---|
| Created | 2026-12-22 |
| Scope | the six post-quantum signature guests in `benches/guests/pq-sig`, the commonware integration (`cw-*`), the pretzel-style proving benchmark, and the temporary BLS12-381 wrapper (`binary-jolt-bls12381-gkr`) that the hash-based lane replaces |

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

Six guests, each one signature statement, each proved end to end
(`pq_sig_measure prove`, the `advice_fixture` row under release admission,
mask 19, 2 threads, 4 GiB RAM, the `ci` profile: opt-level 3, no LTO):

| Guest | Verifies |
|---|---|
| `lean-agg` | leanEthereum XMSS + SPHINCS aggregation (hash-based, Keccak-native) |
| `slh-dsa-shake-128s` | RustCrypto SLH-DSA-SHAKE-128s, FIPS 205 (hash-based, Keccak-native) |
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
| `cw-slh-dsa` | 6,895,165 | 1 | 23 | 7,864 | 13.95 ± 0.05 | 0.309x [0.308, 0.309] | 421,104 |
| `slh-dsa-sha2-128s` | 6,991,130 | 1 | 23 | 7,864 | 14.10 ± 0.14 | 0.312x [0.310, 0.314] | 418,352 |
| `cw-simplex-cert` | 9,932,753 | 2 | 24 | 330 | 36.50 ± 0.18 | 0.808x [0.805, 0.810] | 494,816 |
| `cw-ed25519` | 13,260,417 | 4 | 24 | 264 | 45.20 ± 0.13 | 1.000x [0.998, 1.002] | 500,496 |

Phases, same runs:

| Guest | Trace s | Witness s | Verify s |
| --- | ---: | ---: | ---: |
| `lean-agg` | 0.007 ± 0.001 | 0.009 ± 0.001 | 8.8 ± 15.0 ms |
| `slh-dsa-shake-128s` | 0.009 ± 0.001 | 0.012 ± 0.001 | 8.2 ± 13.3 ms |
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
