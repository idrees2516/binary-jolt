# Neighbor systems research: Pretzel, Microlotus and commonware against Binary Jolt

| Field | Value |
|---|---|
| Created | 2026-12-22 |
| Scope | a16z/pretzel, Holindauer/microlotus, commonwarexyz/monorepo: the papers, the implementations, and what each changes in this repository's direction |

## 1. What was studied and why

Three systems were chosen because each touches a different boundary of ours. **Pretzel**
(a16z frontier research; Centelles Hidalgo, Thaler, Georghiades — ePrint 2026/2970) is the
lattice signature whose *verification* is the workload a zkVM like ours would absorb if
post-quantum consensus signatures move on-chain. **Microlotus** (Holindauer; Lindauer, Vesely,
Fisch, Zeilberger) is the proof system closest to ours by construction — a binary-field
SNARK's mirror image over tiny fields of odd characteristic — and its Falcon multisignature
aggregation is the exact statement Pretzel does not have. **commonware** (the monorepo at
`commonwarexyz`, v2026.11.0) is the deployed consensus stack: the Ed25519/ML-DSA/SLH-DSA
certificates and the Simplex quorum artifacts whose verification-in-circuit is the practical
product of the first two studies. Sections 2-4 are the research; section 5 is what we built
against it this week (the commonware guests landed in the pq-sig crate); section 6 is the
direction.

## 2. Pretzel: compact lattice signatures, and what "aggregation" actually means here

### 2.1 The paper

*"Pretzel: Compact Lattice Signatures from Module-LWE and Module-SIS"* (ePrint 2026/2970,
November 2026) — Alberto Centelles Hidalgo (Imperial College), Justin Thaler (Georgetown),
Markos Georghiades (a16z). ML-DSA-style Fiat–Shamir with aborts over the ring
`R = Z[X]/(X^256 + 1)` with **q = 7681** (Kyber's modulus, 13 bits, fully split); three
parameter sets (3,3), (4,4), (5,5); signatures **1160/1361/1908 bytes** against ML-DSA's
2420/3309/4627 — 52-59% smaller at NIST categories 2/3/5 — with faster signing *and*
verification in every category (prepared verify 4.8 µs vs ML-DSA-65's 5.3 µs on the authors'
M2; fresh-path verify 0.55× of ML-DSA's time). The foundation is Gärtner's iterative
rejection sampling (CRYPTO 2025, ePrint 2024/2052); Pretzel beats SHUTTLE (the
ASIACRYPT 2026 successor, ePrint 2026/1991) by ~14% at category 3.

The novelty the paper defends: unlike ML-DSA and SHUTTLE, Pretzel's QROM unforgeability
needs **no self-target Module-SIS assumption** — Module-LWE + Module-SIS only — via an extra
verifier-side *secant check* that adapts Poremba's LWE-phase technique (ITCS 2023,
arXiv:2203.01610) to modules.

### 2.2 The verifier, precisely

The verification is a fixed-length, branch-free pass over 1361 bytes (4,4):
decode the zigzag/Rice-coded head (1280 coefficients, quotient bound 1088, ≤50 local-label
exceptions); compute `x = A_h·z_h + δ mod q` (5 NTT-domain columns, i.e. **4 forward + 4
inverse 256-point negacyclic NTTs + pointwise products** — roughly **14.5k mulmods mod
7681**); recover each interval label against the context; apply the response caps
(‖z‖∞ ≤ 288/255/450, ‖z‖₂ ≤ 1593/3068, the integer secant sum ≤ 30,850,912, ≤1088 Rice
quotients, ≤50 exceptions); recover the challenge as the parity of z₀; and require it to
equal `Fold(SHAKE256(pk-prefix, μ, ρ, U))` — the challenge hash input is **2916 bytes,
about 22 Keccak-f[1600] permutations**, with matrix/dither/integrity expansion pushing a
fresh-verify total to ~70 permutations and a **prepared verify to ~24-25** (the `PreparedPk`
pattern amortizes A₀ and the dither across verifications under one key — 4.8 µs vs
16.9 µs at (4,4)).

### 2.3 Aggregation: the finding that matters to us

**Nothing in the paper or the repository aggregates or batch-verifies Pretzel signatures.**
Grepping the 108-page paper for `batch|aggregat|amortiz|multi-signature` yields one
mundane hit (keygen cost amortized over signatures). What exists is (a) the
`PreparedPk` amortization and (b) the algebraic structure — every accepted response
satisfies `Hξ = C(U) − δ (mod q)`, so a random linear combination batches the *linear*
sub-relation across signatures, but the binding checks (caps, labels, per-signature FS
hash) stay per-signature. There is no BLS-style aggregate signature and none is cited.

So the user's phrase "aggregated lattice signatures in our like system" resolves to the
correct ambition, not an existing feature: **aggregation of lattice signatures is a
circuit-level artifact in our stack** — N identical fixed-shape verifications, all their
Keccak-f permutations in one `binary-jolt-keccak-gkr` batch (512+ permutations per sumcheck),
the NTT butterflies as one batched GKR/zerocheck family, same-key sets sharing the matrix
expansion, the whole folded by the BN254 wrapper into one L1-verifiable proof. Per
additional (4,4) signature: ~25 Keccak permutations + ~14.5k small-q mulmods + ~4k
lookups/compares — **Keccak dominates, and it is exactly the component we have already
optimized.** The paper's own `V_ID` interface (response-validity separated from
hash-equality) is the clean split for the two circuit claims, and its
`lean_correspondence_tests.rs` — checking Rust against a Lean model
(`PretzelTransport.Correspondence.vectors`) kept outside the repository — is direct
evidence the authors formalize the sampler in Lean, a natural collaboration surface for
BinaryJoltQed.

### 2.4 Cost mapping to our netlists

q = 7681 is 13 bits: per-coefficient arithmetic does **not** want our 256-bit ModExp lanes —
either a small-q lookup family in the planner registry (a 2^13-entry table) or binary-field
bit-decomposition (~169 ANDs per 13×13 product, a few hundred F₂ gates per mulmod, ~3-6M
gate-equivalents per prepared verify — negligible next to the Keccak batch). The NTT is a
fixed 8-layer butterfly network with public twiddles — a `pretzel-ntt-gkr` gadget analogous
to the Keccak GKR crate. SHAKE256 is covered by our Keccak netlists today.

## 3. Microlotus: the tiny odd-characteristic mirror of our system

### 3.1 What it is

The repository (`Holindauer/microlotus`, 342 commits, Dec 2025-Dec 2026; Hunter Lindauer
339 of them, Hadas Zeilberger 2, Psi Vesely 1; README credits Lindauer, Vesely, **Ben Fisch,
Hadas Zeilberger**): *the first polynomial commitment scheme operating natively over tiny
fields of characteristic other than 2* — F_257, F_65537, F_12289, in principle F_3 — wrapped
into an end-to-end, Keccak-hashed, post-quantum SNARK with **no non-native arithmetic for
any prime field**, however small. No standalone paper exists in the repo or on the web as
of today; the internal section references (`§5.6`, `Eq. (39)`) point to a writeup not yet
shipped. The techniques, each verified in code:

1. **BaseFold's Random Foldable Codes** (Cohn–Paneth–Tselegidis; ePrint 2023/1705,
   revised 2024/1571, CRYPTO 2024) as the field-agnostic commitment: the codeword is built
   from random butterfly folds, so no Reed–Solomon roots of unity are needed — the exact
   property that makes the scheme characteristic-agnostic.
2. **Binius packing over odd fields** (Diamond–Posen's FRI-Binius, ePrint 2024/504):
   2^κ small-field coefficients recombine into one tower element, shrinking the committed
   domain by κ bits; the `ring_switching.rs` step (FRI-Binius's Remark 3.4) converts the
   small-field-MLE-at-tower-point claim into an all-tower claim.
3. **Odd-characteristic towers** τ_{i+1} = τ_i[X]/(X² − τ_i) (α = 3 over F_257, 11 over
   F_12289), Karatsuba per level, lazy u64 accumulators, 9-bit coefficient byte-packing.
4. **"Speedy Spartan"** — a Plonkish PIOP (zerocheck → SHOUT read-check → batched/multi-open
   PCS) made field-generic, with SHOUT from Twist-and-Shout (ePrint 2025/105) and multi-open
   from HyperPlonk (ePrint 2022/1355).

### 3.2 The numbers

MacBook Pro M4, rate 1/2, 100 FRI queries, single-threaded unless noted. PCS over F_257 →
tower-16: log_n 20 → prove 118.8 ms, verify 6.9 ms, proof 583 KB; log_n 24 → 1.82 s /
10.6 ms / 1.0 MB; log_n 28 → 29.7 s / 14.9 ms / 1.6 MB. The un-packed Basefold at log_n 24
proves in 26.5 s — **packing buys ~14.5× on proving**. Packed sumcheck over F_257,
2^24 coefficients: **528 ms**. The deep artifact: a **Falcon-512 multisignature
aggregation SNARK** over F_12289 — 1024 signers: 1.14 s single-threaded (0.38 s
multithreaded), 31 ms verify, 2.0 MB proof; **65,536 signers: 65.7 s / 12.7 s / 48.8 ms /
2.84 MB**. Hadas Zeilberger's `Khatam` (CRYPTO 2026 — proximity gaps for multilinear
evaluation for all linear codes, pp. 592-611) is the soundness theory under the foldable-code
family this stack leans on.

### 3.3 The comparison with ours

| Axis | binary-jolt | microlotus |
|---|---|---|
| Base field | F₂ tower → F_{2^128} | F_257 / F_65537 / F_12289 towers |
| Packing | bits into F_{2^128} words | 2^κ F_q elements into one tower element |
| PCS | WHIR-style, Keccak-256 Merkle, chase | BaseFold RFC + FRI, sumcheck-locked folding |
| Arithmetization | per-cycle bitwise constraints, GKR layers, BitZ, carry-hint netlists, port calls | Plonkish + zerocheck + SHOUT + multi-open |
| Lookups | constraints over F₂ (Magnetar lineage) | SHOUT wiring + LogUp\* + FractionalGKR for big tables |
| Host story | RV64 zkVM, precompiles, continuations, CUDA, BN254 wrapper, Lean | no VM, no memory model, no recursion: a SNARK library + gadget writers |
| Native workloads | hashes, bigint, VM execution | SWIFFT (F_257), Falcon (F_12289) |

F₂ cannot host F_257 as a subfield (characteristic is preserved by extension), and their
odd fields cannot host bit operations cheaply (booleanity costs ~2 constraints per bit) —
**they are complements, not competitors.** The two concrete transfers worth taking:

- **`FractionalGKR` / LogUp\*** (`falcon/fractional_gkr.rs`, `logup_star.rs`): a GKR over a
  binary tree of projective fraction-additions proves `Σ P_i/Q_i = 0` against
  closed-form verifier tables without materializing huge tables — directly graftable onto
  our GKR infrastructure for big-table lookups (range tables, digit tables).
- **The CRT bridge** (`prover/crt_bridge.rs`): verifying the NTT identity *with closed-form
  geometric eq-products instead of an NTT circuit* — the pattern for any structured linear
  map we ever add as a precompile (and the template for a Falcon/Dilithium digit/carry
  certificate, which is structurally the same as our depth-1 carry-hint netlists).
- Their engineering discipline: jsonl benches with gzipped proof sizes, perfetto profiling,
  a typed lazy-accumulator trait, oracle-skip arity as a commit/proof-size knob.

Their acknowledged gaps are our openings: single-threaded-first, a **trusted-party
preprocessor** (`speedyspartan/preprocessor.rs` — circuit commitments assumed correct), no
zero-knowledge (same as us), proof sizes 2-4.5 MB, and — the biggest — **no hash path**:
their Falcon statement absorbs precomputed `t`, and SHAKE inside a real Falcon verify has
no efficient odd-field story. That absence is precisely where a binary-field zkVM wins.

## 4. commonware: the deployed target

The monorepo (v2026.11.0, commit `e8a2211`, MIT/Apache-2.0; the vendored FN-DSA reference
is public domain) states zkVMs as a target platform explicitly
("Select primitives also support wasm32 and no_std — for browsers and zkVMs"). This
snapshot is **not** the older ed25519-only commonware: the cryptography is per-scheme
subcrates (ed25519/ZIP215; ML-DSA FIPS 204; ML-KEM FIPS 203; SLH-DSA FIPS 205 with SHA2,
SHAKE **and BLAKE3** variants; FN-DSA-512/1024; FAEST; WOTS+C; BLS12-381 threshold and
multisig; secp256r1), and Ristretto255/DLEQ are gone entirely.

**The consensus artifact worth proving** is the Simplex certificate (Simplex consensus,
ePrint 2023/463): the `Certificate` for a Finalization is a signers bitmap over the roster
plus the individual signatures; the signed subject is
`union_unique(base || "_FINALIZE", varint(epoch) || varint(view) || varint(parent) || payload)`
under the `N3f1` fault model — quorum `n − (n−1)/3` of `3f+1` validators. The
`examples/bridge` ("succinct consensus certificates between two networks") does exactly this
light-client check today with a BLS12-381 threshold signature and `LibSimplexBLS12381`
on-chain via EIP-2537 — no SNARK anywhere in the story. **Filling that absence with our
proof system is the natural product.**

The zkVM cost mapping: Ed25519 verify (two decompressions, one reduction of a 512-bit hash
mod L, two variable-base scalar mults — ≈7-8k GF(p) field mults + 2-3 SHA-512 block
compressions) fits our 256-bit modular-arithmetic netlist lanes, but **SHA-512 has no
netlist or port yet** — the one blocking gap, to be filled the way the SHA-256 spec was
(64-bit words, the BLAKE2b template already establishes the wide-word machinery).
SLH-DSA-BLAKE3 is the pure-hashing follow-up: `SlhDsaBlake3_128s` verify is a few thousand
BLAKE3 invocations and our BLAKE3 chunk family is `current`. ML-DSA-65 verify is SHAKE256
+ NTT-domain arithmetic at q = 8,380,417 (23-bit); FN-DSA-512 is q = 12,289 — the same
small-q lane Pretzel wants.

## 5. What we built against this research

The commonware guests landed this week in the pq-sig guest crate (spec:
`specs/commonware-guests.md`), as the first concrete artifact of this research:

- **An Ed25519 verifier written from scratch for the guest, no_std and allocation-free**
  (`cw/{field,point,scalar,sha512,ed25519}.rs`): GF(2^255-19) on five 51-bit limbs,
  twisted Edwards points in extended coordinates, the 512-bit challenge reduction mod L,
  SHA-512 with a multi-part hash so nothing is joined, and the ZIP-215/216 verification
  semantics commonware pins to — non-canonical point encodings accepted, canonical `s`
  enforced, the cofactored equation `[8](sB − R − kA) = 0` the only check, the sign bit on
  a zero `x` accepted.
- **The commonware framing, byte-exact**: the codec's LEB128 varint, `union_unique`,
  `union(base, "_FINALIZE")`, `Proposal::encode()`, the `N3f1` quorum.
- **Two guest statements**: `cw-ed25519` (a batch of namespaced verifications) and
  `cw-simplex-cert` (the finalization certificate: roster Keccak-256 digest binding,
  bitmap with any bit beyond the roster rejected — the participant lookup commonware's
  own certificate fails on — `popcount == q ≥ quorum(n)`, per-signer verification over the
  framed subject). Both fixed-shape, two passes over known offsets, fixed buffers only.
- **Validation**: 29 host unit tests (RFC 8032 vectors 1-3; all **196 ZIP-215 low-order
  pairings** with s = 0; FIPS 180-4 SHA-512 vectors; field/point/scalar identities) plus
  integration tests against fixtures **generated with the real
  `commonware-cryptography` implementation** (`scripts/perf/cw_guests/`): the fixtures
  are only written after the guest's verifier agrees with commonware's signatures
  byte-for-byte, and exhaustive one-bit mutation of every byte of claims and advice is
  rejected.

Measured through the pq-sig `pq_sig_measure` harness on the committed fixtures (2 threads
on the 4 GiB sandbox): `cw-simplex-cert` runs **9,932,706 cycles** (padded to 2^24), traces
in 0.87 s, **proves in 36.5 s** at 3.73 GiB peak RAM into a **493,408-byte proof** that
**verifies in 7.4 ms**; `cw-ed25519` runs 13,260,417 cycles, 1.10 s trace, 45.0 s prove,
3.75 GiB peak, 500,496-byte proof, 8.1 ms verify. About **3.3 million cycles per Ed25519
verification** on plain RV64IM+Zicclsm+Xkeccak — the number the SHA-512 family spec and an
Ed25519 precompile are measured against, per the repository's port-call discipline.

## 6. The direction

1. **Aggregation is ours to own.** Pretzel has no aggregation; microlotus's Falcon
   multisignature SNARK is the lattice-native alternative (65,536 signers in 12.7 s MT on a
   laptop, 2.84 MB). Our lane is circuit-level: N fixed-shape verifications → one batched
   Keccak GKR + one batched NTT/zerocheck family → the BN254 wrapper → one L1 check. The
   same-key case additionally amortizes the matrix expansion (the `PreparedPk` pattern).
2. **A Pretzel-verify netlist family is the right first lattice target** — unusually
   circuit-friendly (13-bit q, public-twiddle 256-point NTT, SHAKE256-only hashing,
   no rejection loops in verification) — with `V_ID`'s two-claim split as the circuit
   interface and the authors' Lean correspondence as the BinaryJoltQed hook.
3. **The SHA-512 family spec is the one blocking gap for the Ed25519 route** (64-bit words,
   the BLAKE2b template's wide-word machinery); after it, an Ed25519 precompile makes
   commonware certificate verification a port call, and the SLH-DSA-BLAKE3 guest rides the
   already-`current` BLAKE3 chunk family.
4. **Port from microlotus**: FractionalGKR/LogUp\* for big tables, the closed-form
   CRT-bridge pattern for structured linear maps, their benchmarking/profiling discipline.
5. **BLS12-381 threshold certificates** (the bridge example's actual scheme, one 96-byte
   signature) stay behind the KZG/EIP-4844 lane of the Ethereum precompile coverage — a
   second curve and a pairing, deliberately sequenced last.

## 7. Sources

- Pretzel paper: `github.com/a16z/pretzel` → `paper/pretzel.pdf` (ePrint 2026/2970);
  Gärtner, "Compact lattice signatures via iterative rejection sampling," CRYPTO 2025 /
  ePrint 2024/2052; SHUTTLE, ASIACRYPT 2026 / ePrint 2026/1991; Poremba, ITCS 2023 /
  arXiv:2203.01610; Kiltz–Lyubashevsky–Schaffner, EUROCRYPT 2018; Lyubashevsky EUROCRYPT
  2012 / ASIACRYPT 2009; Jackson–Miller–Wang, EUROCRYPT 2024 / ePrint 2023/1968.
- Microlotus: `github.com/Holindauer/microlotus` (README, `src/`); BaseFold,
  ePrint 2023/1705 (revised 2024/1571, CRYPTO 2024); FRI-Binius, ePrint 2024/504;
  Twist-and-Shout, ePrint 2025/105; HyperPlonk, ePrint 2022/1355; batched FRI,
  ePrint 2023/1071; Zeilberger, "Khatam," CRYPTO 2026; Falcon, ePrint 2019/893;
  Longa–Naehrig, CANS 2016 / ePrint 2016/504.
- commonware: `github.com/commonwarexyz/monorepo` at `e8a2211` (v2026.11.0) —
  `cryptography/` (ed25519 `scheme.rs`/`core/verification_key.rs`, the ZIP-215 vector
  set), `consensus/` (simplex `scheme/mod.rs`, `types.rs`), `utils` (`union_unique`),
  `examples/bridge/`; Simplex consensus, ePrint 2023/463; RFC 8032 §7.1; ZIP-215/216.
- Ours: `specs/commonware-guests.md` and the pq-sig guest crate's `cw/` module (landed
  with this report), `specs/ethereum-precompile-coverage.md`,
  `docs/reports/blake-optimization-patterns.md`.
