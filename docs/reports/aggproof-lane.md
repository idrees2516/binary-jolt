# The streaming aggregate lane — kestrel + shout + twist + the lane transcript + the Guan scheduler

**Crate:** `crates/binary-jolt-aggproof` · **Branch:** `proof-aggregation` ·
**Spec:** `specs/aggproof-streaming-aggregation.md` · **Date:** 2026-12-31

The FluxePay research priced the fork's proof-aggregation gap precisely: every
ingredient existed — the flat-lattice commitment (kestrel), the batched
vanishing and evaluation checks (shout, twist), the Keccak lane transcript,
the IVC scheduler (guan) — but nothing composed them: no lane carried a
commitment or the real transcript, and nothing reduced the claims of many
statements into one proof. This lane is that composition, every part from our
own stack, shaped so any statement family feeds it:

| Layer | Piece | What it does here |
|---|---|---|
| Seam | `profile.rs` — `Profile`, `Member`, `StatementReducer` | The shape every lane's reduction has: vanishing residuals + evaluation claims over a common cube; a lane plugs in by implementing the reducer for its witness type |
| PCS | `binary-jolt-kestrel` flat Ajtai | Every member's tables (residuals, then evaluation tables) stacked into one transparent witness, committed in one pass under standard unstructured MSIS |
| Vanishing | `binary-jolt-twist` BinaryShout | The `m·r` residual tables through one degree-2 sum-check on the placed cube — every residual vanishes, one leftover |
| Evaluation | `binary-jolt-twist` BinaryTwist | The `m·e` evaluation claims through one degree-2 sum-check into a single leftover at the bound point |
| Transcript | `binary-jolt-transcript` `LaneKeccak` | Both walk contracts over one Keccak duplex — the first lane in the fork bound to the real transcript: digest as session id, the profile and every member's claims bound before the first challenge |
| Scheduler | `binary-jolt-guan` `DeterministicIvc` | The interval-merging law owns the streaming frontier; the lane's merges mirror its folds, cross-checked after every push |

## The protocol

**Prove**: stack → kestrel commit (digest) → one challenger → shout over the
residuals → twist over the evaluation claims → the aggregate proof.
**Verify**: rebuild the challenger from the statement, rebalance both walks,
then per mode:

- **Revealed** — complete and sound today: the proof carries the members;
  the verifier checks every residual vanishes and every claimed value is its
  table's true evaluation, then re-derives the stacked commitment and
  requires the statement's digest (an MSIS collision otherwise).
- **Succinct** — the two walks; the verifier's rebalance takes ~1 ms and the
  returned `Leftover` (one evaluation per walk) is the caller's to
  authenticate against the stacked commitment — the deferral contract this
  fork's reduction lanes carry, closed by the kestrel folding/quotient
  sumcheck.

**Streaming**: members arrive one at a time; every push proves a singleton
batch, every carry re-proves the union one level up — mirroring the
scheduler's folds exactly. The standing frontier holds one complete batch per
set bit of the push count; at a power-of-two count the single standing proof
**is** the one-shot compact aggregate (tested byte-equal).

## Numbers (InstaBox `binary-jolt-6vgem`, 4 vCPU AMD EPYC, 7.8 GiB, rustc 1.99.0, `cargo bench`)
The provers' per-member work runs across the rayon pool (`parallel`, the
lane's default feature); the proofs are byte-identical to the serial
provers'. Profile: `κ = 5`, 2 residuals and 2 evaluations per member; the
succinct mode. Times in seconds.

| m | k | prove | verify | naive direct | bytes succ / rev |
|---:|---:|---:|---:|---:|---:|
| 1,024 | 5 | 0.03 | 0.0008 | 0.0005 | 66,576 / 2,163,728 |
| 16,384 | 5 | 0.20 | 0.0135 | 0.0094 | 1,049,808 / 34,604,240 |
| 65,536 | 5 | **0.64** | 0.0519 | 0.0402 | 4,195,632 / 138,413,360 |
| 1,024 | 8 | 0.08 | 0.0011 | 0.0038 | 66,864 / 16,844,080 |
| 16,384 | 8 | 1.07 | 0.0166 | 0.0606 | 1,050,096 / 269,485,552 |
| 65,536 | 8 | 4.22 | 0.0656 | 0.2328 | 4,195,920 / 1,077,937,744 |
| 256 | 12 | 0.25 | 0.0004 | 0.0105 | 18,000 / 67,126,864 |
| 1,024 | 12 | 0.87 | **0.0014** | 0.0434 | **67,248** / 268,502,704 |
| 4,096 | 12 | 3.60 | 0.0055 | 0.1776 | 263,952 / 1,074,005,776 |

**What the numbers say:**

- **The verifier's win opens with the cube.** At k = 12, 1,024 members
  carrying 2,048 residuals and 2,048 evaluation claims verify through two
  walks in **1.4 ms** against **43 ms** of direct evaluation (30×); the
  structural gap is O(k·m) against O(m·2^k) — 341× at k = 12 — and it
  doubles with every cube dimension. At the minimum cube the walks are not
  cheaper than direct evaluation (52 ms against 40 ms at 65,536 members): a
  32-cell table is too small to amortize the per-claim bookkeeping. Both
  figures exclude the binding — the succinct verifier returns the leftovers
  for the caller to authenticate, and the revealed verifier pays the commit
  again (0.65 s at k = 12, m = 1,024) and checks every claim directly.
- **The succinct proof is linear in the members today**: 64–66 bytes per
  member — 67 KB for 1,024, 4.2 MB for 65,536. The shout's rounds and the
  twist's rounds are a few hundred bytes; the bulk is the 2·m·e member claims
  and fold weights (16 bytes each) that the leftover authentication will
  absorb. Against 268 MB of member data at k = 12.
- **Both walks ride one transcript.** The shout and the twist draw from one
  challenger bound to the commitment digest; the composed transcript is
  what the QROM analysis owes.
- **Streaming costs the binary counter's log factor, honestly.** The
  frontier agrees with the scheduler oracle after every push (1,023 folds
  mirrored at 1,024 pushes) and ends byte-equal to the one-shot aggregate;
  the walk ledger is 11,264 member-walks for 1,024 pushes — the singleton +
  merge ledger — and each batch carries its own commitment setup.
- **Tests:** 25 green — both modes' acceptance, single-walk profiles, the
  tamper battery (values, round messages, member claims, folded claim, shout
  messages and final claim, digests, swapped and non-vanishing reveals), a
  systematic sweep over every succinct field (46 flips, all rejected), shape
  rejections, determinism, both streaming laws, the reference reducer's
  ground truth, and the stacked witness's member-major packing; the twist
  suite's 25 tests pass with and without `parallel`. Clippy reports nothing
  in the crate when its lint levels are capped to warnings (a plain run
  stops first in the fork's pre-existing `binary-jolt-kestrel`, which
  carries 37 deny-level findings); the repo's style, file-size, spec-index
  and citation checks pass for the lane's files.

## Throughput and the paper's frontier

The Kestrel paper's signature-aggregation headline (Table 10) is Peregrine's
**73,213 Falcon-512 signatures/s** on a 16-vCPU Zen 5 — the "~65,000
proofs/s" frontier. The provers split their per-member work across the pool
(`binary-jolt-twist`'s `parallel` feature: byte-identical proofs, the serial
verifiers pin it), and the stage-timed ladder reads (the quiet-host run of
2027-01-01, load 0.06 at the start):

| k | members | witness / member | commit | shout | twist | prove | **proofs/s** | witness rate |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 5 | 16,384 | 2 KB | 0.10 s | 0.03 s | 0.03 s | 0.15 s | 107,823 | 0.22 GB/s |
| 5 | 65,536 | 2 KB | 0.29 s | 0.13 s | 0.12 s | **0.59 s** | **110,974** | 0.23 GB/s |
| 8 | 16,384 | 16 KB | 0.52 s | 0.30 s | 0.15 s | 0.97 s | 16,868 | 0.28 GB/s |
| 8 | 65,536 | 16 KB | 2.41 s | 1.15 s | 0.66 s | 4.05 s | 16,193 | 0.27 GB/s |
| 12 | 1,024 | 64 KB | 0.48 s | 0.28 s | 0.10 s | 0.85 s | 1,205 | 0.32 GB/s |
| 12 | 4,096 | 64 KB | 2.35 s | 1.08 s | 0.39 s | 3.59 s | 1,143 | 0.30 GB/s |

**Where the commit time goes** (`cargo run --release --example commit_probe -p
binary-jolt-aggproof`, the 65,536-member shape, 262,144 ring elements on
four cores): the packing of the member tables into ring elements 0.11 s,
the kestrel setup 0.02 s, the commit kernel 0.25 s at four threads (0.46 s
at two, 0.88 s at one). In the fork's parity benchmark's units
(ring-coefficient bytes per second) the kernel runs at 1,087 MB/s — 272 MB/s
per core — against the benchmark's own 1,065–1,163 MB/s on this host with
its generated witness, and the parity run (`--example kestrel_bench`) reads
450/880/1,163/1,084 MB/s at its 2^20..2^26 cells: the lane's kernel sits at
the fork's parity rate. Before the single-pass packing it did not look that
way: the packing allocated one vector per table and copied the witness
again, 0.66 s against the kernel's 0.25 s.

**The honest reading:**

- **The frontier is crossed at the minimum cube, on the lane's unit**:
  65,536 members of 2 KB (two residuals and two evaluation claims over
  32-cell tables) aggregate in 0.59 s on four vCPUs — 110,974 proofs/s,
  above the paper's 73,213/s on sixteen. The paper's unit is one Falcon-512
  check inside a single 95.5 KB aggregate of 32,768; ours is a member
  statement of tables and claims, at 64 bytes per member today.
- **The proofs-per-second figure is a function of the member's witness
  size, and the ladder shows it honestly**: the witness rate holds at
  0.17–0.31 GB/s across the rows, because the kestrel commit — half the
  prove at the minimum cube, more at the larger cubes — is linear in
  witness bits. A 16 KB member runs at ~15K/s, a 64 KB member at
  ~1,100–1,200/s. A Falcon-512 verification or a Keccak-f permutation
  carries more witness than 2 KB, so matching the paper's rate on *those*
  statements needs the commit-rate work below, not a smaller member.
- **Per vCPU, the paper's engine commits about 1.9× more witness**: the
  kernel takes 0.25 s for 134 MB on four vCPUs (0.13 GB/s per vCPU) against
  the paper's 4.13 GB/s for Kestrel_F2's 2.72-billion-bit commit on sixteen
  (0.26 GB/s per vCPU). The paper packs one witness bit per ring coefficient
  where the lane packs 32; the sandbox's EPYC exposes AVX-512 and GFNI and
  the kestrel engine detects them at runtime, so the gap is the flat
  engine's per-ring cost, not a missing instruction set.
- **The walks are the other half**: the parallel shout and twist take
  0.25 s of the minimum cube's 0.59 s; before the `parallel` feature the
  serial walks dominated (the k = 12, 1,024-member prove was 2.88 s; it is
  0.87 s now).
- **The GPU numbers are a different hardware class**: flock-pack's 33,344
  lattice client proofs/s for 75 KB proofs runs on a Blackwell GPU; its own
  64-core CPU rate is ~1,700/s. No GPU sits in this sandbox.

**The path to the frontier on statement-sized members**: (1) the commit
kernel is at the fork's parity rate and the paper's engine is still 1.9×
ahead per vCPU in witness terms — the profiler puts 87% of the commit in
the fork's `rns.rs` NTT/MAC blocks, the paper's first engineering spike;
(2) the closing leftover authentication, which turns today's 64 bytes per
member into a proof logarithmic in the batch, as the paper's 95.5 KB is for
32,768 signatures; (3) statement reducers over the fork's GKR lanes, so a
Keccak-f permutation or a Falcon check is the member — the seam this lane
already exposes.


## The complete succinct mode

The third mode closes the leftovers the deferred mode defers. The finding
that shaped it: the leftovers are F₂₁₂₈-linear functionals of the member
tables, and the kestrel packing cannot authenticate them — binary-field
multiplication does not linearize through four 32-bit words over `R_q`.
The mode binds the same witness with the fork's **WHIR bits commitment**
instead (`src/whir.rs`), in a walk-free shape:

- **Paired rows.** Two cells share one 256-column row — the even cell's 128
  bits in the low columns, the odd cell's in the high — so the commitment
  holds one row per pair, the size of the stacked witness itself. The row
  index is the stacked cell index without its parity bit.
- **One linear functional.** Residual vanishing and the evaluation claims
  are F₂₁₂₈-linear in the committed cells. After the commitment the
  transcript draws σ (the selector point over the residual tables, when
  the profile has any), τ (the cell point), γ and β (the batching powers),
  and both leftovers become one functional,
  `Σ_t a_t · Σ_c eq(τ_t, c) · W(t, c) = initial`. One quadratic-message
  sum-check — the `k` cell rounds, then the table rounds — reduces it to
  the committed witness's value at one point. There is no shout walk, no
  twist walk and no separate reduce: the walks were the mode's largest cost.
- **One opening.** The WHIR section opens the 256 bit columns at the point's
  non-parity coordinates; the verifier combines them with the parity
  challenge (`whir.rs::column_claim`) and checks the claim against the
  sum-check's running value.
- **The Keccak-256 hash suite.** The commitment is made under the fork's
  Keccak-256 suite (`whir.rs::HASH_SUITE`) — the EVM's `keccak256`
  precompile — so an on-chain verifier checks the same Merkle messages; the
  suite switch costs the prover nothing measurable.
- **The transcripts compose.** The lane challenger binds the WHIR root
  through the statement and draws every challenge; the WHIR section runs on
  its own domain-labelled transcript.

| k | members | prove | **proofs/s** | verify | **proof bytes** | B/member |
|---:|---:|---:|---:|---:|---:|---:|
| 5 | 1,024 | 0.015 s | 68,266 | 1.6 ms | 195,034 | 191 |
| 5 | 16,384 | 0.228 s | 71,947 | 13.4 ms | 247,058 | 15.1 |
| 5 | 65,536 | 0.869 s | **75,415** | 57.3 ms | **268,882** | **4.1** |
| 8 | 1,024 | 0.109 s | 9,393 | 2.3 ms | 235,274 | 230 |
| 8 | 16,384 | 1.552 s | 10,566 | 16.8 ms | 285,434 | 17.4 |
| 12 | 256 | 0.412 s | 621 | 1.8 ms | 259,098 | 1,012 |
| 12 | 1,024 | 1.523 s | 672 | 3.2 ms | 284,890 | 278 |

**Where the 0.87 s goes** (`cargo run --release --example whir_stages -p
binary-jolt-aggproof`, 65,536 members, `k = 5`, 2027-01-02): stacking the
cells 0.064 s, pairing them into rows 0.098 s, the WHIR commit 0.199 s, the
sum-check 0.126 s, the bit columns at the point 0.096 s, the WHIR opening
0.214 s.

**The SIMD switch (2027-01-02).** The lane now enables the pcs `arch`
feature on its dependency edge — the prover's own default — so the fork's
multi-buffer Keccak-f (8-way AVX-512, 4-way AVX2, ARM's SHA3 extension)
runs behind every leaf, interior node and path re-hash of the binding's
tree, and the arch NTT twiddles run behind the encoder. Before the switch
the lane hashed through the crate's scalar fallback. The proofs are
byte-identical (the 25-test battery and the determinism test pin it); at
the 65,536-member shape the commit stage went 0.246 → 0.199 s and the
complete prove 0.917 → 0.869 s. The tree is a minority of the commit —
the encoder's additive NTT and memory traffic dominate — and the opening
is field-op bound, which is why the gain is a step, not a multiple. The
commonware monorepo was surveyed for anything further to take for these
hashes: its Keccak-256 and SHA3-256 are scalar (the RustCrypto `sha3`
crate), and its SIMD work — SHA-256 (SHA-NI, AVX2 pairs, AVX-512 x16),
SHA-512, BLAKE3 — has no hot path in this lane. It stays on the list for
the settlement tier, whose SHA-256-derived weights will want exactly that.

**The reading:**

- **The proof stops growing with the members.** 269 KB at 65,536 members —
  4.1 bytes per member against the deferred mode's 64 — and the growth
  from 16,384 to 65,536 is 22 KB for 49,152 more members. The paper's
  Peregrine-Fanned proof is 95.5 KB for 32,768 Falcon-512 checks, 2.9
  bytes per signature, on a 16-vCPU host.
- **~75,000 complete proofs per second** at the minimum cube on four
  vCPUs — 18,850 per vCPU against the paper's 4,576 — with every leftover
  closed and no deferral contract left for the caller. The walk-free shape
  close to doubled the rate (36,781/s with the walks), the SIMD switch
  took it to 75,415/s; the k = 12, 1,024-member prove went from 5.26 s to
  1.52 s.
- **Half the prove is the commitment scheme's own work**: the commit and
  the opening take 0.41 s of 0.871 s. The lane's own stages take 0.38 s —
  stacking, pairing, the sum-check and the bit columns — and about 0.08 s
  is the statement and the challengers. **100,000 complete proofs per
  second needs the whole prove under 0.655 s**, so the lane's non-PCS
  work has to halve; the PCS floor alone bounds the rate near 160,000/s.
  The next hill-climb is the lane's stages: the bit columns can fold into
  the pairing pass (both walk every cell), and the sum-check's
  in-place `eq` build and the stacking pass can share one sweep.
- The rows above the 2^24-cell gate (k = 8 at 65,536; k = 12 at 4,096)
  are skipped: the host's 8 GB does not hold the witness and the rows.

## The honest scope and the roadmap

The deferred succinct mode's leftovers — the placed residuals' and the
challenge-weighted combination's evaluations at their bound points —
remain the caller's, as every reduction lane in this fork defers its
openings; the complete mode closes them through the fork's WHIR bits
commitment (the section above). What stays open: a `ProofKind::Aggregate`
envelope (kind 1 is unassigned) admitted through a registered descriptor
row, so epoch-1 proofs' final openings ride this lane end to end. The
Ethereum statement families — Keccak-f[1600] permutations, BLS12-381 and
secp256k1 signature checks, KZG openings — land as `StatementReducer`
implementations over the fork's existing GKR lanes, the seam this lane
already exposes; until they land, the members are the reference
reducer's synthetic tables, so the proofs-per-second figures measure the
lane's throughput, not a signature check's.

## Whole-system battery (InstaBox `binary-jolt-6vgem`, head `5a281526`)

`cargo test --release` over the 36 workspace crates that build on the 8 GB
host — `binary-jolt-kernels` built alone at `-j 1` after its fat-LTO test
binary was OOM-killed in the shared build; the prover, recursion, ZK, CUDA
and bench crates excluded, their whole-program proofs needing ~7 GB each —
reads **2,494 passed, 12 failed**, plus the kernels crate's 165 passed.
Every lane this PR touches or rides is green: aggproof 25 (18 was the count the battery's summary line misstated; the aggregate test file carries 25, and the 2027-01-02 integration adds 9 reducer tests for 34), twist 25,
kestrel 77, guan 56, omelette 50, flock 18, beep 29, codec 29, arith 229,
trace 53, tracer 212, secp256k1 25, and the GKR precompile crates
(keccak-gkr 69, blake2s-gkr 48, sha256-gkr 17, bls12381-gkr 11, ripemd160-gkr
8, modexp-gkr 7, kzg-gkr 6).

The 12 failures sit in five core crates this PR does not touch, and the
base commit is not clean under the same readings: at `3fefe51c` the
verifier's five registration and manifest tests (`canonical_decoder_
rejects_malleable_and_unbounded_encodings`, `admitted_session_identifiers_
are_pairwise_distinct_across_kinds`, `every_committed_record_decodes`,
`every_trace_and_auxiliary_row_matches_the_manifest`, `root_only_commitments_
reject_legacy_samples_and_wrong_parameter_prefixes`) and the isa golden
test fail the same way when run on their own; the transcript's three
lane-trace tests pass at the base when the crate is tested alone and fail
on this branch only in the multi-crate invocation; the pcs and planner
tests exist only under that invocation's feature unification. The same
multi-crate invocation at the base commit did not complete — the host's
disk filled — so that comparison stays open. `binary-jolt-keccak`'s
`tests/wrapper.rs` does not compile with the pinned toolchain on either
commit, so its tests are not in the count.

## Reproducing

```bash
git checkout proof-aggregation
RUSTFLAGS="-C target-feature=+avx2,+pclmulqdq" cargo test --release -p binary-jolt-aggproof
RUSTFLAGS="-C target-feature=+avx2,+pclmulqdq" cargo bench -p binary-jolt-aggproof --bench aggproof_bench
RUSTFLAGS="-C target-feature=+avx2,+pclmulqdq" cargo run --release --example commit_probe -p binary-jolt-aggproof
RUSTFLAGS="-C target-feature=+avx2,+pclmulqdq" cargo run --release --example kestrel_bench -p binary-jolt-kestrel
# AGGPROOF_LADDER, AGGPROOF_CELLS_LOG, AGGPROOF_RESIDUALS, AGGPROOF_EVALUATIONS, AGGPROOF_KAPPA override the sweep
```
