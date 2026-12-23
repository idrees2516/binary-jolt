# Paper-by-paper optimization research: Magnetar, IVC, Flock and the supporting lineages

| Field | Value |
|---|---|
| Created | 2026-12-23 |
| Scope | ePrint 2026/2423 (Magnetar), 2026/3552 (IVC in the ROM), 2026/1329 (Flock), 2026/3053 (DEEP Revisited), 2025/1117, 2025/611, 2026/2143 (SAK), 2026/2081 (Gabidulin PCS), 2026/1432 + 2026/3188 (MCA/ListFold), 2026/3184 (LACUNA), 2026/1729 (benchmarking), 2026/289 (zk-PCD), 2026/538 (Holography PCD), anthropics/crypto-notes: the techniques, the measured numbers, and what each one requires before it can land in this repository |
| Baseline | Branch `paper-optimizations` off `118f415` (`docs(quasi): the multi-cohort rows in the benchmark, the Pretzel comparison, and the lane's spec`) |

## 1. What was studied and why

This report is the research half of the paper-by-paper optimization plan
(`specs/paper-optimization-plan.md` is the implementation half). The question
in front of us: what does it actually take — mechanically, in this Rust
workspace — for `binary-jolt` to reach the throughput envelope the Magnetar
paper demonstrates (6.5–7.7M cycles/s proving at 2^22 cycles, ~600 KiB
hash-based proofs verifying in 10–12 ms, all on standard hashes with 120
provable bits), while keeping the properties this repository already owns
(the port-call ABI, the SHA-256/Keccak GKR netlists, the F_{2^128}
arithmetic, the WHIR commitment stack, and the Lean `BinaryJoltQed` hooks).

The papers divide into four clusters:

1. **The architecture cluster** — Magnetar (the target zkVM architecture:
   dual SIMD R1CS over one bit witness, Virtual Spartan, BinaryRouter,
   Frobenius-collapsed one-hot checks, MosaicPCS) and Flock (the fastest
   known batch-Boolean proving kernels: univariate-skip zerocheck, pinned
   challenges, skipping-c).
2. **The recursion cluster** — Guan's IVC-in-ROM compiler (Bentley–Saxe
   interval merging over a time- and space-efficient SNARG), zk-PCD
   (2026/289), and Holography PCD (2026/538).
3. **The backend cluster** — DEEP Revisited (OOD sampling to list-decoding
   radius), the sum-check speedup lineage (2025/1117, 2025/611), SAK sparse
   lookups, Gabidulin PCS, and the MCA/ListFold line that governs how far
   past the unique-decoding radius a folding proof may claim.
4. **The rigor cluster** — LACUNA (constraint-guided fuzzing of zkVM
   soundness), contract-validated benchmarking (2026/1729), and the
   `anthropics/crypto-notes` repository (SHRINCS block-space economics and
   the Lean proof-organization patterns we reuse for `BinaryJoltQed`).

One correction before anything else: the task brief cited
"Mutual Correlated Agreement (`ePrint 2026/24`)". **ePrint 2026/024 is a
private-set-intersection paper** (Ling, Tang, Shan, Xiang, Qiu — "Faster
Than Ever: A New Lightweight Private Set Intersection and Its Variants"); it
has no MCA content. The MCA results that matter to folding past the Johnson
radius are **ePrint 2026/1432** (Jo, "Reed–Solomon Mutual Correlated
Agreement Beyond the Johnson Radius": ε_mca = O_{r,h}(K^6/q) at integer
steps h beyond the Johnson budget) and **ePrint 2026/3188** (ListFold:
foldable-code PCS with MCA up to the Johnson radius plus three pre-folding
message-evaluation queries, 3.3x smaller proofs than Basefold at 12
variables). Both are verified sources; 2026/24 is not part of this plan.

## 2. Magnetar (ePrint 2026/2423): the architecture we are converging toward

### 2.1 The construction, precisely

Magnetar proves RV64I fetch-decode-execute under a Harvard architecture in
five stacked reductions, all over B = F_2 and K = F_{2^128}:

1. **Dual SIMD R1CS over one shared bit witness (§5.1).** Each cycle's
   transition is constrained by *two* SIMD R1CS relations reading the same
   bit-valued matrix W: one over B for bit-level datapath logic, one over K
   for packed word-wide selections (a 64-bit conditioned select costs 64
   product constraints over B but *one* constraint over K with a B-basis
   packing sum β_i·x_i). Cross-step constraints (Spartan's `next` multilinear
   extension) chain state across SIMD instance boundaries. The two relations
   cannot be satisfied by two different witnesses because their evaluation
   claims are checked against one commitment (direct segments) or one
   auxiliary argument (virtual segments).

2. **Virtual Spartan (§5.3).** The two outer sum-checks run *in lockstep*,
   sharing the SIMD-instance challenge so both end at the same r_inst; row
   challenges stay per-relation. Six terminal values (v_{t,M}, t∈{bin,fld},
   M∈{A,B,C}) are batched with post-hoc coefficients α_{t,M}. *One* inner
   sum-check over the shared z then produces W̃(r_inst, r_col) = v_W. The
   witness layout places each segment W_i on an *aligned subcube* of the
   column space (columns whose index ends in a fixed Boolean suffix b_i), so
   the per-segment claims satisfy the exact linear identity
   W̃(r_inst, r_col) = Σ_i eq(q_i, b_i)·W̃_i(r_inst, r_i) — no adapter
   sum-check, no second trace, no permutation argument.

3. **Frobenius-collapsed one-hot checks (§4.4).** Instead of the (r,s)
   collision polynomial Δ(j;r,s) = Ã(r,j)·Ã(s,j) − Σ_u Ã(u,j)·eq(r,u)·eq(s,u)
   (three evaluations of Ã), set s_h = r_h^2 per coordinate. Over a binary
   witness Ã(s,j) = Ã(r,j)^2, and with c_h = 1 + r_h + r_h^2, C(r) = Π_h c_h,
   and r'_h = r_h^3 / c_h (resampling r when any c_h = 0), the check
   collapses to Δ*(j;r) = Ã(r,j)^3 + C(r)·Ã(r',j) — *two* evaluations of Ã
   per component instead of three, using eq(r,u)^3 = C(r)·eq(r',u).

4. **BinaryRouter (§5.4).** Shifts and sub-word stores are *bit routings*:
   Y(o,j) = Σ_{u,h} X(u,j)·Q(h,j)·R(o,u,h) with public sparse R fixed at
   KeyGen. A register-amount shift expands into a fixed sequence of virtual
   instructions (static routings); Q is stored as two shorter one-hot fields
   (Q_lo·Q_hi, one extra degree). Sub-word stores take R_st(o,u,h,a) with the
   three low address bits a(j) as extra Boolean arguments; the *increment*
   Inc (XOR of old and new RAM word) is the output, so BinaryRouter proves
   the store semantics on data BinaryTwist already commits.

5. **MosaicPCS (§5.2).** All committed bit polynomials p_i (direct segments,
   one-hot address components, RAM/register increments) sit on disjoint
   aligned subcubes of one hypercube; a claim p̃_i(r_i) = v_i *lifts for
   free* to G̃(r_i ∥ s_i) = v_i by suffix concatenation. Claims batch via one
   degree-2 sum-check, ring-switch to the packed P_G, and a *single* PCS
   evaluation argument against the one commitment cm_G.

The verifier's whole job is Merkle path checks, transcript hashing, and
binary-field arithmetic — which is what makes recursion cheap without a
circuit-friendly hash.

### 2.2 The measured numbers (M4 Max, 12 performance cores, 120-bit provable)

At 2^22 cycles: **6.5–7.7M cycles/s** proving (6.6–7.3M end-to-end),
**596–598 KiB** proofs, **10–12 ms** verification, **~6.0–6.4 GiB** peak
RSS. SHA-256 in software: 1,245 hashes/s proving, 996/s end-to-end;
Keccak-f1600: 797/s; SHA-256 Merkle nodes: 480/s. ERC-20 (token logic only):
transfer 96,393 tx/s, transfer-from 69,874 tx/s, mixed-block 84,414 tx/s,
EVM-interpreter transfer 19,181 tx/s. Against baselines at 2^22: 22–57x
SP1 Hypercube (geo-mean ~35x), 10–33x Jolt-Dory (~16x), 5–18x Jolt-Akita
(~8.5x). Proof size 4.6x smaller than SP1 Hypercube's 2,766 KiB; Jolt's
89–91 KiB proofs rest on curve/lattice assumptions Magnetar does not make.
Memory scales ~1.6 KiB/cycle (0.2 GiB at 2^16 to 6.4 GiB at 2^22, holding
to 2^24); proof grows +219 KiB from 2^16 to 2^22, +~3.6 ms verify.

Security profile: 120 bits with every round bounded by 2^-120 using *proven*
proximity gaps inside the unique-decoding radius only — no proximity-gap
conjecture, no ROM assumption beyond Fiat–Shamir, transparent setup.

### 2.3 What this means for our gap analysis

Our current stack already beats parts of this envelope on hardware the paper
does not use: the RTX 5090 lane (see `report.md`) proves `eth_geometry` T26
with 27–31 GiB VRAM and stages at 50–350 ms, and the pq-sig lane's SHA-256
GKR netlist is a *port-call* precompile rather than a software loop. But on
the *architecture* axis we are missing exactly the five reductions above:

| Magnetar piece | Our closest current state | Gap |
|---|---|---|
| Dual SIMD R1CS, one shared witness | Single-constraint-system CPU arithmetization per family | Word-wide selects and packed linear checks cost bit-level constraints today |
| Virtual Spartan (shared r_inst, one inner sum-check, segment claims) | Spartan-style outer/inner per relation | Two witnesses or duplicated inner work per relation today |
| Frobenius one-hot collapse | Independent (r,s) collision checks in the memory path | One-third fewer A-evaluations per one-hot component, and one fewer transcript point |
| BinaryRouter for shifts/sub-word stores | R1CS/lookup encodings of the two awkward classes | Routing identity is linear-in-trace with verifier-side sparse R evaluation |
| MosaicPCS subcube packing | Per-component commitments and evaluation arguments | N commitments → 1; N Merkle-path sets → 1 |

The projected upgrade targets in the plan (7.0–8.5M cycles/s core, ~450 KiB
WHIR / ~5–8 ms verify, 10–12.5k SHA-256/s) assume we land 1A–1E *and* the
Flock kernels below; each phase's expected delta is in the plan's ablation
matrix.

## 3. Flock (ePrint 2026/1329): the batch-Boolean proving kernels

Flock (Bünz, Rothblum, Wang; full text verified via arXiv 2607.27491 and the
succinctlabs/flock repository) proves K Boolean circuit instances *plus* a
glue circuit G over their I/O as *batch-R1CS over F_2*: block-diagonal
A = I_K ⊗ A_0 with the lincheck MLE factorizing
Â(r_out, r_in, j_out, j_in) = eq(r_out, j_out)·Â_0(r_in, j_in), so the
verifier's matrix work amortizes over the batch (lincheck is 6.4% of prover
time). The prover cost is dominated by the *zerocheck* (a·b − c ≡ 0
pointwise), and the four optimizations are all directly portable to any
sum-check prover over a binary tower:

1. **Degree-64 univariate skip (k_s = 6).** View a, b, c as
   2^{m−k_s} × 2^{k_s} matrices; LDE each row over an F_2-subspace S of
   size 2^{k_s}; the prover sends the univariate
   P(λ) = Σ_x eq(r,x)·(α_x(λ)·β_x(λ) − γ_x(λ)), degree ≤ 2(2^{k_s}−1) = 126,
   evaluated on a coset Λ = S + δ. One large-field challenge collapses six
   binary rounds; the data stays bit-packed through the LDE.
2. **Friendly (pinned) challenges.** Pin the *first* zerocheck challenge
   coordinates to F_2-linearly independent constants (extends Dao–Thaler):
   eq(r,b) stays linearly independent so soundness is preserved, and
   log|F| bit-claims are then processed with ~2 shifts/XORs per input bit —
   *without tower fields*.
3. **Skipping c.** Split the round message into P^{ab} and P^c so *both*
   keep the vanish-on-S saving (verifier checks P^{ab} − P^c vanishes on S);
   eliminates ~1/3 of the batch-LDE calls at the cost of a second witness
   evaluation point.
4. **Circuit walking.** Commit only to AND-gate outputs + circuit I/O; XOR
   cascades are substituted symbolically when generating a = Az, so the
   dense A_0 is never materialized.

PCS: Binius ring-switching to F_{2^128} (GHASH over the AES field) +
Ligerito dense multilinear PCS (interleaved Reed–Solomon, folding factor
2^ℓ, rate ρ), extended to the *list-decoding regime* with one OOD sample in
the commitment phase.

**Measured (M4 Max, 1 core): 42.1k SHA-256/s, 82k BLAKE3 compressions/s,
30.7k Keccak-f/s** — i.e. 224x/170x/245x overhead vs native — and 338k
SHA-256/s on 10 cores; 9.4x faster than Binius64 on SHA-256. Proofs at
~2^14 Keccak: 386 KiB fast (ρ=1/2, list decoding) / 200 KiB slim (ρ=1/4) /
558 KiB at 120 bits with unique decoding; 5.3–6.1 ms verify. Cost split on
Keccak: zerocheck 42.3%, PCS commit 26.4%, PCS open 16.8%, witness 8.0%,
lincheck 6.4%. Security: 100-bit RBR soundness *without unproven
conjectures* — proximity gaps only in the proven regime (BCH+25 up to the
Johnson bound) plus SHA-256 collision resistance and Fiat–Shamir.

**What we take from it:** (i) the zerocheck kernels for our SHA-256/Keccak
GKR netlist benches (Part 3A in the plan — the repo at
`succinctlabs/flock` is MIT-licensed reference material for exactly the
"cache-friendly lookup-based LDE kernel" the paper calls its workhorse);
(ii) the OOD-sample-in-commitment trick couples directly to DEEP Revisited
(Part 4A) for our WHIR profiles; (iii) the 42.3% zerocheck share tells us
where our port-call benches should spend effort first.

## 4. The recursion cluster: Guan's IVC-in-ROM, zk-PCD, Holography PCD

### 4.1 Guan (ePrint 2026/3552): the compiler and the numbers

The paper disproves Valiant's conjecture: IVC for P exists in the ROM from a
random oracle alone. Two results matter to us:

**The compiler (Theorem 5.1).** Any SNARG for iteration whose prover is
time- AND space-efficient (time N·B(N), space B(N)) compiles into an IVC with
configuration size, update time, and verification time poly(B(N)). The
construction is a Bentley–Saxe online binary merge: at step t the prover
appends the step, continues each unfinished P_ARG from its saved
configuration, starts a new P_ARG for the last N steps for each power of two
N dividing t, and merges when ready. An interval (u, v] is *ready* at
v + N/2; the verifier checks the maximal ready intervals partitioning (0, t]
(O(log t) V_ARG calls + at most two direct C evaluations), and only the last
two completed intervals of each length can appear. Crucially, P_ARG
*recomputes* the interval from z_u — it never needs a circuit for the
verifier, which is what dodges the non-black-box obstruction that kills
Micali-style recursion in the ROM.

**The impossibility (Theorem 2).** Assuming one-way functions, there is no
IVC for NP with black-box knowledge soundness in the ROM — with the
quantitative bound S(q+1) = Ω(Tm) on configuration size S times verifier
queries q versus steps T and witness bits/step m. This is exactly the scope
wall the plan enforces in Part 2C: black-box knowledge-sound IVC claims are
only emitted where witness retention/determinism satisfies the theorem's
boundary; everything else is labeled streaming-NP, a weaker tier.

**The implementation numbers (4 cores), 2^14 hashes:**

| System | Prover | Peak RAM | Proof | Verify |
|---|---|---|---|---|
| Ours (Guan), cached | 39.3 s | 4.6 GiB | 284 kB | 27.8 ms |
| Ours (Guan), low-memory | 72.0 s | **133 MiB** | 284 kB | 27.6 ms |
| Flock + Guan compiler | **1.51 s** | 967 MiB | 657 kB | 72.3 ms |
| Nova (compressed) | 60.4 min | 7.5 GiB | **15.6 kB** | 279 ms |
| Plonky2 | 57.4 min | 1.3 GiB | 154 kB | 4.8 ms |

The headline for us: *Flock proves the whole 2^14 chain once in 1.44 s; the
same Flock unmodified inside Guan's compiler emits all 164 anytime proofs in
1.51 s — a 5% premium for incremental verifiability.* And the
low-memory prover keeps peak RAM flat (133 MiB at 2^14, 143 MiB at 2^16,
176 MiB at 2^18) at a 1.8–1.9x time cost. Those two properties — flat RAM
under a K-cap, anytime proofs at bounded premium — are the acceptance
criteria for Part 2A/2B of our plan.

### 4.2 zk-PCD (ePrint 2026/289) and Holography PCD (ePrint 2026/538)

**zk-PCD (Zheng, Gao, Liu).** The prior construction needed zero-knowledge
in *both* the NARK and the accumulation scheme; O(2^d) blowup for
degree-d relations. Their fix: split the recursive circuit into R_0 (the
compliance predicate over the witness) and R_1 (accumulation verification
over *public* data only), so the NARK needs zero-knowledge only over the
small R_0 — the privacy of the accumulation output is carried by the
zero-knowledge accumulation scheme itself (masking vector on the final
accumulator's witness + the Chiesa–Fiore–Shi17 zero-knowledge sum-check,
with the evaluation point *updated* each step so claims combine linearly
instead of growing the accumulator). Additional proof size for ZK drops
from O(2^d)·G to 2G + O(d·log m)·F per degree-d gate.

**Holography PCD (Paslis, Ràfols, Zacharakis).** Stateless recursion for
lincheck-based SNARKs by accumulating only the *holographic* (witness-free)
verification checks — the matrix-polynomial evaluations encoding the
computation — across steps, via the generalized bilinear forms relation
R_GBF and its two reductions (Π_GBF1 Marlin-style with intermediate
d_jM,jv = M_jM v_jv commitments; Π_GBF2 Spartan-style with an extra
sum-check). The prover communicates only public accumulators (a polynomial
evaluation proof + claimed holographic checks), needs no previous witness,
and the decider collapses ℓ·t accumulated matrix checks to one linear
combination of commitments + one evaluation proof. Works with any PCS whose
evaluation proofs accumulate (KZG, Pedersen) or arithmetize efficiently
(FRI/STIR/WHIR/Basefold/Binius).

**Why these two are Part 6C "prototype only":** both are tree-shaped
alternatives to linear IVC chains for *signature-batch aggregation* — our
qAttests lane is exactly a tree of independent batch proofs being folded.
The go/no-go criterion in the plan: only if holography-style accumulation
of the *public* (holographic) checks of our WHIR stack outperforms the BEEP
folding ladder on the same tree does it get past the prototype crate. Our
BEEP fold rounds (specs/beep-fold-rounds.md) already carry m DEEP samples
per fold challenge with list-decoding soundness *without* MCA — the exact
soundness tier ListFold (2026/3188) buys with three pre-folding
message-evaluation queries — so the marginal value is the *statelessness*,
not the soundness.

## 5. The backend cluster

### 5.1 DEEP Revisited (ePrint 2026/3053)

Frolov, Thaler, Yogev, Zheng. Multiple OOD samples give proximity gaps up
to the *list-decoding* radius of any linear code: for general linear codes,
the guarantee extends from the 1.5-Johnson bound to the full Johnson bound
with a *constant* number of OOD samples, field size q ≥ n, error O(1/q) —
"20–30 bits of security" in typical hash-based SNARKs; for RS codes the
bounds hold beyond the Johnson radius even for huge list size L, with
2^{-λ} error at O(log L/λ) OOD samples. Implementation cost: t extra
queries in commit/open phases of the WHIR/Ligerito backend and a re-done
proximity-gap soundness derivation per parameter set. This is Part 4A: our
profiles get an explicit `ood_samples: t` field, separate from the strict
unique-decoding-radius Ligerito profile, and every proof artifact tags which
radius its soundness budget claims (guardrail 2).

### 5.2 The sum-check lineage (2025/1117, 2025/611)

**2025/1117 (Bagad, Dao, Domb, Thaler — combines 2024/1046 + 2024/1210).**
(1) When evaluations involve small values (u32s, subfields of the extension —
*our* exact setting), keep most multiplications in the base field at the
cost of more total multiplications; extension-field ops drop by orders of
magnitude. (2) For g(x) = eq(w,x)·p(x), restructure the eq-factor handling
per round: eliminates ~2^{n+1} field mults vs a linear-time prover, ~2^{n−1}
on top of Gruen's optimization. Claimed: consistent 2–3x speedups for
Spartan's first sum-check inside Jolt; 20x when baselines approach memory
limits. Note: the abstract-level verification could not confirm the
"MSB-first vs LSB-first" framing; the PDF is Cloudflare-gated. We treat
MSB/LSB as our own engineering axis (both layouts are sound; the runner
supports both because the streaming prover below prefers the pair-split
order), not as a claim of the paper.

**2025/611 (Nair, Thaler, Zhu).** A Jolt prover with significantly reduced
memory footprint *without SNARK recursion*, overhead "potentially well below
a factor of two": stream trace contributions across sum-check rounds
(prover space drops to the round's live window plus checkpoints). This is
Part 5B: an opt-in RAM-capped emission mode whose acceptance test is peak
RSS vs wall-clock against the IVC chunking of Part 2 — the paper's own
analysis ("below 2x") is the bar the streaming mode must beat to justify
itself, and the criterion picks per-workload winners.

### 5.3 SAK (ePrint 2026/2143), Gabidulin (2026/2081), MCA (2026/1432, 2026/3188)

**SAK (Kothapalli, Sridhar, Zapico).** Sparse arguments of knowledge: a
witness of length N with n non-zeros is proven in O(n) prover time with
o(N) everything else, by a sublinear *lookup* argument that selects only
constraints touching non-zero entries before the main argument.
O(N log N) preprocessing, O(n log n) prover, O(1) verifier, universal and
updatable setup. Our Part 6A scope: sparse precompile/decode tables where
active entries are a small fraction of the table — the decode tables and
sparse precompile selectors are the concrete candidates.

**Gabidulin PCS (Li, Li, Liu, Xing, Yuan — SJTU).** Rank-metric FRI:
q-linearized polynomials of q-degree < n over F_{q^m} with a fast
FFT/inverse-FFT on F_q-independent evaluation sets (O(n log n)), folding
n → n/2 through the FFT's recursive structure with Frobenius-twist
bookkeeping, proximity + evaluation claims *recursively reduced together*
(no quotient trick), Merkle commitments, polylog proofs. Companion
(arXiv 2609.09838): proximity gaps for every [n,k,d] rank-metric code at
δ ≤ (d−1)/(3n) with error q^{e+1}/q^m; Gabidulin improved to (d−1)/(2n),
error 10·q^{n−1}/q^m, proven tight. Part 6B keeps this as an isolated R&D
crate to compare against WHIR/Ligerito — the pitch is rank-metric noise
tolerance where RS proximity arguments need rates to compensate.

**MCA line.** 2026/1432 (Jo): for RS_{<K}(F_q,L) with |L| = n = rK, at
budget E = ⌊n − √(n(K−1))⌋ + h, ε_mca = O_{r,h}(K^6/q) — deterministic
polynomial bounds for any *fixed* number h of integer steps beyond Johnson;
concrete 2^{-128} thresholds for smooth-domain codes at rates 1/2–1/16
(e.g. K = 2^18 already safe at the first post-Johnson budget on one
F_Q < 2^256). 2026/3188 (ListFold): folding PCS for foldable linear codes
with MCA up to the Johnson radius given *three random evaluations of the
message polynomials before folding*; 3.3x smaller proofs than Basefold at 12
variables, 1.7x faster verification at 22. These govern how far our folded
row parameters (Part 6B's "tighten batched Reed–Solomon row parameters")
may push past unique decoding while the proof tag still says which radius
the soundness was claimed at.

## 6. The rigor cluster

### 6.1 LACUNA (ePrint 2026/3184)

Li, Wang, Wang, Guan, Wang, Gao (Peking). Formal model for constraint-guided
fuzzing of zkVM soundness, covering the whole pipeline (program execution →
verifier acceptance). It separates **encoding constraints** (how a
component represents execution via intermediate values) from **binding
constraints** (agreement across components) and mutates accordingly:
*encoding mutation* rewrites related values within one execution record
(exposes missing intra-component constraints); *binding mutation* feeds
different execution records to components that should agree (exposes
cross-component agreement gaps). Found **24 soundness bugs in seven
open-source zkVMs** (18 encoding, 6 binding; 12 confirmed by Pico/OpenVM
developers at the time of writing). Our Part 6D applies exactly this
dichotomy to the Dual SIMD R1CS (encoding: the two relations' view of W),
BinaryRouter (encoding: routing tables vs trace), and port-call boundaries
(binding: guest record vs netlist rows). The existing golden tests and the
Lean `BinaryJoltQed` layer are the oracle; the fuzzer's job is to find
witnesses that pass the Rust verifier and would fail the Lean statement.

### 6.2 Contract-validated benchmarking (ePrint 2026/1729)

Hulek, Peresini, Homoliak. Containerized per-system agents, a scheme
adapter layer, canonical **JSON artifacts linked to a hashed run manifest**
and per-workload **semantic contracts**; the host checks the public semantic
fields and the agent's verification flag so systems are compared on the
same declared public claim despite differing circuits/traces. Their
headline guidance: "validate the statement being proved, disclose the
security profile, and report resource limits in addition to proving time."
Part 6E's manifest generator adopts this shape: every benchmark row carries
the machine profile, the fixed trace lengths (2^20, 2^22, 2^23, 2^24), the
six contract metrics (proving time, end-to-end time incl. tracing and port
queuing, peak RSS, proof size, verifier time, cycles/op budgets), the
security-basis tag from guardrail 2, and a reproducibility hash.

### 6.3 anthropics/crypto-notes

Dual MIT/CC0 (verified from the repository's LICENSE-MIT/LICENSE-CC0); 223
numbered notes; the relevant one is `notes/000011-bitcoin-upgrade`:
**SHA-256 block-space economics** (Ch. 8: ~4,728 Taproot payments/block vs
321 for stateless SHRINCS — the 30,000 WU per 5 stateless spends that
motivates aggregation; a SHRINCS byte verifies ≥4x cheaper than a
signature byte but a 1/4-weight discount opens ~13–16 MB data-stuffing
blocks) and **SHRINCS itself** (Ch. 11: dual-mode from SHA-256 alone —
stateful Winternitz chains, 548-byte sigs near the root; stateless
FORS + 5-layer Merkle, 5,777-byte signatures, 2^40 limit, *same algorithms
as SLH-DSA with different parameters*). That block-space analysis is the
workload target for Part 6E's SHA-256 signature-aggregation benchmark row —
the same economics that motivated the pq-sig lane. Part 7A extracts only
the **Lean proof-organization patterns**: `Challenge.lean` states claims,
same-named `Solution.lean` proves them; `Spec/` models, `Witness/` concrete
runs proving definitions non-vacuous, `Test/` regression vectors, and a
`SOUNDNESS.md` mapping each claim to its assumptions — with mutation
testing (`tools/mutate`, `check.sh mutants`) as the planted-fault harness.
That is the scaffold for `BinaryJoltQed`'s next layer; unreviewed notes are
never treated as soundness axioms (the repository's own README: "rough notes
and working ideas… presented as-is").

## 7. The consolidated target tables

Measured baselines (Magnetar PDF §6; Guan §7 Tables 1–2) versus the
projected targets for the upgraded `binary-jolt` (projections justified by
the parts named in each row):

| Metric (2^22 unless noted) | Magnetar measured | Upgraded binary-jolt target | Driving parts |
|---|---|---|---|
| Core proving rate | 6.5–7.7M cycles/s | 7.0–8.5M cycles/s | 1A/1B/1C + 5A kernels |
| Peak fibonacci rate (2^23) | 7.82M cycles/s | ~9.0M cycles/s | 1A–1E |
| Proof size | 596–598 KiB | ~320–450 KiB (WHIR) / ~580–600 KiB (Ligerito) | 1E + 4A OOD profiles |
| Verifier time | 10–12 ms | 5–8 ms (WHIR) / 10–12 ms (Ligerito) | 1E packing, 4A |
| Peak RSS | 6.0–6.4 GiB | 4.5–6.2 GiB | 5B streaming + 2A K-cap |
| SHA-256 (software) | 1,245/s proving | 10,000–12,500/s | 3A Flock kernels + 5A |
| Keccak-f1600 (software) | 797/s | 6,000–9,500/s | 3A |
| SHA-256 Merkle nodes | 480/s | 4,500–6,000/s | 3A + 5B |
| ERC-20 transfer (token logic) | 96,393 tx/s | 100–115k tx/s | 1A–1E |
| Full signed + Merkle ERC-20 (CPU) | ~100–200 tx/s est. | 1,200–2,500 tx/s | 3A/6E SHRINCS row |
| Full signed + Merkle ERC-20 (GPU/server) | ~500–1,000 tx/s est. | 5,000–10,000+ tx/s | 3A + GPU lane |

IVC lane (2^14 SHA-256, 4 cores, from Guan Table 1/2): the compiler keeps
anytime proofs within 5% of single-shot proving when the underlying SNARG
is Flock-class (1.44 s → 1.51 s); the low-memory mode holds ≤ 176 MiB
through 2^18. Our Part 2A/2B acceptance numbers are set against these.

## 8. What must be built, in leverage order

1. **The unified sum-check runner (Part 5A)** — everything else is a member
   on this runner: MSB half-split and LSB pair-split layouts on one engine,
   per-round transcript hooks, member batching with degree schedules, and
   small-field accumulation seams (2025/1117). Every other part either
   plugs into it or is measured by it.
2. **MosaicPCS subcube packing (1E)** — one commitment and one evaluation
   argument for the whole protocol; the lift is free, the batching is one
   degree-2 sum-check on the same runner; this is the single biggest
   proof-size and verifier-time lever.
3. **Dual SIMD R1CS + Virtual Spartan (1A/1B)** — the shared-witness
   architecture that cuts word-wide constraint cost ~64x and halves inner
   sum-check work; requires the segment layout from 1E to exist first.
4. **Flock zerocheck kernels into the port-call queues (3A/5A)** — the
   42.1k SHA-256/s single-core number says where the hash workloads' roof
   is; univariate-skip + pinned challenges + skipping-c are localized
   changes to the runner's round kernel.
5. **Frobenius one-hot collapse (1D) + BinaryRouter (1C)** — constant-factor
   cuts on the memory path (2 of 3 A-evaluations per component; routing
   linear in trace with verifier-side sparse R).
6. **The IVC scheduler (2A/2B) with scope walls (2C)** — Bentley–Saxe
   intervals over the existing prover, K-capped RAM, host-only pending
   state, and the IVC-for-P vs streaming-NP API split enforced by types.
7. **Backend profiles (4A/5B)** — OOD-informed WHIR parameter sets tagged
   with their radius tier, and the streaming mode for RAM-capped proving.
8. **Rigor tooling (6D/6E/7A/7B)** — LACUNA-style differential fuzzing, the
   contract-validated manifest harness (the SHRINCS row), and the
   `BinaryJoltQed` reorganization onto Challenge/Solution/Witness/SOUNDNESS
   with mutation testing.

The crate-by-crate mapping of every part, the invariants and tests, and the
before/after ablation matrix are in `specs/paper-optimization-plan.md`.

## 9. Sources

- Magnetar: eprint.iacr.org/2026/2423 (PDF read in full, §2–§6; numbers from
  Tables 1–3 and §6.1–6.5).
- Guan, IVC in the ROM: eprint.iacr.org/2026/3552 (PDF read; §2.1 compiler,
  §2.4 implementation, §7 Tables 1–2).
- Flock: eprint.iacr.org/2026/1329; full text via arxiv.org/abs/2607.27491;
  reference implementation github.com/succinctlabs/flock (README numbers:
  305k SHA-256/s, 630k BLAKE3/s on 32-core Threadripper AVX-512).
- DEEP Revisited: eprint.iacr.org/2026/3053 (abstract + landing page).
- Sum-check lineage: eprint.iacr.org/2025/1117 (with 2024/1046 and
  2024/1210), eprint.iacr.org/2025/611.
- SAK: eprint.iacr.org/2026/2143. Gabidulin PCS: eprint.iacr.org/2026/2081;
  companion arxiv.org/abs/2609.09838.
- MCA: eprint.iacr.org/2026/1432 (Jo); ListFold: eprint.iacr.org/2026/3188,
  full text via arxiv.org/abs/2612.20259. The cited "2026/24" is
  eprint.iacr.org/2026/024 (PSI, not MCA — corrected in §1).
- LACUNA: eprint.iacr.org/2026/3184. Benchmarking: eprint.iacr.org/2026/1729.
- zk-PCD: eprint.iacr.org/2026/289 (PDF read). Holography PCD:
  eprint.iacr.org/2026/538 (PDF read).
- anthropics/crypto-notes: github.com/anthropics/crypto-notes (dual
  MIT/CC0), notes/000011-bitcoin-upgrade chapters 4, 8, 11 and the lean/
  organization.
