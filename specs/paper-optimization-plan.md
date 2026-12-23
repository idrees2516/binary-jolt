# Spec: Paper-by-paper optimization plan (Magnetar, IVC, Flock and the supporting lineages)

| Field       | Value |
|-------------|---|
| Author(s)   | binary-jolt maintainers |
| Created     | 2026-12-23 |
| Status | proposed |
| PR          | branch `paper-optimizations` (Phase 0 foundations landed there) |

## Summary

One plan mapping every part of the paper-driven upgrade brief (1A–7B) to
concrete crates, files, feature flags, and dependencies, with the exact
invariants, tests, and the before/after benchmark matrix that gate each
phase. The research basis is `docs/reports/paper-optimization-research.md`;
the goal is the Magnetar envelope (7.0–8.5M cycles/s core proving, 10–12.5k
SHA-256/s, ~450 KiB hash-based proofs, 5–8 ms verify) on this repository's
existing port-call ABI, GKR netlists, F_{2^128} arithmetic, WHIR stack, and
Lean hooks, without weakening any soundness tier or breaking ABI/golden
tests.

## Intent

### Goal

Implement the optimizations paper-by-paper, strictly per part, behind
explicit Cargo feature flags, with every proof artifact tagged with its
security basis, and contract-validated benchmarks on fixed trace lengths
(2^20, 2^22, 2^23, 2^24) that make each phase's delta measurable in
isolation.

Key abstractions introduced: a unified sum-check **Runner** (layouts, round
hooks, member batching); an aligned-**Subcube** packing layer (MosaicPCS
lift + batching); the **Frobenius-collapsed** one-hot check; the
**Bentley–Saxe interval scheduler** for IVC with host-only pending state;
and the **contract manifest** benchmark harness.

### Invariants (cross-cutting)

| # | Invariant | Enforcement |
|---|---|---|
| G1 | Existing CI, golden tests, and `BinaryJoltQed` invariants stay green during rollouts: every new backend/routing/IVC/streaming mode is behind a default-off Cargo feature | CI matrix runs `--no-default-features` and per-feature builds; `scripts/tests/test_ci_balance.py` extended with feature lanes |
| G2 | Every proof artifact carries its security basis: `soundness_tier` field in the proof header (`unique_decoding` vs `proximity_gap_list`), `model` (`rom`/`qrom`), `scope` (`ivc_for_p` vs `streaming_np`) | Typed enum in `binary-jolt-verifier` proof header; decode rejects artifacts whose tier disagrees with the configured profile |
| G3 | Deterministic Fiat–Shamir transcripts: challenge order, absorption order, and grinding windows are fixed per profile version; new profiles get new version tags, existing transcript bytes never change | Golden transcript fixtures per profile; `binary-jolt-transcript` schedule version test |
| G4 | Host-only pending state: unfinished IVC/interval-prover configurations and pending witnesses are never serialized into proofs | The scheduler's `Pending` types have no `serde::Serialize` impl (a compile-time negative test asserts `!impls Serialize`); proof encoder accepts only `Ready` artifacts |
| G5 | Port-call ABI byte-compatibility: parts 1C/3A/5A never change the record/frame layout of the existing port-call queues | Existing golden ABI fixtures re-run per phase; ABI doc versioned |

### Non-Goals

- No change to the port-call ABI wire format (only new family kinds behind
  flags).
- No new cryptographic assumptions anywhere: proximity-gap claims stay in
  the proven regime or are tagged as list-decoding-radius claims per DEEP
  Revisited; no unproven MCA beyond the 2026/1432 bounds, and nothing from
  `anthropics/crypto-notes` is taken as a soundness axiom (Part 7A extracts
  proof-organization patterns only).
- No rewrite of the WHIR/Ligerito backend internals for 4A/6B — parameter
  profiles and R&D comparison crates only.
- No zk of the core zkVM (zk-PCD's zero-knowledge machinery is scoped to
  the PCD prototype lane only, 6C).

## Evaluation

### Acceptance Criteria

- [ ] Phase 0 (this branch): `binary-jolt-sumcheck` crate (layout-generic
      runner with MSB and LSB orders, round hooks, member batching, degree
      schedules) compiles and its unit/property tests pass on default
      features; `binary-jolt-pcs` `mosaic` module (subcube layout, free
      lift, batching identity) passes disjointness/lift properties;
      `binary-jolt-arith` `frobenius` module passes one-hot detection
      properties incl. c_h = 0 resampling; `binary-jolt-recursion`
      `ivc-scheduler` passes the Bentley–Saxe partition properties with
      K-cap and host-only-state negative test.
- [ ] Phase 1 (1A/1B/1E wired): dual SIMD R1CS relations over the shared
      witness reduce through Virtual Spartan to one inner sum-check on the
      runner; segment claims satisfy the aligned-subcube linear identity;
      MosaicPCS emits one commitment and one evaluation argument for the
      mock relation; golden tests for the new profile only.
- [ ] Phase 2 (1C/1D): shift and sub-word store relations routed through
      BinaryRouter with verifier-side sparse R evaluation; Frobenius
      collapse replaces the (r,s) one-hot check in the memory path with
      2-of-3 A-evaluations; mutation tests (LACUNA-style encoding
      mutations) cannot make a Hamming-weight≥2 row pass.
- [ ] Phase 3 (3A/5A kernels): SHA-256 port-call bench with univariate-skip
      + pinned challenges + skipping-c shows ≥ 2x prover-side gain on the
      zerocheck share at 2^20/2^22 traces (per Flock's kernel share of
      42.3%), same proof semantics.
- [ ] Phase 4 (2A/2B/2C): interval scheduler drives the existing SHA-256
      GKR prover; anytime proofs at ≤ 5% premium over single-shot at K
      chosen for flat RAM (Guan's compiler numbers are the bar); API wall
      between `IvcForP` and `StreamingNp` scopes is type-enforced.
- [ ] Phase 5 (4A/5B): WHIR OOD profile variants emit different
      `soundness_tier` tags; streaming mode caps peak RSS at its budget on
      a 2^23 trace with ≤ 2x wall-clock (Nair–Thaler–Zhu bar).
- [ ] Phase 6 (6A–7B): sparse-lookup prototype for one decode table;
      Gabidulin R&D crate compiles isolated; LACUNA-style fuzzer finds 0
      regressions on landed phases (seeds of past bugs must be caught);
      manifest harness emits JSON+MD with the six contract metrics and the
      SHRINCS/SHA-256 sig-aggregation row; `BinaryJoltQed` reorganized
      Challenge/Solution/Witness + `SOUNDNESS.md` with mutation checks.

### Testing Strategy

Keep-classes per the test policy: property tests for the runner (random
polynomials, both layouts, degree schedules — keep class *behavior*);
transcript-determinism tests are *golden* (any change regenerates fixtures
explicitly, flagged in the PR); ABI tests are *contract* (wire fixtures);
LACUNA-style mutation tests are *differential* (verifier as oracle, Lean
statement as spec); benchmark manifests are *contract* tests on schema.
CPU coverage mandatory per phase; CUDA coverage required only for phases
touching the GPU lane (5B streaming, 3A kernels if CUDA-enabled). Proof or
key bytes change **only** under newly-versioned profiles — existing profiles
must be byte-stable.

### Performance

Baseline: current `main` benches (T26 GPU stage numbers in `report.md`;
CPU lanes in `scripts/bench/suites.json`). Targets per phase are the
ablation matrix below. "No regression" is verified by paired
`binary-jolt-bench-prod` runs before/after each phase merge.

## Design

### Architecture

Everything hangs off one new crate and four extended crates:

```
crates/binary-jolt-sumcheck/          NEW  Part 5A: unified runner
  src/lib.rs          — Runner API, Layout (Msb/Lsb), RoundHooks
  src/layout.rs       — the two variable orders and point bookkeeping
  src/member.rs       — SumcheckMember trait, weighted-claim batching
  src/accumulator.rs  — the fused eq-times-table fold (Msb/Lsb pairing)
  src/runner.rs        — prover/verifier drivers, endpoint checks
  src/field.rs        — small-field accumulation seams (2025/1117;
                        lands with the Phase-3 kernels)

crates/binary-jolt-pcs/               EXT  Part 1E: mosaic module
  src/mosaic/layout.rs  — aligned-subcube placement builder (suffix alloc)
  src/mosaic/lift.rs    — claim lift + batch identity + degree-2 sum-check
                          member adaptor for the runner
  feature: mosaic

crates/binary-jolt-arith/             EXT  Part 1D: frobenius module
  src/frobenius.rs  — c_h/C(r)/r' derivation with resampling, Δ* check,
                      sum-check summand adaptor
  feature: frobenius

crates/binary-jolt-recursion/         EXT  Parts 2A/2B/2C
  src/ivc/interval.rs    — Bentley–Saxe interval set, ready-at rule,
                            K-cap, partition oracle for the verifier
  src/ivc/scheduler.rs   — pending P_ARG continuations (host-only),
                            step/advance/merge lifecycle
  src/ivc/scope.rs       — IvcForP / StreamingNp typed API wall (2C)
  feature: ivc-scheduler

crates/binary-jolt-kernels/           EXT  Parts 3A/5A kernel seam
  src/zerocheck/         — univariate-skip (k_s=6), pinned challenges,
                            skipping-c round kernels as runner members
  feature: flock-zerocheck

scripts/bench/contract_manifest.py    NEW  Part 6E + 7B workload row
scripts/tests/test_benchmark_manifest.py
crates/binary-jolt-pcs-rd/             NEW  Part 6B R&D (Gabidulin,
                                          ListFold comparisons) — isolated,
                                          not in default members' CI path
crates/binary-jolt-fuzz/               NEW  Part 6D LACUNA-style
                                          encoding/binding mutation harness
```

### Per-part mapping (crate → files → flags → deps)

| Part | Files (new unless noted) | Feature flag | Depends on |
|---|---|---|---|
| 1A Dual SIMD R1CS | `binary-jolt-arith/src/dual_r1cs.rs` (relation pair struct + shared-witness typing), `binary-jolt-prover/src/family/` witness layout edits | `dual-simd-r1cs` | 5A runner |
| 1B Virtual Spartan | `binary-jolt-sumcheck/src/virtual_spartan.rs` (lockstep outer driver, α-batching, segment identity) | `virtual-spartan` | 1A, 1E layout |
| 1C BinaryRouter | `binary-jolt-arith/src/router/{mod,routing.rs,shifts.rs,stores.rs}` (R tensors public+sparse, Q_lo/Q_hi split) | `binary-router` | 1B claims |
| 1D Frobenius one-hot | `binary-jolt-arith/src/frobenius.rs` | `frobenius` | 5A |
| 1E MosaicPCS | `binary-jolt-pcs/src/mosaic/{mod,layout.rs,lift.rs}`; dual-rate recursion profile in `pcs` params | `mosaic` | 5A |
| 2A Interval scheduler | `binary-jolt-recursion/src/ivc/interval.rs` | `ivc-scheduler` | — |
| 2B Pluggable interval prover + host-only state | `binary-jolt-recursion/src/ivc/{scheduler.rs,state.rs}`; cached vs low-memory selector | `ivc-scheduler` | 2A, existing GKR provers |
| 2C Scope enforcement | `binary-jolt-recursion/src/ivc/scope.rs` | `ivc-scheduler` | 2A |
| 3A Batched Boolean kernel | `binary-jolt-kernels/src/zerocheck/{skip.rs,pinned.rs,skipping_c.rs}` wired into sha256/keccak port-call queues | `flock-zerocheck` | 5A |
| 3B Streaming batch mode | `binary-jolt-kernels/src/zerocheck/stream.rs` (chunked LDE, bounded buffers) | `flock-zerocheck` | 3A |
| 4A PCS query/folding profiles | `binary-jolt-verifier/src/whir/params.rs` (ood_samples field, profile table); `binary-jolt-pcs` backend read of profiles | `profiles-ood` | — |
| 5A Unified sum-check runner | `binary-jolt-sumcheck/src/{lib,member,accumulator,runner,field}.rs` | default-on in crate, referenced via `binary-jolt-transcript` `sumcheck` feature | jolt-field, jolt-sumcheck types |
| 5B Streaming prover mode | `binary-jolt-prover/src/stream/` (chunk emission split from evaluation passes) | `streaming-prover` | 5A |
| 6A Sparse lookups | `binary-jolt-kernels/src/sparse_lookup.rs` prototype for decode tables | `sparse-lookups` | SAK reference impl |
| 6B Gabidulin PCS / MCA / ListFold | `binary-jolt-pcs-rd/` isolated crate | `pcs-rd` | — |
| 6C Holography PCD prototype | `binary-jolt-recursion/src/pcd_proto.rs` — only if 6C go/no-go passes | `pcd-prototype` | GBF from 6B |
| 6D Constraint-guided fuzzing | `binary-jolt-fuzz/` (encoding/binding mutators + differential oracle) | fuzz-only crate, never in default CI path | golden fixtures |
| 6E Benchmark manifest | `scripts/bench/contract_manifest.py` + test | — (python) | 2026/1729 schema |
| 7A Lean scaffolding | `BinaryJoltQed/BinaryJoltQed/{Challenge,Solution,Witness,SOUNDNESS.md}` reorganization + `tools/mutate` hook | — | existing Lean layout |
| 7B Workload & constant-time hygiene | `scripts/bench/contract_manifest.py` SHRINCS row; `crates/*/src/ct.rs` conventions documented in the book | — | crypto-notes Ch.8 |

### Alternatives Considered

- **Folding (Nova-style) instead of the interval compiler** for 2A:
  rejected as primary because Guan's compiler needs only ordinary soundness
  of the underlying SNARG and preserves its error exactly, while folding
  chains need accumulation soundness analysis at depth; folding stays the
  BEEP-ladder's job where it already exists.
- **A single monolithic `binary-jolt-magnetar` crate**: rejected — guardrail
  1 requires incremental rollouts against live CI; per-module feature flags
  keep `main` buildable and golden-green at every merge.
- **Upstreaming into a16z/jolt's `jolt-sumcheck` directly**: rejected for
  the same rollout-safety reason; we consume upstream types
  (`DegreeSchedule`, `MemberDegrees`) but own the runner locally.

## Documentation

Book chapter `docs/book/src/` — "Paper-driven optimization" absorbing this
spec when the phases land, plus one page per landed part (runner, mosaic,
frobenius, scheduler) mirroring the spec sections. `SOUNDNESS.md` at
`BinaryJoltQed/` per Part 7A. The research report stays in
`docs/reports/`.

## Execution

| Phase | Parts | Gate to merge | This branch |
|---|---|---|---|
| 0 | 5A, 1E, 1D, 2A/2C foundations, 6E harness | new crates' tests green; `--no-default-features` workspace check green | **landed** |
| 1 | 1A, 1B wired end-to-end on mock relations | segment-identity property tests + golden profile | next |
| 2 | 1C, 1D into the memory path | LACUNA seed set clean; 2-of-3 evaluation reduction measured | |
| 3 | 3A/3A' kernels into port-call queues | ≥ 2x zerocheck-share gain at 2^20/2^22 | |
| 4 | 2B pluggable provers, 2C walls | ≤ 5% anytime premium, flat RAM at K-cap | |
| 5 | 4A profiles, 5B streaming | tier tags differ; RSS ≤ budget at ≤ 2x clock | |
| 6 | 6A–7B rigor | fuzzer catches planted faults; manifest schema test | |

## Benchmark & ablation matrix

Fixed trace lengths 2^20/2^22/2^23/2^24; contract metrics per run:
proving time, end-to-end time (incl. tracing & port queuing), peak RSS,
proof size, verifier time, cycles/op. SHA-256/s, Keccak/s, ERC-20 tx/s are
derived ops/s rows. CPU lane (AVX2+PCLMUL `--profile ci`) and GPU lane
(RTX 5090, cap 31 GiB) recorded separately; every row carries the
`soundness_tier` tag.

| Ablation | Base | +Phase 1 | +Phase 2 | +Phase 3 | +Phase 4 | +Phase 5 | Target |
|---|---|---|---|---|---|---|---|
| Core cycles/s (2^22) | measured per lane | ×1.15–1.3 | ×1.05–1.1 | ×1.1–1.2 | — | ×1.05–1.1 | 7.0–8.5M |
| SHA-256/s (port-call) | current GKR bench | — | — | ×2–3 | — | ×1.5–2 | 10–12.5k |
| Keccak-f/s (port-call) | current GKR bench | — | — | ×2–3 | — | ×1.5–2 | 6–9.5k |
| Proof size (2^22) | current | −10–20% (1E packing) | −5% (1D/1C) | — | — | −20–35% (4A OOD list profile) | 320–450 KiB |
| Verifier ms | current | −15–25% | −5–10% | — | — | −10–20% | 5–8 |
| Peak RSS (2^22) | current | — | — | — | K-cap flat | −20–30% | 4.5–6.2 GiB |
| ERC-20 tx/s (token logic) | current | ×1.1–1.2 | ×1.05 | — | — | ×1.05 | 100–115k |
| Signed+Merkle ERC-20 tx/s (SHRINCS row) | pq-sig lane | — | — | ×2–3 | — | ×1.5–2 | 1.2–2.5k CPU / 5–10k GPU |
| IVC anytime premium (2^14 SHA) | n/a | — | — | — | ≤ 5% at flat RAM ≤ K-cap | — | ≤ 5% |

Every phase merge attaches the paired before/after manifest JSONs to the PR;
regressions beyond the stated band block merge (bench-contract test reads
both manifests and compares).
