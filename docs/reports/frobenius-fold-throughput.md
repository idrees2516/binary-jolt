# The Frobenius fold of the dual SIMD flavors: throughput

This report records the throughput of the shouted fold — the
Frobenius-folded zero-check of the dual SIMD model's word level — of the
new `binary-jolt-frobenius` crate, as the per-host calibration the book's
open items ask for. The word level's packed residual, the exact packing of
the sixteen bit residuals, is proven to vanish on the (segment, row) cube —
sixteen times smaller than the bit level's (instance, row) cube — with the
residual's sixteen Frobenius images challenge-weighted into one folded
table, `σ_0 = id` the anchor, and no packing error analysis at all. The
crate also models the twist — the diagonal selector one challenge's
Frobenius orbit builds — whose orbit-keyed compression stays the recorded
open item.

## Method

One warmup run, then repetitions sized to a fifteen-second budget per
measurement (at least five, at most twenty-five), single-threaded, on an
otherwise idle host. Medians carry the interquartile range, minimum and
maximum; the multiplication counts are one exact run each
(`F128::take_multiplication_counts`), and they are deterministic across
hosts. Timings come from a build without the `mul-count` feature; counts
from a second build with it. The harness is
`crates/binary-jolt-frobenius/examples/throughput.rs` (`--json=PATH`,
`--quick` for a smoke run). The batch pads to at least one word-level
segment of sixteen instances; the sweep caps at `2^8` instances because
the folded tables scale with the padded batch's row cube and this host's
4 GiB sets the cap.

## Host

| Host | vCPUs | Memory | Notes |
| --- | ---: | ---: | --- |
| small host (this box) | 2 | 4 GiB | Intel Xeon, `--profile build-fast`, one thread |

The two InstaBox hosts of the layered GKR's report were not reachable from
this session, so this sheet carries this host alone; the layered GKR's
published small-host numbers are the comparison, and that host class is the
same 2-vCPU 4-GiB Intel Xeon.

## The shouted fold end to end

| Padded batch | prove (s) | verify (s) | Rate (per prove-second) | Proof elements | prove multiplications | verify multiplications |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 2^4 (16) | 0.117 (±0.003, 25) | 0.030 (±0.000, 25) | 136.4 | 49 | 4,849,653 | 98,347 |
| 2^5 (32) | 0.202 (±0.001, 25) | 0.031 (±0.001, 25) | 158.7 | 52 | 9,699,317 | 196,654 |
| 2^6 (64) | 0.376 (±0.004, 25) | 0.032 (±0.005, 25) | 170.0 | 55 | 19,398,645 | 393,265 |
| 2^7 (128) | 0.732 (±0.009, 21) | 0.036 (±0.001, 25) | 174.9 | 58 | 38,797,301 | 786,484 |
| 2^8 (256) | 1.533 (±0.014, 10) | 0.043 (±0.001, 25) | 167.0 | 61 | 77,594,613 | 1,572,919 |

## Against the bit-level paths on the same host class

The layered GKR's published small-host numbers: prove 3.003 s at `2^8`,
verify flat at 0.026–0.043 s, proofs of 440–578 field elements, 190.9M
prove multiplications at `2^8`. The Virtual Spartan path: 3.375 s and
235.9M at `2^8`. The Flock path: 3.163 s and 240.3M at `2^8`. The routed
reduction: 2.574 s and 179.1M at `2^8`.

| Batch | bit-level prove (GKR) | folded prove | folded proof | folded verify |
| ---: | ---: | ---: | ---: | ---: |
| 2^4 | 0.217 | 0.117 | 49 | 0.030 |
| 2^6 | 0.762 | 0.376 | 55 | 0.032 |
| 2^8 | 3.003 | 1.533 | 61 | 0.043 |

The folded check halves the layered GKR's prove time at every batch and
holds a proof of 49–61 field elements — an order of magnitude under every
bit-level path — because the word level's cube is sixteen times smaller:
the rounds run over the (segment, row) cube of one row-coordinate space of
32,768 cells per segment. The fold's own cost is visible: 45–51% of the
prove is the sixteen Frobenius powers per residual cell, and the round-zero
products of the bit level have no RMFE kernel to ride here — the packed
residual is precomputed through the kernel's `and_packed_words`, and the
sum-check's degree is 2, so its rounds cost 3% of the prove.

The statement is correspondingly narrower: the folded check certifies the
packed residual vanishes — the bit level's statement, exactly, through the
`σ_0` anchor and the injectivity of the packing — but its final claims
ride the word level's columns, and the caller authenticates the three
packed claims and the folded value against its word-level view before
accepting. It is the kernel of a folded word-level path, not a replacement
for the bit-level outer whose claims land on the committed boundary bits;
the production soundness anchor stays the bit level, the position the
magnetar README records, and the fold's account closes the word level's
soundness open item for the folded check itself.

## Phase attribution at `2^8`

| Phase | Share of prove |
| --- | ---: |
| netlist evaluation over all instances | 23.7% |
| row form-value bit tables | 21.8% |
| packed columns and packed residual | 6.3% |
| the fold's sixteen powers per cell | 45.2% |
| the folded zero-check's rounds | 3.0% |

The netlist evaluation and the row bit tables are the bit level's own
front end — three quarters of the prove — and the fold's powers carry
45%; the sixteen squarings per cell over the (segment, row) cube are the
fold's own arithmetic, field multiplications the bit level's round-zero
products do not pay. The folded rounds themselves are 3%: degree 2 over
a cube sixteen times smaller.

## What the fold buys and owes

- **Buys**: the word level's sound standalone check — the packed residual
  vanishing certified on its own cube through the exact Frobenius
  identities, no packing error analysis, the `σ_0` anchor at
  `2^{-128}` — at half the bit level's prove time and a tenth its proof
  size, and the twist selector family with its diagonal pinned against
  direct power computation.
- **Owes**: the caller's word-level authentication of the packed claims
  and the folded value — the crate supplies the kernel, not the
  downstream — and the fold's sixteen squarings per cell on the prover's
  path. The orbit-keyed compression of the paper's twist — sixteen
  challenges from one, at a `2^{-113}` bound — stays the recorded open
  item.

## Reproduce

```sh
cargo nextest run --locked -p binary-jolt-frobenius
cargo run --profile build-fast -p binary-jolt-frobenius --features test-utils \
  --example throughput -- --json=throughput.json          # timings
cargo run --profile build-fast -p binary-jolt-frobenius --features test-utils,mul-count \
  --example throughput -- --json=throughput-counts.json    # exact counts
```
