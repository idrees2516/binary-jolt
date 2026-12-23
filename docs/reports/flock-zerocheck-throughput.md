# Flock zero-check kernels: throughput on the SHA-256 targets

This report records the throughput of the Flock zero-check kernel and the
flat reduction built from it, the new `binary-jolt-flock` crate, against the
SHA-256 throughput targets of the book's precompile chapter. The kernel
proves a residual table vanishes on its Boolean cube: claimed sum zero,
public `eq(τ, ·)` weight, degree-3 rounds, the round-zero products through
the RMFE-packed kernel. The reduction is five independent zero-checks — one
per layer of the fixed netlist — with every claim decomposed onto the flat
table of boundary and wire bits, and one final batching sum-check that
leaves a single opening.

## Method

One warmup run, then repetitions sized to a fifteen-second budget per
measurement (at least five, at most twenty-five), single-threaded, on an
otherwise idle host. Medians carry the interquartile range, minimum and
maximum; the multiplication counts are one exact run each
(`F128::take_multiplication_counts`), and they are deterministic across
hosts. Timings come from a build without the `mul-count` feature; counts from
a second build with it. The harness is
`crates/binary-jolt-flock/examples/throughput.rs` (`--json=PATH`, `--quick`
for a smoke run). The sweep caps at `2^8` instances: the flat table is about
four times the layered GKR's boundary table, and this host's 4 GiB sets the
cap.

## Host

| Host | vCPUs | Memory | Notes |
| --- | ---: | ---: | --- |
| small host (this box) | 2 | 4 GiB | Intel Xeon, `--profile build-fast`, one thread |

The two InstaBox hosts of the layered GKR's report were not reachable from
this session, so this sheet carries this host alone; the layered GKR's
published small-host numbers are the comparison, and that host class is the
same 2-vCPU 4-GiB Intel Xeon.

## The zero-check kernel

The workload is a synthetic vanishing residual — `a` and `b` random bits,
`c_o` their AND — over a cube of the given width.

| Cells | prove (s) | Cells per prove-second | Proof elements | Multiplications |
| ---: | ---: | ---: | ---: | ---: |
| 4,096 | 0.0008 (IQR 0.0008, 25) | 5,051,838 | 51 | 86,120 |
| 65,536 | 0.0146 (IQR 0.001, 25) | 4,500,372 | 67 | 1,378,280 |
| 1,048,576 | 0.2143 (IQR 0.009, 25) | 4,892,293 | 83 | 22,052,840 |

The kernel holds 4.5–5.0 million cells per prove-second across the three
widths, at 21.03 field multiplications per cell — the round-zero products
ride the packed kernel (one multiplication per sixteen cells) and the deeper
rounds' table arithmetic dominates. The kernel's proofs are 51–83 field
elements over `log cells` rounds.

## The flat reduction end to end

| Batch | prove (s) | verify (s) | Rate (per prove-second) | Proof elements | prove multiplications | verify multiplications |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 2^2 (4) | 0.086 (±0.001, 25) | 0.045 (±0.000, 25) | 46.3 | 355 | 4,060,959 | 1,125,258 |
| 2^3 (8) | 0.136 (±0.006, 25) | 0.053 (±0.001, 25) | 59.0 | 378 | 7,810,343 | 1,938,355 |
| 2^4 (16) | 0.232 (±0.002, 25) | 0.070 (±0.000, 25) | 69.0 | 401 | 15,309,111 | 3,564,516 |
| 2^6 (64) | 0.831 (±0.021, 18) | 0.171 (±0.002, 25) | 77.0 | 447 | 60,301,719 | 13,321,350 |
| 2^8 (256) | 3.163 (±0.051, 5) | 0.578 (±0.005, 25) | 80.9 | 493 | 240,272,151 | 52,348,488 |

## Against the layered GKR on the same host class

The layered GKR's published small-host numbers: prove 0.084 s at `2^2`,
0.762 s at `2^6` and 3.003 s at `2^8`, verify flat at 0.026–0.043 s, proofs
of 394–578 field elements, 190,872,624 prove multiplications at `2^8`.

| Batch | GKR prove | Flock prove | GKR verify | Flock verify | GKR proof | Flock proof |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 2^2 | 0.084 | 0.086 (+2%) | 0.028–0.043 | 0.045 | 394 | 355 |
| 2^6 | 0.762 | 0.831 (+9%) | 0.026–0.041 | 0.171 | 486 | 447 |
| 2^8 | 3.003 | 3.163 (+5%) | 0.026–0.041 | 0.578 | 532 | 493 |

The flat flock costs 2–9% more prove time and about 26% more prove
multiplications at `2^8` (240.3M against 190.9M), for a proof 5–18% smaller
and a code path with no claim pools: five self-contained zero-checks and one
batching sum-check, against the layered GKR's five sum-checks coupled
through their absorbed-claim pools. The flat table's 24,864 gate rows sit
just under the flat-constraint row of the book's comparison table
(25,470–31,744 for the BitZ paper's accounting of SHA-256). The verifier is
the flat path's cost again: its weight table over the flat coordinate cube
scales with the batch, 0.045 s at `2^2` to 0.578 s at `2^8` where the
layered GKR's stays flat, and the committed table carries the wire bits,
four times the layered GKR's boundary.

## Phase attribution at `2^8`

| Phase | Share of prove |
| --- | ---: |
| netlist evaluation over all instances | 10.3% |
| final batching sum-check | 29.8% |
| layer 5: tables / rounds / decompose | 3.5 / 7.0 / 0.1% |
| layer 4: tables / rounds / decompose | 1.0 / 6.9 / 0.0% |
| layer 3: tables / rounds / decompose | 2.8 / 13.8 / 0.1% |
| layer 2: tables / rounds / decompose | 1.0 / 7.2 / 0.0% |
| layer 1: tables / rounds / decompose | 2.5 / 13.9 / 0.1% |

The layers' zero-check rounds carry ~49% of the prove and the final batching
sum-check 30% — the flat table is four times the boundary sum-check the
layered GKR runs (12% of its prove at `2^10`), which is the structural cost
of deferring every claim to one flat batch instead of absorbing them layer by
layer. The decompositions cost 0.3% in all.

## Reproduce

```sh
cargo nextest run --locked -p binary-jolt-flock
cargo run --profile build-fast -p binary-jolt-flock --features test-utils \
  --example throughput -- --json=throughput.json          # timings
cargo run --profile build-fast -p binary-jolt-flock --features test-utils,mul-count \
  --example throughput -- --json=throughput-counts.json    # exact counts
```
