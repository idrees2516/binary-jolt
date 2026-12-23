# Virtual Spartan on the dual SIMD R1CS: throughput

This report records the throughput of the flat Virtual Spartan reduction of
the fixed SHA-256 compression netlist, the new `binary-jolt-magnetar` crate,
as the per-host calibration the book's open items ask for. It is the flat
alternative to the layered GKR reduction of `docs/reports/sha256-netlist-throughput.md`:
the netlist's 24,864 gates as the rows of one R1CS over the flat witness
(6,656 boundary bits, 18,976 wire bits, the constant; 25,633 coordinates),
one outer zero-check of degree 3 over the (instance, row) cube, and one inner
sum-check over the flat witness table, ending in a single opening.

## Method

One warmup run, then repetitions sized to a fifteen-second budget per
measurement (at least five, at most twenty-five), single-threaded, on an
otherwise idle host. Medians carry the interquartile range, minimum and
maximum; the multiplication counts are one exact run each
(`F128::take_multiplication_counts`), and they are deterministic across
hosts. Timings come from a build without the `mul-count` feature; counts from
a second build with it. The harness is `crates/binary-jolt-magnetar/examples/throughput.rs`
(`--json=PATH`, `--quick` for a smoke run). The batch pads to at least one
word-level segment of sixteen instances, so every batch runs the packing;
the sweep caps at `2^8` instances because the flat witness table is about
four times the layered GKR's boundary table and this host's 4 GiB sets the
cap.

## Host

| Host | vCPUs | Memory | Notes |
| --- | ---: | ---: | --- |
| small host (this box) | 2 | 4 GiB | Intel Xeon, `--profile build-fast`, one thread |

The two InstaBox hosts of the layered GKR's report were not reachable from
this session, so this sheet carries this host alone; the layered GKR's
published small-host numbers are the comparison, and that host class is the
same 2-vCPU 4-GiB Intel Xeon.

## The reduction end to end

| Padded batch | prove (s) | verify (s) | Rate (per prove-second) | Proof elements | prove multiplications | verify multiplications |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 2^4 (16) | 0.241 (±0.014, 25) | 0.062 (±0.001, 25) | 66.3 | 137 | 15,093,011 | 1,969,630 |
| 2^5 (32) | 0.424 (±0.022, 25) | 0.077 (±0.001, 25) | 75.5 | 144 | 29,813,091 | 3,566,135 |
| 2^6 (64) | 0.832 (±0.020, 19) | 0.102 (±0.002, 25) | 76.9 | 151 | 59,253,251 | 6,759,136 |
| 2^7 (128) | 1.616 (±0.031, 10) | 0.168 (±0.006, 25) | 79.2 | 158 | 118,133,571 | 13,145,129 |
| 2^8 (256) | 3.375 (±0.060, 5) | 0.304 (±0.005, 25) | 75.9 | 165 | 235,894,211 | 25,917,106 |

## Against the layered GKR on the same host class

The layered GKR's published small-host numbers: prove 0.217 s at `2^4`,
0.762 s at `2^6` and 3.003 s at `2^8`, verify flat at 0.026–0.043 s across
batches, proofs of 394–578 field elements, 190,872,624 prove
multiplications at `2^8`.

| Batch | GKR prove | Spartan prove | GKR verify | Spartan verify | GKR proof | Spartan proof |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 2^4 | 0.217 | 0.241 (+11%) | 0.028–0.043 | 0.062 | 440 | 137 |
| 2^6 | 0.762 | 0.832 (+9%) | 0.026–0.041 | 0.102 | 486 | 151 |
| 2^8 | 3.003 | 3.375 (+12%) | 0.026–0.041 | 0.304 | 532 | 165 |

The flat Spartan costs 9–12% more prove time and about 24% more prove
multiplications at `2^8` (235.9M against 190.9M), but its proof is 2.5–3.4
times smaller: one cubic outer of `15 + k` rounds and one quadratic inner of
`15 + k`, against five layered sum-checks with bus claims. The verifier is
the flat path's own cost: its weight table over the flat coordinate cube
scales with the batch, so verify grows from 0.062 s at `2^4` to 0.304 s at
`2^8` where the layered GKR's stays flat — the layered reduction's
boundary-only tables are what keep its verifier constant. The committed
table is the other cost: the flat witness (boundary and wires) is about four
times the layered GKR's boundary bits per compression.

## Phase attribution at `2^8`

| Phase | Share of prove |
| --- | ---: |
| netlist evaluation over all instances | 8.7% |
| row form tables | 12.9% |
| RMFE-packed round-zero products | 1.8% |
| outer sum-check rounds | 52.6% |
| claims' decomposition | 0.2% |
| flat witness and inner weight tables | 7.5% |
| inner sum-check rounds | 16.2% |

The outer's rounds carry half the prove — the same share the layered GKR's
rounds carry — and the inner's rounds 16%; the packed products are 1.8%,
the kernel having removed the multiplications they replaced.

## What the flat path buys and owes

- **Buys**: a proof 2.5–3.4× smaller (137–165 elements), a protocol with no
  claim pools (one outer, one inner, one opening), and the reference
  implementation of the book's `spartan.outer` batch on a fixed netlist,
  with the word-level packing certified bit for bit by the crate's tests.
- **Owes**: 9–12% prove time, a verifier that scales with the batch (the
  flat coordinate cube's weight table), and four times the committed bits.
  A sound word-level outer — the RMFE error analysis carrying the packing
  past round zero — remains the recorded open item, as it is for the layered
  GKR's deeper rounds.

## Reproduce

```sh
cargo nextest run --locked -p binary-jolt-magnetar
cargo run --profile build-fast -p binary-jolt-magnetar --features test-utils \
  --example throughput -- --json=throughput.json          # timings
cargo run --profile build-fast -p binary-jolt-magnetar --features test-utils,mul-count \
  --example throughput -- --json=throughput-counts.json    # exact counts
```
