# The BinaryRouter's routed reduction: throughput

This report records the throughput of the routed flat reduction of the
fixed SHA-256 compression netlist, the new `binary-jolt-router` crate, as
the per-host calibration the book's open items ask for. It is the routed
alternative to the flat paths of
`docs/reports/virtual-spartan-throughput.md` and
`docs/reports/flock-zerocheck-throughput.md` and to the layered GKR of
`docs/reports/sha256-netlist-throughput.md`: the netlist's wiring as a
sparse routing tensor — 450,424 entries, 311,608 of the `R_st`
subword-storage family keyed by the low-order address and `Inc`, 138,816
of the `R_sh` shift-extension family — the check gates' vanishing, the
four claimed layers' buses certified stage by stage through the tensor,
and one final batching sum-check that ends in a single opening on the
boundary table alone. The wire bits the flat paths commit become routed
columns, so the caller commits exactly the layered GKR's own 6,656
boundary bits per compression.

## Method

One warmup run, then repetitions sized to a fifteen-second budget per
measurement (at least five, at most twenty-five), single-threaded, on an
otherwise idle host. Medians carry the interquartile range, minimum and
maximum; the multiplication counts are one exact run each
(`F128::take_multiplication_counts`), and they are deterministic across
hosts. Timings come from a build without the `mul-count` feature; counts
from a second build with it. The harness is
`crates/binary-jolt-router/examples/throughput.rs` (`--json=PATH`,
`--quick` for a smoke run). The batch pads to at least one word-level
segment of sixteen instances; the sweep caps at `2^8` instances because
the stages' tables scale with the padded batch and this host's 4 GiB sets
the cap.

## Host

| Host | vCPUs | Memory | Notes |
| --- | ---: | ---: | --- |
| small host (this box) | 2 | 4 GiB | Intel Xeon, `--profile build-fast`, one thread |

The two InstaBox hosts of the layered GKR's report were not reachable from
this session, so this sheet carries this host alone; the layered GKR's
published small-host numbers are the comparison, and that host class is the
same 2-vCPU 4-GiB Intel Xeon.

## The routed reduction end to end

| Padded batch | prove (s) | verify (s) | Rate (per prove-second) | Proof elements | prove multiplications | verify multiplications |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 2^4 (16) | 0.240 (±0.002, 25) | 0.122 (±0.001, 25) | 66.7 | 410 | 17,243,435 | 8,447,482 |
| 2^5 (32) | 0.386 (±0.002, 25) | 0.140 (±0.001, 25) | 83.0 | 433 | 28,035,515 | 10,443,030 |
| 2^6 (64) | 0.654 (±0.008, 23) | 0.187 (±0.002, 25) | 97.8 | 456 | 49,619,675 | 14,434,098 |
| 2^7 (128) | 1.240 (±0.009, 13) | 0.267 (±0.003, 25) | 103.3 | 479 | 92,787,995 | 22,416,206 |
| 2^8 (256) | 2.574 (±0.024, 6) | 0.427 (±0.003, 25) | 99.4 | 502 | 179,124,635 | 38,380,394 |

## Against the layered GKR and the flat paths on the same host class

The layered GKR's published small-host numbers: prove 0.217 s at `2^4`,
0.762 s at `2^6` and 3.003 s at `2^8`, verify flat at 0.026–0.043 s,
proofs of 440–578 field elements, 190,872,624 prove multiplications at
`2^8`. The Virtual Spartan path's: prove 3.375 s and 235.9M prove
multiplications at `2^8`. The Flock path's: prove 3.163 s and 240.3M at
`2^8`.

| Batch | GKR | Spartan | Flock | Router | Router muls |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 2^4 | 0.217 | 0.241 | 0.086 | 0.240 | 17.2M |
| 2^6 | 0.762 | 0.832 | 0.831 | 0.654 | 49.6M |
| 2^8 | 3.003 | 3.375 | 3.163 | 2.574 | 179.1M |

At `2^8` the routed reduction proves in 2.574 s — 14% under the layered
GKR, 24% under the Virtual Spartan path, 19% under the Flock path — with
179.1M prove multiplications, 6% under the layered GKR's 190.9M, and its
proof of 502 elements sits between the Flock path's 493 and the layered
GKR's 532. The win comes from the statement's shape: the check stage runs
over the 5,888 check gates alone, the layer stages over the 18,976 wire
gates — the 24,864 rows the flat paths' single outer covers once, the
router covers once too, but its final batching sum-check runs over the
6,657 boundary coordinates instead of the flat paths' 25,633 flat ones.

The verifier is the routed path's own cost: 0.427 s at `2^8`, between the
Flock path's 0.578 s and the Virtual Spartan path's 0.304 s, and above the
layered GKR's flat 0.026–0.041 s — the per-stage decompositions through
450,424 tensor entries and the final weight table over the boundary
coordinate cube both scale with the batch. The committed table is the
routed path's own win: 6,656 boundary bits per compression, the layered
GKR's own boundary, against the flat paths' 25,633 flat coordinates —
one quarter — with the wire bits routed, never committed, and the stages'
tables host-only memory.

## Phase attribution at `2^8`

| Phase | Share of prove |
| --- | ---: |
| netlist evaluation over all instances | 8.2% |
| the stages' tables, products and cubic rounds | 77.8% |
| the stages' decompositions and reveals | 6.7% |
| the final weight table and inner rounds | 7.3% |

The stages' cubic rounds carry most of the prove — the check stage over
8,192 padded check-gate cells and the four layer stages over their padded
slot cubes — and the decompositions through the tensor, iterated once per
stage, cost 6.7% in all: the tensor is walked five times, once per stage,
each entry weighted by its destination's equality weight.

## What the routed path buys and owes

- **Buys**: 14–24% less prove time and 6–25% fewer prove multiplications
  than every published path on this host class at `2^8`, a committed table
  one quarter the flat paths' — the layered GKR's own boundary bits — and
  a protocol with no claim pools: the check stage and each layer's stage
  self-contained, their claims revealed as they are created and certified
  by the next stage.
- **Owes**: a verifier that scales with the batch (the per-stage
  decompositions and the final weight table), heavier than the layered
  GKR's flat one, and a proof slightly larger than the Flock path's. The
  routed statement is the netlist's own soundness argument — an
  assignment passing every check gate equals the honest compression —
  which the Lean development carries, as it does for the layered GKR.

## Reproduce

```sh
cargo nextest run --locked -p binary-jolt-router
cargo run --profile build-fast -p binary-jolt-router --features test-utils \
  --example throughput -- --json=throughput.json          # timings
cargo run --profile build-fast -p binary-jolt-router --features test-utils,mul-count \
  --example throughput -- --json=throughput-counts.json    # exact counts
```
