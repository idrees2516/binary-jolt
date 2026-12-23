# The BinaryRouter's routing checks: throughput on the fixed netlist's rotations

This report records the throughput of the `binary-jolt-router` crate: the
routing check of the sparse tensors — the shift extension `R_sh` of one σ
rotation over word cubes of growing width — and the increment check of a
sub-word store timeline. The routing check is two sum-checks: a degree-2
zero-check over the target cube (claimed total zero, public equality weight,
round zero exact with conditional adds only) and the degree-2 source fold
that discharges the routed claim and ends in the ordinary multilinear
opening of the source table.

## Method

One warmup run, then repetitions sized to a fifteen-second budget per
measurement (at least five, at most twenty-five), single-threaded, on an
otherwise idle host. Medians carry the interquartile range. The harness is
`crates/binary-jolt-router/examples/throughput.rs` (`--json=PATH`, `--quick`
for a smoke run). The workload is the routing of `rotr 7` over the word
cube: every target bit routes one source bit, so the routed table is the
word table rotated; the increment check runs a sixty-four-word memory with
twenty-four stores.

## Host

| Host | vCPUs | Memory | Notes |
| --- | ---: | ---: | --- |
| binary-jolt-6vgem | 4 | 8 GiB | Intel Xeon, `--release`, one thread |

## The routing check

| Target bits | prove (s) | Bits per prove-second | verify (s) |
| ---: | ---: | ---: | ---: |
| 512 | 0.000021 (IQR 0.0000001, 25) | 24,096,690 | 0.000006 (IQR 0.00000001, 25) |
| 8,192 | 0.000406 (IQR 0.0000086, 25) | 20,178,834 | 0.000098 (IQR 0.0000001, 25) |
| 131,072 | 0.008190 (IQR 0.000156, 25) | 16,008,791 | 0.001815 (IQR 0.0000365, 25) |

The routing check holds 16–24 million target bits per prove-second and
72–88 million per verify-second across the sweep. Round zero is exact with
conditional adds only — the summand's non-`eq` factors are bits — so the
prover's field multiplications sit entirely in the equality-table build and
the deeper rounds' folding; the check is one to two orders of magnitude
lighter than the netlist reductions it serves, as the design intends: the
router is the cheap plumbing between the witness and the folding.

## The increment check

| Words | Stores | prove (s) |
| ---: | ---: | ---: |
| 64 | 24 | 0.000017 (IQR 0.00000004, 25) |

The increment check of the `Inc` marks — one one-hot row per store — costs
seventeen microseconds at this width: the timeline's residual is the XOR of
bit tables, so the whole check rides the conditional-add path of its round
zero and the cheap folding beyond it.

## Open items

- The word-level packing of the routing checks (the RMFE kernel's sixteen
  cells per multiplication on the round-zero products) stays unmeasured:
  the routing check's round zero has no products, so the packing would ride
  the equality-table build instead — a different shape than the netlist
  lanes', and not yet worth its error analysis.
- The Frobenius folding and MosaicPCS of the Magnetar paper — the phases
  after the router — are separate specs, not yet landed.

## Harness output

`crates/binary-jolt-router/examples/throughput.rs` writes the same numbers
machine-readably (`--json=PATH`).
