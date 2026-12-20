# SHA-256 compression netlist: packed protocol throughput

This report records the throughput of the fixed SHA-256 compression netlist's
**protocol-level packing** — the instance dimension riding the reverse
multiplication-friendly embedding through the layered GKR reduction — and of the
RMFE-packed product kernel it rests on, as one small-host column for the per-host
calibration the book's open items ask for
(`docs/book/src/future/open-items.md`, Measurements). The book's cost models rest
on estimates; the numbers below are measured on this repository's
`examples/throughput.rs` and the scalar baseline of the preceding
table-folding protocol at the revision this packing replaced, with the
field-multiplication counts that `jolt-field`'s `binary-mul-count` feature reports.

## The protocol-level packing

The round computation is no longer the straightforward table-folding version. A
batch's instance dimension splits into packs of sixteen instances; the low four
instance coordinates never become sumcheck challenges; every claim weighs a pack's
instances by `mu`, the unit-vector embeddings evaluated at a sampled product
point. Per layer, each family of claims — one family per distinct incoming
weighting — opens with a forty-seven-coefficient product polynomial: two field
multiplications per pack of sixteen cells carry the ANDs and the linear parts
together, the weights enter the coefficients by addition, and the verifier checks
the family's claim against the polynomial's mu-projection. One product point per
layer then fixes the fresh weighting the layer's pack-level tables ride, and each
family's cubic sumcheck over the (gate, pack) space folds tables sixteen cells
wide. The boundary claims collapse per family through one quadratic sumcheck and
a four-round pack expansion into a point opening on `Q`.

## Hosts

| Host | vCPUs | Memory | Notes |
| --- | ---: | ---: | --- |
| small host (this box) | 2 | 4 GiB | Intel Xeon, PCLMULQDQ, `--profile build-fast`, one thread |

The two InstaBox hosts of the earlier report (`binary-jolt-6vgem`,
`binary-jolt-yznfyh`) ran the kernel-only measurements of the preceding
table-folding revision and the crate's test suite; they were not reachable for
re-measurement after the protocol-level packing landed, so the columns below are
the small host's.

## The packed RMFE kernel at a 2^16-wide layer

The workload is the AND of the gate-input form values of 65,536 instance-gate
cells, the product term of the heaviest, unpadded round. The scalar reference
multiplies one field element per cell; the packed kernel rides the Keccak GKR's
reverse multiplication-friendly embedding, sixteen cells per field multiplication,
with the projection recovering the sixteen ANDs.

| Host | Scalar (s) | Packed (s) | Scalar multiplications | Packed multiplications | Multiplications per cell |
| --- | ---: | ---: | ---: | ---: | ---: |
| small host | 0.001 | <0.001 | 65,536 | 4,096 | 1.000 / 0.0625 |

## The packed reduction end to end

The layered GKR with the packing above, on real batches: 256, 1,024 and 4,096
SHA-256 compressions per proof. Wall clock is without the counting feature
(single run, otherwise idle host, one thread); the multiplication counts come
from the same binary run with `mul-count`, which roughly doubles the wall clock.

| Host | 2^8 compressions: prove (s) | verify (s) | 2^10: prove (s) | verify (s) | 2^12: prove (s) | verify (s) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| small host | 0.65 | 0.065 | 2.34 | 0.062 | 9.65 | 0.064 |

| Batch | Field multiplications | Per compression | Proof elements | Openings |
| --- | ---: | ---: | ---: | ---: |
| 2^8 | 51,527,130 | 201,278 | 2,282 | 5 |
| 2^10 | 200,838,138 | 196,131 | 2,440 | 5 |
| 2^12 | 798,082,170 | 194,844 | 2,598 | 5 |

The proof is about 2.3–2.6 thousand field elements and five openings — one per
boundary family, each opening point carrying `log_instances + 13` coordinates —
at the netlist's fixed size of 24,552 ANDs at depth 5 and 5,632 advice bits per
compression.

## The scalar baseline

The preceding table-folding protocol, at the revision this packing replaced, on
the same host and thread:

| Batch | Prove (s) | Verify (s) | Field multiplications | Per compression |
| --- | ---: | ---: | ---: | ---: |
| 2^3 | 0.234 | 0.052 | 10,632,960 | 1,329,120 |
| 2^8 | 6.148 | 0.049 | 328,500,016 | 1,283,203 |

At 2^8 the packing removes **6.4 times** the field multiplications and **9.4
times** the wall clock, and it keeps the prover's tables sixteen cells wide, so
2^12 — four thousand compressions in ten seconds on two cores — fits where the
table-folding protocol's per-layer form-value tables alone would need some 8.6
GiB.

## Method

Each end-to-end row is `cargo run --profile build-fast -p binary-jolt-sha256-gkr
--features test-utils[,mul-count] --example throughput` on an otherwise idle
host, one warm compilation, single run; the scalar baseline is the same command
against the preceding revision in a separate worktree, its `examples/counts.rs`
measuring the old protocol. The counts are exact, the timings indicative. The
crate's full test suite — eleven tests — passes on this host.
