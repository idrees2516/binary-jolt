# binary-jolt-magnetar

The dual SIMD R1CS of the fixed netlists and its Virtual Spartan reduction.

The crate holds the Magnetar-shaped flat view of the fixed SHA-256 compression
netlist: the netlist's gates as the rows of one R1CS over the shared
bit-value witness, and the Spartan-shaped protocol that folds the rows to one
opening. It is the reference implementation of the book's `spartan.outer`
batch on this netlist: one zero-check of degree 3 over the (instance, row)
cube, the row variables binding first and the instance challenges drawn last,
leaving the claims `v_A`, `v_B`, `v_C` on virtual columns that the single
inner sum-check over the flat witness table absorbs.

## Model

The witness is the flat bit table `W(instance, coordinate)`: the 6,656 boundary
bits, the wire bits of every layer's bus, and the constant, in that order. One
row per gate — 24,864 rows for the trimmed SHA-256 circuit — reads
`a·b ⊕ c ⊕ o = 0`, with `a`, `b` and `c` the gate's affine forms over the
coordinates and `o` the output wire's bit. A gate with a constant `b` form
rides the constant coordinate as its `B` row, so wire and check gates are rows
of one shape; the `C` row carries the output wire's coordinate. The word level
of the dual model packs one `u16` word with the same coordinate's bit for
sixteen consecutive instances — one power-of-two subcube of the instance cube
— and the prover's round-zero products ride the RMFE-packed kernel, sixteen
cells per field multiplication, exactly where the packing is exact on the bit
tables.

The protocol: both sides observe the domain and dimensions, sample the
equality point `τ` over the (instance, row) cube, and run one cubic
sum-check with claimed total zero; the claimed sum is the weighted vanishing
of the rows, so a witness that fails a check gate has no proof. The outer
leaves three claims at `(r_inst, r_row)`, the challenges drawn rows first and
instances last; their coefficient vectors over the flat coordinates and the
instance point mix, with challenge weighting, into one weight table, and one
degree-2 sum-check over the (instance, coordinate) cube — the single inner
sum-check over `W` — balances their total and ends in one ordinary
multilinear opening that the caller authenticates against its commitment.

The batch pads to at least one segment (sixteen instances) with honest
zero-block compressions, so every batch runs the word level.

## Security

The reduction is completeness- and soundness-critical without a Fiat-Shamir
analysis; the `Challenger` contract is the caller's, as in the Keccak and
SHA-256 GKR crates. The word-level residual is the exact packing of the
sixteen bit residuals through the RMFE projection — the tests certify that
bit for bit — but a sound word-level outer of its own (the packing's error
analysis on the deeper rounds) is not implemented; it stays this crate's
recorded open item. The flat table includes the wire bits, so the caller
commits about four times the bits the layered GKR's boundary does; that is
this design's own cost, and the report states it.

## Reproduce

```sh
cargo nextest run --locked -p binary-jolt-magnetar
cargo run --profile build-fast -p binary-jolt-magnetar --features test-utils \
  --example throughput -- --json=throughput.json          # timings
cargo run --profile build-fast -p binary-jolt-magnetar --features test-utils,mul-count \
  --example throughput -- --json=throughput-counts.json    # exact counts
```

The measurements land in `docs/reports/virtual-spartan-throughput.md`.
