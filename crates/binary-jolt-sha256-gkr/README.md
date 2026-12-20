# SHA-256 compression netlist over GF(2^128)

This crate holds the first item the book's precompile design owes
(`docs/book/src/future/precompiles.md`): the fixed SHA-256 compression netlist, with
a test that the circuit accepts honest compression values, and a batched layered GKR
reduction in the model of [`binary-jolt-keccak-gkr`](../binary-jolt-keccak-gkr/).

## The fixed netlist

The record commits `a_1..a_64`, `e_1..e_64` and the schedule words `W_16..W_63`
(176 words, 5,632 advice bits), the chaining value and block are read from the
boundary, and the outputs are checked against the feedforward. Every modular sum is
checked by carry relations instead of computed:

- a two-addend sum `s = x + y mod 2^32` is checked by the linear carry vector
  `c_i = s_i ⊕ x_i ⊕ y_i` with `c_0 = 0` and `(s_i ⊕ y_i)(s_i ⊕ x_i) = c_i ⊕ c_{i+1}`,
  one AND per bit;
- a `k`-addend sum reduces to two with `k − 2` carry-save adders
  `u = x ⊕ y ⊕ z`, `v = z ⊕ (x ⊕ z)(y ⊕ z)`, each one AND per bit.

The trimmed form drops the ANDs whose product constrains a dropped carry-out, and the
two carry-save gates per round whose shifted inputs leave bit zero constant fold away
entirely: **24,552 ANDs at depth 5**, the design's own count, with all 64 rounds
checked side by side. `sha256::netlist()` builds it; the tests pin the counts, accept
honest compressions against the `sha2` reference, and reject tampered advice.

## The reduction

`sumcheck::prove` reduces "the committed boundary follows the SHA-256 compression"
to openings on the boundary table `Q(instance, word, bit)`, zero-padded to 256
words per instance, one opening per boundary family. The round computation rides
the reverse multiplication-friendly embedding at the protocol level, the way the
Keccak GKR does: a batch's instance dimension splits into packs of sixteen
instances, the low four instance coordinates never become sumcheck challenges,
and every claim weighs a pack's instances by `mu` — the unit-vector embeddings
evaluated at a product point.

Per layer, the claims arriving on the layer's wires — one family per distinct
instance weighting, one per layer above — each open with a forty-seven-coefficient
**product polynomial**: the weighted sum of the packs' unprojected gate
polynomials, each pack's polynomial the product of the two input embeddings plus
the linear part riding the all-ones embedding, two field multiplications per
sixteen cells, the weights entering the coefficients by addition. The verifier
checks the family's claim against the polynomial's mu-projection, then one
product point per layer fixes the fresh weighting `mu'` and its sum `kappa` that
carry the layer's tables. Each family runs one cubic sumcheck over the (gate,
pack) space — the gate variables first, then the pack variables — with the
summand `w * (a * b + kappa * c)` on pack-level tables the subset sums of `mu'`
build from the pack's bits. The final claims decompose through the netlist's
affine coefficients onto the shallower wire buses and the boundary, all carrying
`mu'`, so the packing propagates down the layers. After the bottom layer the
boundary claims — one family per layer's weighting — each collapse through one
quadratic sumcheck over the (word-bit, pack) space and a four-round sumcheck over
the pack's sixteen instances into a point opening on `Q`.

`rmfe` ports the Keccak GKR's reverse multiplication-friendly embedding, `packed`
the kernels and the protocol-level pieces on top of it. At a `2^16`-wide layer the
kernel spends one field multiplication per sixteen cells instead of one per cell,
and the protocol carries the ratio through: `examples/throughput.rs` prints the
end-to-end measurements — at real batch sizes, 2^8 to 2^12 compressions, with the
exact field-multiplication counts under the `mul-count` feature — and
`docs/reports/sha256-netlist-throughput.md` records them: against the preceding
table-folding revision, 6.4 times fewer field multiplications and 9.4 times the
wall clock at 2^8, and 2^12 — four thousand compressions — proving in ten seconds
on two cores where the clear version's tables would not fit memory at all.

## Soundness argument

An assignment passing every check equals the honest compression: the carry
relations make each checked vector the true carry vector by induction from `c_0 =
0`, so each committed word equals its sum of addends; the schedule words satisfy the
expansion, so `W` is the true schedule; the round words then satisfy the true
recurrence, so `a_1..a_64` and `e_1..e_64` are the honest registers by induction on
rounds; and the feedforward checks fix the outputs.

The Lean development `BinaryJoltQed/Piop/Sha256` carries this in the form of the
Keccak development's: `Defs/Compression.lean` models the words, the round
functions, the carry machinery and the check gates the Rust builder wires — with
the value plumbing (`value_split`, `value_inj`) proved — and
`Proofs/Soundness.lean` proves the three facts the argument rests on, with no
`sorry`:

- `carryCheck_sound`: the two-addend carry check forces the checked word to equal
  `x + y mod 2^32` — the carry relations make the checked vector the true carry
  vector by induction from `c_0 = 0`;
- `csa_sound`: one carry-save adder carries `x + y + z = u + 2v` exactly, the
  identity the `k`-addend reductions chain;
- `shift_sound`: the doubled carry word carries `2v` up to the dropped top bit.

The composition — chaining these through every round, schedule and feedforward
check to the equality of the whole record with the honest compression — is what
the argument above describes and remains owed, in the development's `Defs` model.

## Checks

```sh
cargo nextest run --locked -p binary-jolt-sha256-gkr
cargo clippy --locked -p binary-jolt-sha256-gkr --all-features --all-targets
cargo run --profile build-fast -p binary-jolt-sha256-gkr --features test-utils,mul-count \
  --example throughput
```

Batches run from one full pack of sixteen instances (`MIN_LOG_INSTANCES`) up to
`2^26`; smaller batches pad up to sixteen honest rows, the padding compressing the
initial chaining value under a zero block like any honest call. No PCS is supplied
and no Fiat–Shamir analysis is claimed; the challenger contract is the caller's,
as in the Keccak GKR crate. The integration of the SHA-256 family into the
Keccak port-call ABI changes proof and key bytes and starts as a spec:
`specs/sha-256-port-calls.md`.
