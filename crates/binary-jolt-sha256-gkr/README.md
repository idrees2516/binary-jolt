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
to one opening on the boundary table `Q(instance, word, bit)`, zero-padded to 256
words per instance — the next power of two of the circuit's 208 boundary words. The
reduction is family-generic: `sumcheck::prove_netlist` and its companions take any
netlist, its transcript domain label and its boundary rows, and the table width
follows the netlist's `boundary_words` through `Netlist::boundary_pad` — SHA-256's
208 words pad to 256 (thirteen word coordinates), and a wider circuit such as
BLAKE2s' 355 words pads to the 512-word table (fourteen), the generalization past
the first 256-word table this README and the spec owed. Per layer, one cubic sumcheck over the (instance, gate) indices
mixes the layer's residual zero-test with the claims absorbed from the layers above;
the final claims decompose through the netlist's affine coefficients onto the
shallower wire buses and the boundary; after the bottom layer one quadratic
sumcheck collapses the boundary claims into the returned point opening. The round
computation is the table-folding version, clear over clever, but no longer purely
scalar: the prover materializes the weight and form-value tables once per layer and
folds them in half each round — in place, into their front halves — binding the gate
variables first and the instance variables after, least significant bit first.

`rmfe` ports the Keccak GKR's reverse multiplication-friendly embedding, and
`packed` the AND-product kernel on top of it: sixteen gate pairs ride one field
multiplication, and the projection recovers the sixteen ANDs. The kernel rides
inside the reduction: the zeroth round of every layer's sumcheck — the one over the
full `(instance, gate)` cube, where the form tables are still bits — forms its
even-cell products through the packed kernel, so a `2^16`-wide layer spends 4,096
field multiplications where the scalar path spent 65,536. Bits multiplied by
general weights (the absorbed claims' inner sums, the round-zero product and carry
terms) become conditional adds, exact in characteristic two. End to end this
removes forty percent of the prover's field multiplications
(`docs/reports/sha256-netlist-throughput.md` records the proper measurements:
repetitions, medians, interquartile ranges, and the exact counts through the
`mul-count` feature). The deeper protocol-level packing — the instance dimension
riding packed elements through normalized-equality rounds, as the Keccak GKR does
— remains the next step this kernel models.

The netlist model (`netlist`), the word-level gate builder (`builder`: forms for one
boundary word, the rotations and shifts, the carry-checked sums) and the reduction
itself are shared with the family crates that follow: the BLAKE2s netlist of
`binary-jolt-blake2s-gkr` is the second consumer of the template, and its 355-word
boundary is why the reduction generalizes past the 256-word table.

## The carry-hint variant

`sha256::netlist_carry_hint` is the depth-1 alternative of the carry-hint
zerocheck (`specs/carry-hint-zerocheck.md`): the record's advice is unchanged —
the 176 words of `a`, `e` and the schedule — and the boundary appends 544
carry-hint words after the outputs: seven per round (`t1 = h + Σ1(e)`,
`t2 = t1 + Ch`, `t3 = t2 + K`, `t4 = t3 + W`, `Ch`, `Maj`, `p1 = t4 + Σ0(a)`,
the first six the partial sums of the `T` reduction with `Ch` and `Maj`
carrying their own AND checks through `builder::add_and_check`) and two per
schedule word (`q1 = σ1 + W_{k-7}`, `q2 = q1 + σ0`). Every checked sum is then
a two-addend check between boundary words and no gate reads a wire: **depth 1
with 22,696 ANDs**, against the depth-5 netlist's 24,552 — the carry-save
adders' ANDs replace one-for-one by the second two-addend check of each
three-addend sum. The boundary is 752 words, the table 1,024; `prove_carry_hint`
and `verify_carry_hint` ride the same reduction under the hint domain label,
and `witness::generate_honest_carry_hint` lays the rows. The report's
carry-hint section records the measured trade.

The Lean side needs no new composition: `partialSum_threeAddend`
(`Proofs/Soundness.lean`, proved) turns the two chained two-addend checks into
the three-addend word equation, so `sha256_composition_sound` covers the
carry-hint netlist verbatim.

## Soundness argument

An assignment passing every check equals the honest compression: the carry
relations make each checked vector the true carry vector by induction from `c_0 =
0`, so each committed word equals its sum of addends; the schedule words satisfy the
expansion, so `W` is the true schedule; the round words then satisfy the true
recurrence, so `a_1..a_64` and `e_1..e_64` are the honest registers by induction on
rounds; and the feedforward checks fix the outputs. The Lean development proves this
argument: `carryChain_twoAddend` and `carrySave_threeAddend`
(`BinaryJoltQed/Piop/Sha256/Proofs/Soundness.lean`, the carry and carry-save
bridges from the gate checks to the word equations) and
`sha256_composition_sound` (`Proofs/Composition.lean`, the schedule → rounds →
feedforward composition against the honest reference of `Defs/Compress.lean`)
are proved; the gate-level form-evaluation bridges (`Proofs/Bridge.lean`) are
the remaining obligations `owed-proofs.txt` records.

## Checks

```sh
cargo nextest run --locked -p binary-jolt-sha256-gkr
cargo clippy --locked -p binary-jolt-sha256-gkr --all-features --all-targets
cargo run --profile build-fast -p binary-jolt-sha256-gkr --features test-utils \
  --example throughput -- --json=throughput.json
cargo run --profile build-fast -p binary-jolt-sha256-gkr --features test-utils,mul-count \
  --example throughput -- --json=throughput-counts.json
```

No PCS is supplied and no Fiat–Shamir analysis is claimed; the challenger contract
is the caller's, as in the Keccak GKR crate. The integration of the SHA-256 family
into the Keccak port-call ABI changes proof and key bytes and starts as a spec:
`specs/sha-256-port-calls.md`.
