# BLAKE2s compression netlist over GF(2^128)

This crate holds the next items the book's precompile design owes
(`docs/book/src/future/precompiles.md`): the fixed BLAKE2s compression netlist, on
the same family template as [`binary-jolt-sha256-gkr`](../binary-jolt-sha256-gkr/),
with a test that the circuit accepts honest compression values against the RFC 7693
reference, and the layered GKR reduction the generalized shared crate provides; the
family parameterization that carries the netlist past BLAKE2s to BLAKE3's chunk
compression (`blake3`, `specs/blake3-chunk-family.md`); the depth-1 carry-hint
variant of the carry-hint zerocheck (`specs/carry-hint-zerocheck.md`); and the
chained multi-block ABI (`specs/multi-block-port-calls.md`).

## The fixed netlist

The record commits the four sums of every G call (80 calls, 320 words, 10,240
advice bits — the book's own figure), the chaining value, block, counter and
final-block flag are read from the boundary, and the eight outputs are checked
against the feedforward. Every modular sum is checked by carry relations instead
of computed, through the family-generic `builder` of the shared crate:

- a two-addend sum `s = x + y mod 2^32` is checked by the linear carry vector
  `c_i = s_i ⊕ x_i ⊕ y_i` with `c_0 = 0` and `(s_i ⊕ y_i)(s_i ⊕ x_i) = c_i ⊕ c_{i+1}`,
  one AND per bit;
- a three-addend sum (the two `a + b + m` of each G call) is one carry-save adder
  and one two-addend check, 62 ANDs per sum.

Each G call's rotations and XORs stay linear in the committed sums, so every form a
check reads is linear in the boundary: **the circuit has depth 2 with 14,880 ANDs**
(186 per G call), the book's own "about 15,400" being its untrimmed estimate. The
boundary holds 355 words — 8 chaining, 16 block, 2 counter, 1 flag, 320 advice, 8
output — which zero-pads to the **512-word boundary table**; the generalization of
the SHA-256 sumcheck past its 256-word table, owed in that crate's README and its
spec, is what carries it. `blake2s::netlist()` builds it; the tests pin the counts,
accept honest compressions against the RFC 7693 reference and the `blake2` crate,
and reject tampered advice.

## The family parameterization

`blake2s::Family` is the G machinery parameterized: the round count, the IV,
the message permutation taken round-robin, the boundary words folded into the
working state's second half with their fold modes, and the feedforward's
shape. BLAKE2s folds its counter halves and final-block flag into the IV by
XOR and XORs the chaining value out of the feedforward; BLAKE3's chunk
compression (`blake3::CHUNK`) replaces four IV words with the counter halves,
block length and flags and leaves the chaining value out. `compress_family`,
`netlist_family` and their hinted twins are the family-generic core; BLAKE2b
(64-bit words) is later work on a wider template.

The BLAKE3 chunk record: 56 G calls, 224 advice words (7,168 advice bits, the
book's own BLAKE3 row), a 260-word boundary inside the 512-word table, depth 2
with 10,416 ANDs. The single-chunk digest (messages up to 1,024 bytes: the
chunk's blocks, `CHUNK_START` on the first, `CHUNK_END | ROOT` and the valid
byte count on the last) matches the `blake3` reference crate, pinned by
tests. The tree above one chunk — parent nodes and extended output — is the
module's recorded future work.

## The carry-hint variant

`blake2s::netlist_family_carry_hint` builds the depth-1 netlist: the record
additionally commits two partial sums per G call — `t1 = v[a] + v[b]` and
`t3 = s1 + b1`, the prefixes of the two three-addend sums — so every checked
sum is a two-addend check between boundary words and no gate reads a wire.
BLAKE2s' boundary grows from 355 to 515 words (the 512-word table doubles to
1,024) and BLAKE3's from 260 to 372, still inside the 512-word table; the AND
counts are unchanged (14,880 and 10,416). The `prove_carry_hint` and
`verify_carry_hint` entry points ride the same family-generic reduction under
their own domain labels; the report's carry-hint sections record the measured
trade. The Lean side needs no new composition: the shared
`partialSum_threeAddend` turns the chained two-addend checks into the same
word equations `blake2s_composition_sound` covers.

## The chained multi-block ABI

`chain::ChainInput` is the multi-block call's guest shape — the initial
chaining value, the blocks, the first and final counters, the final-block
flag — and `witness::generate_honest_chain` lays its `K` rows with the link
`cv^{j+1} = out^j`: only the first chaining value is read from RAM and only
the last output written back, the interior ones riding consecutive rows of
the committed table under the same 512-word-per-row bound. The tests pin the
link and the chained digest against the `blake2` reference; the port-reduction
integration follows the BLAKE2s family spec.

## The reduction

`prove` reduces "the committed boundary follows the BLAKE2s compression" to one
opening on the boundary table `Q(instance, word, bit)` through the shared crate's
family-generic `sumcheck::prove_netlist` and `verify_netlist`, under this crate's
own domain label `binary-jolt-blake2s-gkr-v1`. The 355-word boundary pads to the
512-word table — fourteen word coordinates, against SHA-256's thirteen — and the
witness `bit_table` provides the padded `Q` the caller authenticates the opening
against. The round computation, the RMFE-packed AND kernel riding the zeroth round
of every layer's sumcheck, and the boundary bit trick are all the shared crate's,
with the measurements its report records
(`docs/reports/sha256-netlist-throughput.md`).

## Soundness argument

An assignment passing every check equals the honest compression: the carry
relations make each checked vector the true carry vector by induction from `c_0 =
0`, so each committed sum word equals its sum of addends; the four sums of each G
call then force the true G by induction on the G calls of a round and on the ten
rounds — each G reads its `v` words as committed sums or rotations of them, and
the initialization mixes only the boundary; the feedforward checks fix the outputs.
The Lean development proves this argument: the shared carry and carry-save bridges
of the SHA-256 crate (`carryChain_twoAddend`, `carrySave_threeAddend`) and
`gUpdate_eq` with `blake2s_composition_sound`
(`BinaryJoltQed/Piop/Blake2s/Proofs/Soundness.lean`, the per-G-call congruence and
the eighty-call induction against the honest reference of `Defs/Compress.lean`) are
proved; the shared gate-level form-evaluation bridges
(`BinaryJoltQed/Piop/Sha256/Proofs/Bridge.lean`) are the remaining obligations
`owed-proofs.txt` records.

## Checks

```sh
cargo nextest run --locked -p binary-jolt-blake2s-gkr
cargo clippy --locked -p binary-jolt-blake2s-gkr --all-targets
cargo run --profile build-fast -p binary-jolt-blake2s-gkr \
  --example throughput -- --json=throughput.json
```

No PCS is supplied and no Fiat–Shamir analysis is claimed; the challenger contract
is the caller's, as in the Keccak GKR crate. The integration of the BLAKE2s family
into the Keccak port-call ABI changes proof and key bytes and starts as a spec:
`specs/blake2s-port-calls.md`.
