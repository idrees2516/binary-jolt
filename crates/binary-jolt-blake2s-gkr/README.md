# BLAKE2s compression netlist over GF(2^128)

This crate holds the next item the book's precompile design owes
(`docs/book/src/future/precompiles.md`): the fixed BLAKE2s compression netlist, on
the same family template as [`binary-jolt-sha256-gkr`](../binary-jolt-sha256-gkr/),
with a test that the circuit accepts honest compression values against the RFC 7693
reference, and the layered GKR reduction the generalized shared crate provides.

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
