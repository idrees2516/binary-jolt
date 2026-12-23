# BLAKE2s compression netlist over GF(2^128)

This crate holds the next items the book's precompile design owes
(`docs/book/src/future/precompiles.md`): the fixed BLAKE2s compression netlist, on
the same family template as [`binary-jolt-sha256-gkr`](../binary-jolt-sha256-gkr/),
with a test that the circuit accepts honest compression values against the RFC 7693
reference, and the layered GKR reduction the generalized shared crate provides; the
family parameterization that carries the netlist past BLAKE2s to BLAKE3's chunk
compression (`blake3`, `specs/blake3-chunk-family.md`) and past u32 words to
BLAKE2b and EIP-152's BLAKE2F (`wide`, `specs/blake2b-port-calls.md`); the depth-1
carry-hint variant of the carry-hint zerocheck (`specs/carry-hint-zerocheck.md`);
and the chained multi-block ABI (`specs/multi-block-port-calls.md`).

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
`netlist_family` and their hinted twins are the family-generic core.

The BLAKE3 chunk record: 56 G calls, 224 advice words (7,168 advice bits, the
book's own BLAKE3 row), a 260-word boundary inside the 512-word table, depth 2
with 10,416 ANDs. The single-chunk digest (messages up to 1,024 bytes: the
chunk's blocks, `CHUNK_START` on the first, `CHUNK_END | ROOT` and the valid
byte count on the last) matches the `blake3` reference crate, pinned by
tests. The tree above one chunk — parent nodes and extended output — is the
module's recorded future work.

## The u64 arm: BLAKE2b and EIP-152's BLAKE2F

`wide::WideFamily` is the same G machinery over u64 words — twelve rounds, the
SHA-512 IV, the same ten-row sigma round-robin, the counter's halves and
final-block flag XOR-folded into `v[12..15]`, rotations 32/24/16/63 — and one
parameter set serves both BLAKE2b and EIP-152's BLAKE2F exactly: the precompile's
`f` byte is the final-block flag `f0`, the last-node flag `f1` is not an EIP-152
input and stays zero, and both feedforwards are `h'_i = cv_i ⊕ v_i ⊕ v_{i+8}`
(`specs/blake2b-port-calls.md`).

The boundary rides the shared reduction's 32-bit table unchanged through the
**paired-word relabeling**: a u64 word occupies two consecutive table words,
its low half at `2w` and its high half at `2w + 1`, so the forms, the witness
rows and the opening's word coordinates all address 32-bit table words and the
relabeled netlist is cost-exact — the record's 419 u64 words are 838 table
words padding to the 1,024-word table, 32,768 boundary bits, fifteen word
coordinates, the count a true 512-word u64 table would carry.

The record commits the four sums of every G call (96 calls, 384 u64 words,
24,576 advice bits); every sum is checked by carry relations over 64-bit words
through the module's wide-word builder, the u64 twin of the shared crate's:
378 ANDs per G call — 36,288 at depth 2. The carry-hint variant commits
`t1 = v[a] + v[b]` and `t3 = s1 + b1` per G call (611 u64 words, 1,222 table
words padding to 2,048) and checks all six adds per call as two-addend sums:
depth 1, the same 36,288 ANDs. The EIP-152 213-byte ABI decodes
(`blake2f_calldata`) with the EIP's own vectors pinned — rounds 0, 1, 12 with
both flag values and the malformed-input errors — and the BLAKE2b-512 digest
matches the `blake2` reference; the 24-round variant builds through
`WideFamily::blake2f(24)`. The one-cycle port call spans 35 u64 words with the
1,187-cycle software baseline it replaces; the chained ABI covers whole
messages over 128-byte blocks. `wide_layout`'s planes lay the u64 rows out for
the device — the boundary plane padding in u64 words, the column planes
contiguous and power-of-two-strided, the paired boundary and the u64 rows the
same witness pinned exact by tests. The measurements, and the u64 half of the
BitZ-versus-carry-hint comparison this arm feeds, are
`docs/reports/bitz-vs-carry-hints.md`.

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
The wide family carries the same argument over u64 words: the same carry induction
at sixty-four bits, the twelve rounds of the same G, and the paired-word boundary
whose forms are the u64 word's bits in two halves — `wide`'s doc and
`docs/reports/bitz-vs-carry-hints.md` record the geometry. The Lean development
proves the u32 side: the shared carry and carry-save bridges
of the SHA-256 crate (`carryChain_twoAddend`, `carrySave_threeAddend`) and
`gUpdate_eq` with `blake2s_composition_sound`
(`BinaryJoltQed/Piop/Blake2s/Proofs/Soundness.lean`, the per-G-call congruence and
the eighty-call induction against the honest reference of `Defs/Compress.lean`) are
proved, with the three Fin transport lemmas of
`BinaryJoltQed/Piop/Sha256/Proofs/Bridge/` closing the word-level gap. The u64
mirror — the wide compression's composition over u64 words, the sixty-four-bit
transports and the paired-word value lemma — is what `owed-proofs.txt` records.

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
