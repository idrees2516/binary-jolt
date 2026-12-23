import BinaryJoltQed.Piop.Sha256.Defs.Word

/-!
# The honest BLAKE2s compression at word level

This module ports the honest reference of
`crates/binary-jolt-blake2s-gkr/src/blake2s.rs` to Lean: the initialization
that mixes the chaining value, the BLAKE2s constants, the counter and the
final-block flag into sixteen working words, the G mixing function recording
its four sums, the ten rounds of eight G calls over the working state, and the
feedforward. Every modular sum is a total mod, the form the netlist's
carry-checked sums yield through `carryChain_twoAddend` and
`carrySave_threeAddend`.

The G call is split into the shared update [`gUpdate`], which takes the four
sums as arguments, and [`gCall`], which computes them from the state and the
two message words: the composition proof of
`BinaryJoltQed/Piop/Blake2s/Proofs/Soundness.lean` matches the committed sums
against the computed ones argument by argument. The per-round v-index
quadruples and the message-word permutation enter as parameter functions, so
the proof never inspects them; the RFC 7693 tables are supplied as data at the
end of the module.

## Main definitions

* `initState`: the working state's initialization.
* `s1v`, `d1v`, `s2v`, `b1v`, `s3v`, `d2v`, `s4v`, `b2v`: the G call's sums
  and rotations at word level.
* `gUpdate`, `gCall`: the G mixing function over the working state.
* `honestState`: the working state after each G call.
* `compressWith`: the honest compression under parameter functions.
* `G_INDICES`, `SIGMA`, `compress`: the RFC 7693 data and the compression.
-/

namespace BinaryJoltQed.Piop.Blake2s

open BinaryJoltQed.Piop.Sha256 (xor32 not32 rotr32 M32)

/-- The BLAKE2s initialization vector, RFC 7693 (the SHA-256 IV). -/
def IV : Nat → Nat
  | 0 => 1779033703
  | 1 => 3144134277
  | 2 => 1013904242
  | 3 => 2773480762
  | 4 => 1359893119
  | 5 => 2600822924
  | 6 => 528734635
  | _ => 1541459225

/-- The working state's initialization: the chaining value below eight, the
IV above, the counter's halves folded into slots twelve and thirteen, and the
final-block flag (the complement of the IV word) into slot fourteen. -/
def initState (cv : Nat → Nat) (t : Nat) (last : Bool) : Nat → Nat :=
  fun i =>
    if i < 8 then cv i
    else if i = 12 then xor32 (IV 4) (t % M32)
    else if i = 13 then xor32 (IV 5) ((t / M32) % M32)
    else if i = 14 then if last then not32 (IV 6) else IV 6
    else IV (i - 8)

/-- The G call's first sum: `v[a] + v[b] + x` modulo the word. -/
def s1v (v : Nat → Nat) (a b x : Nat) : Nat := (v a + v b + x) % M32

/-- The G call's first rotation: `v[d] ⊕ s1` rotated right by sixteen. -/
def d1v (v : Nat → Nat) (d s1 : Nat) : Nat := rotr32 16 (xor32 (v d) s1)

/-- The G call's second sum: `v[c] + d1` modulo the word. -/
def s2v (v : Nat → Nat) (c d1 : Nat) : Nat := (v c + d1) % M32

/-- The G call's second rotation: `v[b] ⊕ s2` rotated right by twelve. -/
def b1v (v : Nat → Nat) (b s2 : Nat) : Nat := rotr32 12 (xor32 (v b) s2)

/-- The G call's third sum: `s1 + b1 + y` modulo the word. -/
def s3v (s1 b1 y : Nat) : Nat := (s1 + b1 + y) % M32

/-- The G call's third rotation: `d1 ⊕ s3` rotated right by eight. -/
def d2v (d1 s3 : Nat) : Nat := rotr32 8 (xor32 d1 s3)

/-- The G call's fourth sum: `s2 + d2` modulo the word. -/
def s4v (s2 d2 : Nat) : Nat := (s2 + d2) % M32

/-- The G call's last rotation: `b1 ⊕ s4` rotated right by seven. -/
def b2v (b1 s4 : Nat) : Nat := rotr32 7 (xor32 b1 s4)

/-- The G call over the working state, given the four sums: the rotations they
fix and the four slots they write; the other twelve slots carry over. -/
def gUpdate (v : Nat → Nat) (a b c d s1 s2 s3 s4 : Nat) : Nat → Nat :=
  fun i =>
    let d1 := d1v v d s1
    let b1 := b1v v b s2
    let d2 := d2v d1 s3
    let b2 := b2v b1 s4
    if i = a then s3
    else if i = b then b2
    else if i = c then s4
    else if i = d then d2
    else v i

/-- The honest G call: the four sums computed from the state and the two
message words. -/
def gCall (v : Nat → Nat) (a b c d x y : Nat) : Nat → Nat :=
  gUpdate v a b c d
    (s1v v a b x)
    (s2v v c (d1v v d (s1v v a b x)))
    (s3v (s1v v a b x) (b1v v b (s2v v c (d1v v d (s1v v a b x)))) y)
    (s4v (s2v v c (d1v v d (s1v v a b x)))
      (d2v (d1v v d (s1v v a b x))
        (s3v (s1v v a b x) (b1v v b (s2v v c (d1v v d (s1v v a b x)))) y)))

/-- The honest working state after each of the eighty G calls. -/
def honestState (pa pb pc pd px py : Nat → Nat) (st0 : Nat → Nat) : Nat → Nat → Nat
  | 0, q => st0 q
  | i + 1, q => gCall (honestState pa pb pc pd px py st0 i) (pa i) (pb i) (pc i)
    (pd i) (px i) (py i) q

/-- The honest compression under parameter functions: eighty G calls over the
initialized state, the feedforward XOR of the chaining value and the state's
two halves. -/
def compressWith (pa pb pc pd px py : Nat → Nat) (cv : Nat → Nat) (t : Nat)
    (last : Bool) : Nat → Nat :=
  fun j =>
    xor32 (xor32 (cv j) (honestState pa pb pc pd px py (initState cv t last) 80 j))
      (honestState pa pb pc pd px py (initState cv t last) 80 (j + 8))

/-- The v-index quadruples of a round's eight G calls, RFC 7693. -/
def G_INDICES : Nat → Nat × Nat × Nat × Nat
  | 0 => (0, 4, 8, 12)
  | 1 => (1, 5, 9, 13)
  | 2 => (2, 6, 10, 14)
  | 3 => (3, 7, 11, 15)
  | 4 => (0, 5, 10, 15)
  | 5 => (1, 6, 11, 12)
  | 6 => (2, 7, 8, 13)
  | _ => (3, 4, 9, 14)

/-- The message-word permutation of each round, RFC 7693, as a lookup. -/
def SIGMA : Nat → Nat → Nat
  | r, j =>
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15,
     14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3,
     11, 8, 12, 0, 5, 2, 15, 13, 10, 14, 3, 6, 7, 1, 9, 4,
     7, 9, 3, 1, 13, 12, 11, 14, 2, 6, 5, 10, 4, 0, 15, 8,
     9, 0, 5, 7, 2, 4, 10, 15, 14, 1, 11, 12, 6, 8, 3, 13,
     2, 12, 6, 10, 0, 11, 8, 3, 4, 13, 7, 5, 15, 14, 1, 9,
     12, 5, 1, 15, 14, 13, 4, 10, 0, 7, 6, 3, 9, 2, 8, 11,
     13, 11, 7, 14, 12, 1, 3, 9, 5, 0, 15, 4, 8, 6, 2, 10,
     6, 15, 14, 9, 11, 3, 0, 8, 12, 2, 13, 7, 1, 4, 10, 5,
     10, 2, 8, 4, 7, 6, 1, 5, 15, 11, 9, 14, 3, 12, 13, 0].getD
      (r * 16 + j) 0

/-- The honest BLAKE2s compression with the RFC 7693 G schedule. -/
def compress (cv : Nat → Nat) (t : Nat) (last : Bool) : Nat → Nat :=
  compressWith
    (fun i => (G_INDICES (i % 8)).1)
    (fun i => (G_INDICES (i % 8)).2.1)
    (fun i => (G_INDICES (i % 8)).2.2.1)
    (fun i => (G_INDICES (i % 8)).2.2.2)
    (fun i => (blockAt i).1)
    (fun i => (blockAt i).2)
    cv t last
where
  /-- The two message words of G call `i`. -/
  blockAt (i : Nat) : Nat × Nat :=
    let r := i / 8
    let j := i % 8
    (SIGMA r (2 * j), SIGMA r (2 * j + 1))

end BinaryJoltQed.Piop.Blake2s
