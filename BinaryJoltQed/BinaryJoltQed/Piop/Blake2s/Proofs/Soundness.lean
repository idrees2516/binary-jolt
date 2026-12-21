import BinaryJoltQed.Piop.Blake2s.Defs.Compress

/-!
# The composition of the checked BLAKE2s compression

This module proves the composition the README of
`crates/binary-jolt-blake2s-gkr` owes: a working state evolving through
eighty G calls whose four sums satisfy the netlist's checked equations is
the honest compression. The hypotheses are the word-level equations the
netlist's checks yield — the carry relations of `carryChain_twoAddend` and
`carrySave_threeAddend` turn each checked sum into a total-mod word equation
(`h1` through `h4`), and the state's slot updates are the netlist's dataflow
(`hstep`) — and the conclusion is the honest compression of `Defs/Compress.lean`.

The proof is the README's own induction on the G calls: the per-call lemma
`gUpdate_eq` matches the committed sums against the computed ones argument by
argument, so the committed state equals the honest state after every call
(`states_agree`), and the feedforward checks fix the outputs
(`blake2s_composition_sound`).

The gate-level bridge — that the netlist's affine forms evaluate to these
word functions on the committed bits, `bitValue` of the XOR and rotation forms
— is the remaining obligation this development records in `owed-proofs.txt`,
the same one the SHA-256 composition records.

The carry-hint netlists (`specs/carry-hint-zerocheck.md`) need no separate
composition: their checks yield the same word equations `h1` through `h4`,
the three-addend ones through the shared `partialSum_threeAddend`
(`BinaryJoltQed/Piop/Sha256/Proofs/Soundness.lean`), so this module's
`blake2s_composition_sound` covers them verbatim.

## Main statements

* `gUpdate_eq`: the four sums' equations force one G call.
* `blake2s_composition_sound`: the sums and the feedforward force the honest
  compression's outputs.
-/

namespace BinaryJoltQed.Piop.Blake2s

open BinaryJoltQed.Piop.Sha256 (M32 xor32)

/-- One G call: the four sums' equations force the update they parameterize to
be the honest G. -/
theorem gUpdate_eq (v : Nat → Nat) (a b c d x y s1 s2 s3 s4 : Nat)
    (e1 : s1 = s1v v a b x)
    (e2 : s2 = s2v v c (d1v v d (s1v v a b x)))
    (e3 : s3 = s3v (s1v v a b x) (b1v v b (s2v v c (d1v v d (s1v v a b x)))) y)
    (e4 : s4 = s4v (s2v v c (d1v v d (s1v v a b x)))
      (d2v (d1v v d (s1v v a b x))
        (s3v (s1v v a b x) (b1v v b (s2v v c (d1v v d (s1v v a b x)))) y))) :
    gUpdate v a b c d s1 s2 s3 s4 = gCall v a b c d x y := by
  rw [e1, e2, e3, e4]
  rfl

/-- The state the four sums build is the honest state after every G call. -/
private theorem states_agree (pa pb pc pd px py S1 S2 S3 S4 : Nat → Nat)
    (V : Nat → Nat → Nat) (st0 : Nat → Nat)
    (hinit : V 0 = st0)
    (hstep : ∀ i, i < 80 →
      V (i + 1) = gUpdate (V i) (pa i) (pb i) (pc i) (pd i) (S1 i) (S2 i) (S3 i) (S4 i))
    (h1 : ∀ i, i < 80 → S1 i = s1v (V i) (pa i) (pb i) (px i))
    (h2 : ∀ i, i < 80 →
      S2 i = s2v (V i) (pc i) (d1v (V i) (pd i) (S1 i)))
    (h3 : ∀ i, i < 80 →
      S3 i = s3v (S1 i) (b1v (V i) (pb i) (S2 i)) (py i))
    (h4 : ∀ i, i < 80 →
      S4 i = s4v (S2 i) (d2v (d1v (V i) (pd i) (S1 i)) (S3 i))) :
    ∀ i, i ≤ 80 → V i = honestState pa pb pc pd px py st0 i := by
  intro i
  induction i with
  | zero =>
    intro _
    rw [hinit]
    rfl
  | succ i ih =>
    intro _
    have iheq : V i = honestState pa pb pc pd px py st0 i := ih (by omega)
    have e1 : S1 i = s1v (V i) (pa i) (pb i) (px i) := h1 i (by omega)
    have e2 : S2 i = s2v (V i) (pc i) (d1v (V i) (pd i) (s1v (V i) (pa i) (pb i) (px i))) := by
      rw [h2 i (by omega), e1]
    have e3 : S3 i = s3v (s1v (V i) (pa i) (pb i) (px i))
      (b1v (V i) (pb i) (s2v (V i) (pc i) (d1v (V i) (pd i) (s1v (V i) (pa i) (pb i) (px i)))))
      (py i) := by
      rw [h3 i (by omega), e1, e2]
    have e4 : S4 i = s4v (s2v (V i) (pc i) (d1v (V i) (pd i) (s1v (V i) (pa i) (pb i) (px i))))
      (d2v (d1v (V i) (pd i) (s1v (V i) (pa i) (pb i) (px i)))
        (s3v (s1v (V i) (pa i) (pb i) (px i))
          (b1v (V i) (pb i) (s2v (V i) (pc i) (d1v (V i) (pd i) (s1v (V i) (pa i) (pb i) (px i)))))
          (py i))) := by
      rw [h4 i (by omega), e1, e2, e3]
    rw [hstep i (by omega), gUpdate_eq (V i) (pa i) (pb i) (pc i) (pd i) (px i) (py i)
      (S1 i) (S2 i) (S3 i) (S4 i) e1 e2 e3 e4, iheq]
    rfl

/-- The word-level composition of the checked BLAKE2s compression: a working
state over sixteen slots — initialized from the boundary (the chaining value,
the counter, the final-block flag through `initState`), evolving through
eighty G calls whose four sums satisfy the netlist's checked equations, the
last two message words of each call entering through the parameter functions —
with the feedforward checks on the outputs, is the honest compression. -/
theorem blake2s_composition_sound (cv : Nat → Nat) (t : Nat) (last : Bool)
    (pa pb pc pd px py S1 S2 S3 S4 OUT : Nat → Nat)
    (V : Nat → Nat → Nat)
    (hinit : V 0 = initState cv t last)
    (hstep : ∀ i, i < 80 →
      V (i + 1) = gUpdate (V i) (pa i) (pb i) (pc i) (pd i) (S1 i) (S2 i) (S3 i) (S4 i))
    (h1 : ∀ i, i < 80 → S1 i = s1v (V i) (pa i) (pb i) (px i))
    (h2 : ∀ i, i < 80 → S2 i = s2v (V i) (pc i) (d1v (V i) (pd i) (S1 i)))
    (h3 : ∀ i, i < 80 → S3 i = s3v (S1 i) (b1v (V i) (pb i) (S2 i)) (py i))
    (h4 : ∀ i, i < 80 → S4 i = s4v (S2 i) (d2v (d1v (V i) (pd i) (S1 i)) (S3 i)))
    (hfeed : ∀ j, j < 8 →
      OUT j = xor32 (xor32 (cv j) (V 80 j)) (V 80 (j + 8))) :
    ∀ j, j < 8 → OUT j = compressWith pa pb pc pd px py cv t last j := by
  intro j hj
  have agree : V 80 = honestState pa pb pc pd px py (initState cv t last) 80 :=
    states_agree pa pb pc pd px py S1 S2 S3 S4 V (initState cv t last) hinit hstep h1 h2 h3 h4
      80 (by omega)
  rw [hfeed j hj, agree]
  rfl

end BinaryJoltQed.Piop.Blake2s
