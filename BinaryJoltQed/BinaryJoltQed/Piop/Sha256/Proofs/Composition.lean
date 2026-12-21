import BinaryJoltQed.Piop.Sha256.Defs.Compress
import BinaryJoltQed.Piop.Sha256.Proofs.Soundness

/-!
# The composition of the checked SHA-256 compression

This module proves the composition the README of
`crates/binary-jolt-sha256-gkr` owes: word sequences satisfying the netlist's
checked equations are the honest compression. The hypotheses are the
word-level equations the netlist's checks yield — the carry relations of
`carryChain_twoAddend` and `carrySave_threeAddend` turn each checked sum into a
total-mod word equation, and the linear forms (the σ and Σ rotations, the Ch
and Maj combinations, the register lookbacks) read the committed words — and
the conclusion is the honest compression of `Defs/Compress.lean`.

The proof follows the README's own order: the schedule words satisfy the
expansion, so `W` is the true schedule (`sched_honestW`); the round words
then satisfy the true recurrence, so the register state built from the
committed sequences is the honest state at every round entry
(`stateFrom_honestState`); and the feedforward checks fix the outputs
(`sha256_composition_sound`).

The gate-level bridge — that the netlist's affine forms evaluate to these
word functions on the committed bits, `bitValue` of the XOR and rotation forms
— is the remaining obligation this development records in `owed-proofs.txt`.

## Main statements

* `sha256_composition_sound`: word sequences satisfying the netlist's checked
  equations yield the honest compression's outputs.
-/

namespace BinaryJoltQed.Piop.Sha256

/-- The register state at round entry `s` built from the committed sequences:
`A i = a_{i - 3}` and `E i = e_{i - 3}`, so the eight fields read `a_s` down
to `a_{s - 3}` and `e_s` down to `e_{s - 3}`. -/
def stateFrom (A E : Nat → Nat) (s : Nat) : State :=
  ⟨A (s + 3), A (s + 2), A (s + 1), A (s), E (s + 3), E (s + 2), E (s + 1), E (s)⟩

/-- Two states with equal fields are equal. -/
private theorem state_ext {x y : State} (ha : x.a = y.a) (hb : x.b = y.b)
    (hc : x.c = y.c) (hd : x.d = y.d) (he : x.e = y.e) (hf : x.f = y.f)
    (hg : x.g = y.g) (hh : x.h = y.h) : x = y := by
  show State.mk x.a x.b x.c x.d x.e x.f x.g x.h
      = State.mk y.a y.b y.c y.d y.e y.f y.g y.h
  rw [ha, hb, hc, hd, he, hf, hg, hh]

/-- The schedule words below sixty-four are the honest schedule. -/
private theorem sched_honestW (block W : Nat → Nat)
    (hW : ∀ i, i < 16 → W i = block i)
    (hsched : ∀ i, 16 ≤ i → i < 64 →
      W i = (sigma1 (W (i - 2)) + W (i - 7) + sigma0 (W (i - 15)) + W (i - 16)) % M32) :
    ∀ i, i ≤ 64 → ∀ j, j < i → W j = honestW block j := by
  intro i
  induction i with
  | zero => intro _ j hj; omega
  | succ i ih =>
    intro _ j hj
    by_cases hj16 : j < 16
    · rw [hW j hj16, honestW_lt16 block j hj16]
    · have hj64 : j < 64 := by omega
      have e1 : W j = (sigma1 (W (j - 2)) + W (j - 7)
        + sigma0 (W (j - 15)) + W (j - 16)) % M32 := hsched j (by omega) hj64
      have e2 : honestW block j = (sigma1 (honestW block (j - 2)) + honestW block (j - 7)
        + sigma0 (honestW block (j - 15)) + honestW block (j - 16)) % M32 :=
        honestW_ge16 block j (by omega)
      rw [e1, e2, ih (by omega) (j - 2) (by omega), ih (by omega) (j - 7) (by omega),
        ih (by omega) (j - 15) (by omega), ih (by omega) (j - 16) (by omega)]

/-- The state built from the committed sequences is the honest state at every
round entry, given the round equations. -/
private theorem stateFrom_honestState (k cv block W A E : Nat → Nat)
    (hA : ∀ i, i < 4 → A i = cv (3 - i)) (hE : ∀ i, i < 4 → E i = cv (7 - i))
    (hW : ∀ j, j < 64 → W j = honestW block j)
    (hA_round : ∀ s, 1 ≤ s → s ≤ 64 →
      A (s + 3) = (E (s - 1) + bigSigma1 (E (s + 2)) + ch (E (s + 2)) (E (s + 1)) (E (s))
        + k (s - 1) + W (s - 1) + bigSigma0 (A (s + 2)) + maj (A (s + 2)) (A (s + 1))
        (A (s))) % M32)
    (hE_round : ∀ s, 1 ≤ s → s ≤ 64 →
      E (s + 3) = (A (s - 1) + E (s - 1) + bigSigma1 (E (s + 2))
        + ch (E (s + 2)) (E (s + 1)) (E (s)) + k (s - 1) + W (s - 1)) % M32) :
    ∀ s, s ≤ 64 → stateFrom A E s = honestState k (honestW block) cv s := by
  intro s
  induction s with
  | zero =>
    intro _
    apply state_ext
    · show A 3 = cv 0
      rw [hA 3 (by omega)]
    · show A 2 = cv 1
      rw [hA 2 (by omega)]
    · show A 1 = cv 2
      rw [hA 1 (by omega)]
    · show A 0 = cv 3
      rw [hA 0 (by omega)]
    · show E 3 = cv 4
      rw [hE 3 (by omega)]
    · show E 2 = cv 5
      rw [hE 2 (by omega)]
    · show E 1 = cv 6
      rw [hE 1 (by omega)]
    · show E 0 = cv 7
      rw [hE 0 (by omega)]
  | succ s ih =>
    intro _
    have ihs : stateFrom A E s = honestState k (honestW block) cv s := ih (by omega)
    have hstep : stateFrom A E (s + 1) = roundStep (stateFrom A E s) (k s) (W s) := by
      apply state_ext
      · show A (s + 4) = (roundStep (stateFrom A E s) (k s) (W s)).a
        have hA' : A (s + 4) = (E s + bigSigma1 (E (s + 3)) + ch (E (s + 3)) (E (s + 2))
          (E (s + 1)) + k s + W s + bigSigma0 (A (s + 3)) + maj (A (s + 3)) (A (s + 2))
          (A (s + 1))) % M32 := hA_round (s + 1) (by omega) (by omega)
        rw [hA']
        rfl
      · rfl
      · rfl
      · rfl
      · show E (s + 4) = (roundStep (stateFrom A E s) (k s) (W s)).e
        have hE' : E (s + 4) = (A s + E s + bigSigma1 (E (s + 3))
          + ch (E (s + 3)) (E (s + 2)) (E (s + 1)) + k s + W s) % M32 :=
          hE_round (s + 1) (by omega) (by omega)
        rw [hE']
        rfl
      · rfl
      · rfl
      · rfl
    rw [hstep, hW s (by omega), ihs]
    rfl

/-- The word-level composition of the checked SHA-256 compression: the
committed sequences — the boundary `cv` and `block`, the schedule `W` with its
first sixteen words the block, the register sequences `A` and `E` with `A i`
reading `a_{i - 3}` and `E i` reading `e_{i - 3}` so the entries below four
are the chaining value — satisfying the netlist's checked equations (the
schedule expansion, the two round equations, the feedforward) yield the honest
compression's outputs. -/
theorem sha256_composition_sound (k cv block W A E OUT : Nat → Nat)
    (hA : ∀ i, i < 4 → A i = cv (3 - i)) (hE : ∀ i, i < 4 → E i = cv (7 - i))
    (hW : ∀ i, i < 16 → W i = block i)
    (hsched : ∀ i, 16 ≤ i → i < 64 →
      W i = (sigma1 (W (i - 2)) + W (i - 7) + sigma0 (W (i - 15)) + W (i - 16)) % M32)
    (hA_round : ∀ s, 1 ≤ s → s ≤ 64 →
      A (s + 3) = (E (s - 1) + bigSigma1 (E (s + 2)) + ch (E (s + 2)) (E (s + 1)) (E (s))
        + k (s - 1) + W (s - 1) + bigSigma0 (A (s + 2)) + maj (A (s + 2)) (A (s + 1))
        (A (s))) % M32)
    (hE_round : ∀ s, 1 ≤ s → s ≤ 64 →
      E (s + 3) = (A (s - 1) + E (s - 1) + bigSigma1 (E (s + 2))
        + ch (E (s + 2)) (E (s + 1)) (E (s)) + k (s - 1) + W (s - 1)) % M32)
    (hfeed : ∀ j, j < 8 →
      OUT j = (cv j + stateField (stateFrom A E 64) j) % M32) :
    ∀ j, j < 8 → OUT j = compressWith k cv block j := by
  intro j hj
  have hWs : ∀ i, i < 64 → W i = honestW block i :=
    sched_honestW block W hW hsched 64 (by omega)
  have st64 : stateFrom A E 64 = honestState k (honestW block) cv 64 :=
    stateFrom_honestState k cv block W A E hA hE hWs hA_round hE_round 64 (by omega)
  rw [hfeed j hj, st64]
  rfl

end BinaryJoltQed.Piop.Sha256
