/-
The QUASI share's chain model and its word-binding theorem, the paper's Section 3 argument
("a forgery requires either moving backward along a hash chain or finding an alternative chain
reaching the same endpoint") made exact: under the no-cycle assumption on the chain step — the
hash-chain preimage and second-preimage resistance the paper's unforgeability rests on — a
qShare's verification under one verification key pins the signed bytes exactly.

The model is core Lean only: values are naturals, the chain step an opaque function, the walk
its iterate. The WOTS shape the guests verify (`quasi/qots.rs`) is the instance: `d` value
chains of 255 and, for `d ≥ 2`, the checksum chain of `d · 255`; for `d = 1` the complementary
pair. Every theorem here carries over to the instance by reading `walk` as the Keccak chain
`H^n` and the no-cycle assumption as the hash assumption.
-/

namespace BinaryJoltQed.PqSig.Quasi

section Chain

/-- The chain step, an opaque hash. -/
variable (h : Nat → Nat)

/-- `walk h n x`: `n` steps of `h` from `x`, the hash chain. -/
def walk : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => walk h n (h x)

@[simp] theorem walk_succ (n x : Nat) : walk h (n + 1) x = walk h n (h x) := rfl

/-- One step commutes with the walk, on either side. -/
theorem h_walk (b x : Nat) : h (walk h b x) = walk h b (h x) := by
  induction b generalizing x with
  | zero => rfl
  | succ k ih => rw [walk_succ, walk_succ, walk_succ, ih (h x)]

/-- Walking `n` steps after `b` steps is walking `n + b` steps. -/
theorem walk_comp (n b x : Nat) : walk h n (walk h b x) = walk h (n + b) x := by
  induction n generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [walk_succ, walk_succ, h_walk, ih (h x), Nat.add_succ]

variable (no_cycle : ∀ y k, 0 < k → walk h k y ≠ y)

/-- The walk's steps are pinned: two walks of one start reaching one point walked equally far. -/
theorem walk_inj_steps : ∀ m n x, walk h m x = walk h n x → m = n := by
  intro m n x heq
  rcases Nat.le_total n m with hle | hle
  · -- `m = n + k`: the chain from `x` repeats a cycle of length `k`.
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
    subst hk
    have moved : walk h (n + k) x = walk h k (walk h n x) := by rw [walk_comp]
    rw [heq] at moved
    rcases Nat.eq_zero_or_pos k with k0 | kpos
    · omega
    · exact absurd moved (no_cycle _ k kpos)
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
    subst hk
    have moved : walk h (k + n) x = walk h k (walk h n x) := by rw [walk_comp]; omega
    rw [heq] at moved
    rcases Nat.eq_zero_or_pos k with k0 | kpos
    · omega
    · exact absurd moved (no_cycle _ k kpos)

end Chain

section Wots

variable (h : Nat → Nat) (no_cycle : ∀ y k, 0 < k → walk h k y ≠ y)

/-- The WOTS word-binding theorem, the value chains' half: a signature built for the word `v`
verifies under the claimed word `v'` only when the words agree, chain by chain. The signature
chain `j` is `walk v j (sk j)`, the verification walk `255 − v' j`, and the public key the
chain's end `walk 255 (sk j)`. -/
theorem wots_pins_the_word {d : Nat} (sk : Fin d → Nat) (v v' : Fin d → Nat)
    (hv : ∀ j, v j ≤ 255) (hv' : ∀ j, v' j ≤ 255)
    (h : ∀ j, walk h (255 - v' j) (walk h (v j) (sk j)) = walk h 255 (sk j)) : v = v' := by
  funext j
  have split := walk_comp h (255 - v' j) (v j) (sk j)
  rw [← split] at h
  have steps := walk_inj_steps h no_cycle (255 - v' j) (255 + v j) (sk j) h
  have pinned : (255 - v' j) + v j = 255 := by omega [steps, hv j, hv' j]
  omega

/-- The complementary pair at one byte (`d = 1`): the signature is `walk v sk₀, walk (255 − v)
sk₁`, the verification walks `255 − v'` on the first chain and `v'` on the second. Both chains
pin the byte. -/
theorem qots_pins_the_byte (sk₀ sk₁ : Nat) (v v' : Nat)
    (hv : v ≤ 255) (hv' : v' ≤ 255)
    (h₀ : walk h (255 - v') (walk h v sk₀) = walk h 255 sk₀)
    (h₁ : walk h v' (walk h (255 - v) sk₁) = walk h 255 sk₁) : v = v' := by
  have split₀ := walk_comp h (255 - v') v sk₀
  rw [← split₀] at h₀
  have steps₀ := walk_inj_steps h no_cycle (255 - v') (255 + v) sk₀ h₀
  have split₁ := walk_comp h v' (255 - v) sk₁
  rw [← split₁] at h₁
  have steps₁ := walk_inj_steps h no_cycle v' (255 - v + 255) sk₁ h₁
  omega [hv, hv', steps₀, steps₁]

/-- The checksum chain's half: it pins the byte sum. The signature's checksum chain is
`walk (d · 255 − Σv) (sk_d)` and the verification walk `Σv'`, the public key the chain's end
`walk (d · 255) (sk_d)`. -/
theorem wots_pins_the_checksum (d : Nat) (sk_d : Nat) (sum sum' : Nat)
    (hsum : sum ≤ d * 255) (hsum' : sum' ≤ d * 255)
    (h : walk h sum' (walk h (d * 255 - sum) sk_d) = walk h (d * 255) sk_d) : sum = sum' := by
  have split := walk_comp h sum' (d * 255 - sum) sk_d
  rw [← split] at h
  have steps := walk_inj_steps h no_cycle sum' (d * 255 - sum + d * 255) sk_d h
  omega [steps, hsum, hsum']

end Wots

end BinaryJoltQed.PqSig.Quasi
