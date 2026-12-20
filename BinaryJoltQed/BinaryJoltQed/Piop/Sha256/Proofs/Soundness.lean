import BinaryJoltQed.Piop.Sha256.Defs.Compression

/-!
# The carry machinery's soundness

This module proves the facts the netlist's check gates rest on, the heart of the
soundness argument that an assignment passing every check equals the honest
compression:

* `carryCheck_sound`: the two-addend carry check forces the checked word to be the
  modular sum — the carry relations make the checked vector the true carry vector
  by induction from `c_0 = 0`, so the checked word equals `x + y mod 2^32`.
* `csa_sound`: one carry-save adder carries the exact identity
  `x + y + z = u + 2v` over the natural numbers, the identity the `k`-addend
  reductions chain.
* `shift_sound`: the doubled carry word carries `2v` up to the dropped top bit.
-/

namespace BinaryJoltQed.Piop.Sha256

/-- The value of a bit as a natural number. -/
def nb (v : Bool) : Nat := if v then 1 else 0

/-- The word's bit as the value of the bit. -/
theorem b_of_bool (w : Word) (i : Nat) (hi : i < 32) : b w i = nb (w ⟨i, hi⟩) := by
  unfold b nb
  simp [hi]

/-! ## The bits of one carry relation -/

theorem nb_xor (a b : Bool) : nb (xor a b) = (nb a + nb b) % 2 := by
  revert a b
  decide

theorem nb_and (a b : Bool) : nb (a && b) = nb a * nb b := by
  revert a b
  decide

/-- The parity of the three bits of the base relation is zero. -/
theorem base_parity (ss xs ys : Bool) (h : xor (xor ss xs) ys = false) :
    (nb ss + nb xs + nb ys) % 2 = 0 := by
  revert ss xs ys
  decide

/-- The parity of the next bits is the carry out of the current ones: the one AND
relation the netlist checks per bit is exactly the carry recurrence. -/
theorem step_parity (xs ys ss xs' ys' ss' : Bool)
    (h : (xor ss ys) && (xor ss xs)
        = xor (xor (xor ss xs) ys) (xor (xor ss' xs') ys')) :
    (nb ss' + nb xs' + nb ys') % 2 = (nb xs + nb ys + (nb ss + nb xs + nb ys) % 2) / 2 := by
  revert xs ys ss xs' ys' ss'
  decide

/-! ## The two-addend carry check forces the modular sum -/

/-- The checked parity vector at an index. -/
def par (s x y : Word) (i : Nat) : Nat := (b s i + b x i + b y i) % 2

theorem par_base (s x y : Word) (h : carryCheck s x y) : par s x y 0 = 0 := by
  obtain ⟨h0, _⟩ := h
  rw [par, b_of_bool s 0 (by omega), b_of_bool x 0 (by omega), b_of_bool y 0 (by omega)]
  exact base_parity (s ⟨0, by omega⟩) (x ⟨0, by omega⟩) (y ⟨0, by omega⟩) h0

theorem par_step (s x y : Word) (h : carryCheck s x y) (i : Nat) (hi : i + 1 < 32) :
    par s x y (i + 1) = (b x i + b y i + par s x y i) / 2 := by
  obtain ⟨_, hsteps⟩ := h
  have rel := hsteps i hi
  have bridge := step_parity (x ⟨i, by omega⟩) (y ⟨i, by omega⟩) (s ⟨i, by omega⟩)
    (x ⟨i + 1, by omega⟩) (y ⟨i + 1, by omega⟩) (s ⟨i + 1, by omega⟩) rel
  rw [par, par, b_of_bool s (i + 1) (by omega), b_of_bool x (i + 1) (by omega),
    b_of_bool y (i + 1) (by omega), b_of_bool s i (by omega),
    b_of_bool x i (by omega), b_of_bool y i (by omega)]
  exact bridge

/-- The true carry chain of an addition of two words. -/
def chain (x y : Word) : Nat → Nat
  | 0 => 0
  | i + 1 => (b x i + b y i + chain x y i) / 2

theorem chain_lt (x y : Word) : ∀ i, chain x y i < 2 := by
  intro i
  induction i with
  | zero => show (0:Nat) < 2; decide
  | succ i ih =>
      show (b x i + b y i + chain x y i) / 2 < 2
      have hx := b_lt x i
      have hy := b_lt y i
      omega

/-- The checked parity vector is the true carry chain, up to the word's top. -/
theorem par_chain (s x y : Word) (h : carryCheck s x y) :
    ∀ i, i ≤ 31 → par s x y i = chain x y i := by
  intro i
  induction i with
  | zero =>
      intro _
      rw [par_base s x y h]
      rfl
  | succ i ih =>
      intro h31
      rw [par_step s x y h i (by omega), chain, ih (by omega)]

/-- The bit of the checked word is the sum bit the chain produces. -/
theorem sum_bit (s x y : Word) (h : carryCheck s x y) (i : Nat) (hi : i < 32) :
    b s i = (b x i + b y i + chain x y i) % 2 := by
  have hpar := par_chain s x y h i (by omega)
  unfold par at hpar
  have hbs := b_lt s i
  have hbx := b_lt x i
  have hby := b_lt y i
  have hc := chain_lt x y i
  omega

/-- The ripple invariant: the low parts of the addends add to the checked word's
low parts plus the carried chain. -/
theorem ripple (s x y : Word) (h : carryCheck s x y) :
    ∀ i, i ≤ 32 → lowValue x i + lowValue y i = lowValue s i + 2 ^ i * chain x y i := by
  intro i
  induction i with
  | zero =>
      intro _
      simp [lowValue, chain]
  | succ i ih =>
      intro _
      have ih := ih (by omega)
      have hbit := sum_bit s x y h i (by omega)
      have hsc : chain x y i + b x i + b y i = b s i + 2 * chain x y (i + 1) := by
        show chain x y i + b x i + b y i
          = b s i + 2 * ((b x i + b y i + chain x y i) / 2)
        have hbs := b_lt s i
        have hbx := b_lt x i
        have hby := b_lt y i
        have hc := chain_lt x y i
        omega
      have hmul : 2 ^ i * chain x y i + 2 ^ i * b x i + 2 ^ i * b y i
          = 2 ^ i * b s i + 2 ^ i * 2 * chain x y (i + 1) := by
        calc 2 ^ i * chain x y i + 2 ^ i * b x i + 2 ^ i * b y i
            = 2 ^ i * (chain x y i + b x i + b y i) := by
              rw [Nat.mul_add, Nat.mul_add]
          _ = 2 ^ i * (b s i + 2 * chain x y (i + 1)) := by rw [hsc]
          _ = 2 ^ i * b s i + 2 ^ i * 2 * chain x y (i + 1) := by
              rw [Nat.mul_add, ← Nat.mul_assoc]
      rw [lowValue_succ x i, lowValue_succ y i, lowValue_succ s i]
      rw [Nat.mul_comm (b x i) (2 ^ i), Nat.mul_comm (b y i) (2 ^ i),
        Nat.mul_comm (b s i) (2 ^ i)]
      have hp : 2 ^ (i + 1) = 2 ^ i * 2 := by rw [Nat.pow_succ]
      rw [hp]
      omega

theorem lowValue_value (w : Word) : lowValue w 32 = value w := by
  have h := value_split w 32 (by omega)
  rw [highValue_top, Nat.mul_zero, Nat.zero_add] at h
  exact h.symm

/-- **The two-addend carry check forces the modular sum.** The carry relations make
the checked vector the true carry vector by induction from `c_0 = 0`, so the
checked word equals `x + y mod 2^32`. -/
theorem carryCheck_sound (s x y : Word) (h : carryCheck s x y) :
    value s = (value x + value y) % 2 ^ 32 := by
  have hrip := ripple s x y h 32 (by omega)
  rw [lowValue_value, lowValue_value, lowValue_value] at hrip
  have hc := chain_lt x y 32
  have hvs := value_lt s
  have hp32 : 2 ^ 32 = 4294967296 := by decide
  rw [hp32]
  omega

/-! ## The carry-save adder carries the exact sum -/

/-- One carry-save adder's bit identity: the three bits sum to the checked bit and
the doubled carry bit. -/
theorem csa_bit (xs ys zs : Bool) :
    nb xs + nb ys + nb zs = nb (xor (xor xs ys) zs)
      + 2 * nb (xor zs ((xor xs zs) && (xor ys zs))) := by
  revert xs ys zs
  decide

/-- The netlist's carry-save adder's two words, pointwise. -/
theorem csa_fst (x y z : Word) (j : Fin 32) :
    (csa x y z).1 j = xor (xor (x j) (y j)) (z j) := rfl

theorem csa_snd (x y z : Word) (j : Fin 32) :
    (csa x y z).2 j = xor (z j) (xor (x j) (z j) && xor (y j) (z j)) := rfl

/-- **The carry-save adder's identity.** `x + y + z = u + 2v` exactly, over the
natural numbers, with `u = x ⊕ y ⊕ z` and `v = z ⊕ (x ⊕ z)(y ⊕ z)`. -/
theorem csa_sound (x y z : Word) :
    value x + value y + value z = value (csa x y z).1 + 2 * value (csa x y z).2 := by
  have inv : ∀ i, i ≤ 32 → lowValue x i + lowValue y i + lowValue z i
      = lowValue (csa x y z).1 i + 2 * lowValue (csa x y z).2 i := by
    intro i
    induction i with
    | zero =>
        intro _
        simp [lowValue]
    | succ i ih =>
        intro _
        have ih := ih (by omega)
        have hi : i < 32 := by omega
        have hbit := csa_bit (x ⟨i, hi⟩) (y ⟨i, hi⟩) (z ⟨i, hi⟩)
        have hmul : 2 ^ i * nb (x ⟨i, hi⟩) + 2 ^ i * nb (y ⟨i, hi⟩)
              + 2 ^ i * nb (z ⟨i, hi⟩)
            = 2 ^ i * nb (xor (xor (x ⟨i, hi⟩) (y ⟨i, hi⟩)) (z ⟨i, hi⟩))
              + 2 * (2 ^ i * nb (xor (z ⟨i, hi⟩)
                (xor (x ⟨i, hi⟩) (z ⟨i, hi⟩) && xor (y ⟨i, hi⟩) (z ⟨i, hi⟩)))) := by
          calc 2 ^ i * nb (x ⟨i, hi⟩) + 2 ^ i * nb (y ⟨i, hi⟩) + 2 ^ i * nb (z ⟨i, hi⟩)
              = 2 ^ i * (nb (x ⟨i, hi⟩) + nb (y ⟨i, hi⟩) + nb (z ⟨i, hi⟩)) := by
                rw [Nat.mul_add, Nat.mul_add]
            _ = 2 ^ i * (nb (xor (xor (x ⟨i, hi⟩) (y ⟨i, hi⟩)) (z ⟨i, hi⟩))
                + 2 * nb (xor (z ⟨i, hi⟩)
                  (xor (x ⟨i, hi⟩) (z ⟨i, hi⟩) && xor (y ⟨i, hi⟩) (z ⟨i, hi⟩)))) := by
                rw [hbit]
            _ = 2 ^ i * nb (xor (xor (x ⟨i, hi⟩) (y ⟨i, hi⟩)) (z ⟨i, hi⟩))
                + 2 ^ i * (2 * nb (xor (z ⟨i, hi⟩)
                  (xor (x ⟨i, hi⟩) (z ⟨i, hi⟩) && xor (y ⟨i, hi⟩) (z ⟨i, hi⟩)))) := by
                rw [Nat.mul_add]
            _ = 2 ^ i * nb (xor (xor (x ⟨i, hi⟩) (y ⟨i, hi⟩)) (z ⟨i, hi⟩))
                + 2 * (2 ^ i * nb (xor (z ⟨i, hi⟩)
                  (xor (x ⟨i, hi⟩) (z ⟨i, hi⟩) && xor (y ⟨i, hi⟩) (z ⟨i, hi⟩)))) := by
                simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        rw [lowValue_succ x i, lowValue_succ y i, lowValue_succ z i,
          lowValue_succ (csa x y z).1 i, lowValue_succ (csa x y z).2 i]
        rw [b_of_bool x i hi, b_of_bool y i hi, b_of_bool z i hi,
          b_of_bool (csa x y z).1 i hi, b_of_bool (csa x y z).2 i hi]
        rw [csa_fst x y z ⟨i, hi⟩, csa_snd x y z ⟨i, hi⟩]
        rw [Nat.mul_comm (nb (x ⟨i, hi⟩)) (2 ^ i), Nat.mul_comm (nb (y ⟨i, hi⟩)) (2 ^ i),
          Nat.mul_comm (nb (z ⟨i, hi⟩)) (2 ^ i),
          Nat.mul_comm (nb (xor (xor (x ⟨i, hi⟩) (y ⟨i, hi⟩)) (z ⟨i, hi⟩))) (2 ^ i),
          Nat.mul_comm (nb (xor (z ⟨i, hi⟩)
            (xor (x ⟨i, hi⟩) (z ⟨i, hi⟩) && xor (y ⟨i, hi⟩) (z ⟨i, hi⟩)))) (2 ^ i)]
        omega
  have h32 := inv 32 (by omega)
  simp only [lowValue_value] at h32
  exact h32

/-! ## The doubled carry word -/

/-- The shifted word's low bits are the doubled low bits of the word. -/
theorem shift_low (v : Word) :
    ∀ i, i ≤ 31 → lowValue (shift v) (i + 1) = 2 * lowValue v i := by
  intro i
  induction i with
  | zero =>
      intro _
      simp [lowValue, b, shift]
  | succ i ih =>
      intro _
      have ih := ih (by omega)
      have hi : i + 1 < 32 := by omega
      have hshiftbit : shift v ⟨i + 1, hi⟩ = v ⟨i, by omega⟩ := by
        unfold shift
        rw [dif_pos (by omega : 0 < (i : Nat) + 1)]
        simp
      have hbit : b (shift v) (i + 1) = b v i := by
        unfold b
        rw [dif_pos (by omega : (i : Nat) + 1 < 32), hshiftbit,
          dif_pos (by omega : i < 32)]
      rw [lowValue_succ (shift v) (i + 1), lowValue_succ v i, ih, hbit]
      -- the added bit doubles the weight
      have key : b v i * 2 ^ (i + 1) = 2 * (b v i * 2 ^ i) := by
        rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm 2 (b v i * 2 ^ i)]
      rw [key]
      omega

/-- **The doubled carry word.** The shifted word carries `2v` up to the dropped top
bit: `2v = shift v + 2^32 · v_31`. -/
theorem shift_sound (v : Word) :
    2 * value v = value (shift v) + 2 ^ 32 * b v 31 := by
  have hshift : value (shift v) = 2 * lowValue v 31 :=
    (lowValue_value (shift v)).symm.trans (shift_low v 31 (by omega))
  have hv31 : highValue v 31 = b v 31 := by
    have hstep := highValue_step v 31 (by omega)
    rw [highValue_top, Nat.mul_zero, Nat.add_zero] at hstep
    exact hstep
  have hsplit := value_split v 31 (by omega)
  rw [hv31] at hsplit
  have hp32 : 2 ^ 32 = 2 ^ 31 * 2 := by rw [Nat.pow_succ]
  rw [hp32]
  rw [hshift, hsplit]
  omega

end BinaryJoltQed.Piop.Sha256
