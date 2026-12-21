import BinaryJoltQed.Piop.Sha256.Defs.Word

/-!
# The honest SHA-256 compression at word level

This module ports the honest reference of `crates/binary-jolt-sha256-gkr/src/sha256.rs`
to Lean: the message schedule as a recursion on the word index, the round step
over the eight-register state, and the compression that runs sixty-four rounds
and adds the chaining value. Every sum is a total mod: the Rust reference wraps
addend by addend, and the two agree word for word; the composition hypotheses
of `BinaryJoltQed/Piop/Sha256/Proofs/Composition.lean` are stated in the same
total-mod form, which is what the netlist's carry-checked sums yield through
`carryChain_twoAddend` and `carrySave_threeAddend`.

The round constants `K` enter as a function argument, so the composition proof
never inspects their values; `K` itself is the FIPS 180-4 table, supplied as
data at the end of the module.

## Main definitions

* `State`: the eight registers `a` through `h`.
* `roundStep`: one round over the state.
* `honestW`: the message schedule.
* `honestState`: the register state after each round.
* `compressWith`: the honest compression under a round-constant function.
* `K`: the FIPS 180-4 round constants; `compress` fixes them.
-/

namespace BinaryJoltQed.Piop.Sha256

/-- The eight registers of one SHA-256 round entry. -/
structure State where
  /-- The `a` register. -/
  a : Nat
  /-- The `b` register. -/
  b : Nat
  /-- The `c` register. -/
  c : Nat
  /-- The `d` register. -/
  d : Nat
  /-- The `e` register. -/
  e : Nat
  /-- The `f` register. -/
  f : Nat
  /-- The `g` register. -/
  g : Nat
  /-- The `h` register. -/
  h : Nat

/-- The state of the chaining value: `a` through `h` read the eight words. -/
def State.ofCv (cv : Nat → Nat) : State :=
  ⟨cv 0, cv 1, cv 2, cv 3, cv 4, cv 5, cv 6, cv 7⟩

/-- One SHA-256 round over the state: `T1 = h + Σ1(e) + Ch(e, f, g) + K + W`
and `T2 = Σ0(a) + Maj(a, b, c)`, the registers shifting one place down, `e`
taking `d + T1` and `a` taking `T1 + T2`. Every sum is a total mod. -/
def roundStep (st : State) (k w : Nat) : State :=
  ⟨(st.h + bigSigma1 st.e + ch st.e st.f st.g + k + w
      + bigSigma0 st.a + maj st.a st.b st.c) % M32,
    st.a,
    st.b,
    st.c,
    (st.d + st.h + bigSigma1 st.e + ch st.e st.f st.g + k + w) % M32,
    st.e,
    st.f,
    st.g⟩

/-- The honest message schedule under a fuel: the first sixteen words are the
block, the rest the expansion. -/
def honestWAux (block : Nat → Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, k =>
    if k < 16 then block k
    else (sigma1 (honestWAux block fuel (k - 2)) + honestWAux block fuel (k - 7)
      + sigma0 (honestWAux block fuel (k - 15)) + honestWAux block fuel (k - 16)) % M32

/-- The honest message schedule: `W_k` for every `k`, the block below sixteen
and the expansion above. -/
def honestW (block : Nat → Nat) (k : Nat) : Nat := honestWAux block (k + 1) k

/-- Two fuels above an index agree: the schedule is fuel-independent. -/
theorem honestWAux_agree (block : Nat → Nat) : ∀ F1 F2 k, k + 1 ≤ F1 → k + 1 ≤ F2 →
    honestWAux block F1 k = honestWAux block F2 k := by
  intro F1
  induction F1 with
  | zero =>
    intro F2 k hk1
    omega
  | succ F1 ih =>
    intro F2 k hk1 hk2
    have e1 : honestWAux block (F1 + 1) k = if k < 16 then block k
      else (sigma1 (honestWAux block F1 (k - 2)) + honestWAux block F1 (k - 7)
        + sigma0 (honestWAux block F1 (k - 15)) + honestWAux block F1 (k - 16)) % M32 :=
      rfl
    obtain ⟨F2', rfl⟩ : ∃ F2', F2 = F2' + 1 := ⟨F2 - 1, by omega⟩
    have e2 : honestWAux block (F2' + 1) k = if k < 16 then block k
      else (sigma1 (honestWAux block F2' (k - 2)) + honestWAux block F2' (k - 7)
        + sigma0 (honestWAux block F2' (k - 15)) + honestWAux block F2' (k - 16)) % M32 :=
      rfl
    rw [e1, e2]
    by_cases hk : k < 16
    · simp [hk]
    · simp only [hk]
      rw [ih F2' (k - 2) (by omega) (by omega), ih F2' (k - 7) (by omega) (by omega),
        ih F2' (k - 15) (by omega) (by omega), ih F2' (k - 16) (by omega) (by omega)]

/-- The schedule below sixteen: the block words. -/
theorem honestW_lt16 (block : Nat → Nat) (k : Nat) (hk : k < 16) :
    honestW block k = block k := by
  unfold honestW
  have e : honestWAux block (k + 1) k = if k < 16 then block k
    else (sigma1 (honestWAux block k (k - 2)) + honestWAux block k (k - 7)
      + sigma0 (honestWAux block k (k - 15)) + honestWAux block k (k - 16)) % M32 :=
    rfl
  rw [e]
  split
  · rfl
  · omega

/-- The schedule's expansion equation. -/
theorem honestW_ge16 (block : Nat → Nat) (k : Nat) (hk : 16 ≤ k) :
    honestW block k = (sigma1 (honestW block (k - 2)) + honestW block (k - 7)
      + sigma0 (honestW block (k - 15)) + honestW block (k - 16)) % M32 := by
  unfold honestW
  have e : honestWAux block (k + 1) k = if k < 16 then block k
    else (sigma1 (honestWAux block k (k - 2)) + honestWAux block k (k - 7)
      + sigma0 (honestWAux block k (k - 15)) + honestWAux block k (k - 16)) % M32 :=
    rfl
  rw [e]
  split
  · omega
  · rw [honestWAux_agree block k (k - 2 + 1) (k - 2) (by omega) (by omega)]
    rw [honestWAux_agree block k (k - 7 + 1) (k - 7) (by omega) (by omega)]
    rw [honestWAux_agree block k (k - 15 + 1) (k - 15) (by omega) (by omega)]
    rw [honestWAux_agree block k (k - 16 + 1) (k - 16) (by omega) (by omega)]

/-- The honest register state after each of the sixty-four rounds. -/
def honestState (k w : Nat → Nat) (cv : Nat → Nat) : Nat → State
  | 0 => State.ofCv cv
  | s + 1 => roundStep (honestState k w cv s) (k s) (w s)

/-- The `j`-th final register of a state: `a`'s below four, `e`'s above. -/
def stateField (st : State) : Nat → Nat
  | 0 => st.a
  | 1 => st.b
  | 2 => st.c
  | 3 => st.d
  | 4 => st.e
  | 5 => st.f
  | 6 => st.g
  | _ => st.h

/-- The honest compression's output words: the chaining value plus the final
registers, `a` and `e` of the last four rounds. -/
def compressWith (k : Nat → Nat) (cv block : Nat → Nat) : Nat → Nat :=
  fun j => (cv j + stateField (honestState k (honestW block) cv 64) j) % M32

/-- The FIPS 180-4 round constants. -/
def K (t : Nat) : Nat :=
  [1116352408, 1899447441, 3049323471, 3921009573, 961987163, 1508970993,
   2453635748, 2870763221, 3624381080, 310598401, 607225278, 1426881987,
   1925078388, 2162078456, 2614888103, 3368554693, 3835390401, 4022224774,
   264347078, 604807628, 770255983, 1249150122, 1555081692, 1996064986,
   2554220882, 2821834349, 2952996808, 3210313671, 3336571891, 3584528711,
   113926993, 338241895, 666307205, 773529912, 1294757372, 1396182291,
   1695183700, 1986661051, 2177026350, 2456886043, 2730485921, 2820302411,
   3259730800, 3345764771, 3516065817, 3600352804, 4094571909, 2759836587,
   430227734, 506948616, 659060556, 883997877, 958139571, 1322822218,
   1537002063, 1747873779, 1955562222, 2024104815, 2227730452, 2361852424,
   2428436474, 2756734187, 3204031479, 3329325298].getD t 0

/-- The honest SHA-256 compression with the FIPS round constants. -/
def compress (cv block : Nat → Nat) : Nat → Nat :=
  compressWith K cv block

end BinaryJoltQed.Piop.Sha256
