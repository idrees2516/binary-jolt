import BinaryJoltQed.Piop.Sha256.Defs.Carry

/-!
# The thirty-two-bit word operations

The compression families' honest references are defined at the word level over
these value functions (`crates/binary-jolt-sha256-gkr/src/sha256.rs`,
`crates/binary-jolt-blake2s-gkr/src/blake2s.rs`): the XOR, AND, complement,
rotation and shift of thirty-two-bit words as natural numbers below `2 ^ 32`,
and the SHA-256 σ, Σ, Ch and Maj combinations. The netlist's affine forms
evaluate to these same functions on committed words; the module's lemmas carry
the arithmetic the composition proofs need.

## Main definitions

* `M32`: the word modulus `2 ^ 32`.
* `xor32`, `and32`, `not32`, `rotr32`, `shr32`: the word operations.
* `sigma0`, `sigma1`, `bigSigma0`, `bigSigma1`, `ch`, `maj`: the SHA-256 round
  functions at word level.
-/

namespace BinaryJoltQed.Piop.Sha256

/-- The word modulus, `2 ^ 32`. -/
def M32 : Nat := 4294967296

theorem M32_pos : 0 < M32 := by decide

theorem M32_two_pow : M32 = 2 ^ 32 := by decide

/-- The XOR of two words, as natural numbers below `2 ^ 32`. -/
def xor32 (a b : Nat) : Nat := a ^^^ b

/-- The word-level XOR is `Nat.xor`, the bridge's target form. -/
theorem xor32_eq (a b : Nat) : xor32 a b = a ^^^ b := rfl

/-- The AND of two words. -/
def and32 (a b : Nat) : Nat := a &&& b

/-- The complement of a word below `2 ^ 32`. -/
def not32 (a : Nat) : Nat := M32 - 1 - a

/-- `ROTR^r(x)` of a word, `r ≤ 32`: the low `r` bits move to the top. -/
def rotr32 (r : Nat) (x : Nat) : Nat := x / 2 ^ r + (x % 2 ^ r) * 2 ^ (32 - r)

/-- `SHR^r(x)` of a word. -/
def shr32 (r : Nat) (x : Nat) : Nat := x / 2 ^ r

/-- The SHA-256 schedule's small σ0 at word level. -/
def sigma0 (x : Nat) : Nat :=
  xor32 (xor32 (rotr32 7 x) (rotr32 18 x)) (shr32 3 x)

/-- The SHA-256 schedule's small σ1 at word level. -/
def sigma1 (x : Nat) : Nat :=
  xor32 (xor32 (rotr32 17 x) (rotr32 19 x)) (shr32 10 x)

/-- The SHA-256 round's big Σ0 at word level. -/
def bigSigma0 (x : Nat) : Nat :=
  xor32 (xor32 (rotr32 2 x) (rotr32 13 x)) (rotr32 22 x)

/-- The SHA-256 round's big Σ1 at word level. -/
def bigSigma1 (x : Nat) : Nat :=
  xor32 (xor32 (rotr32 6 x) (rotr32 11 x)) (rotr32 25 x)

/-- The SHA-256 round's Ch at word level: `(e ∧ f) ⊕ (¬e ∧ g)`. -/
def ch (e f g : Nat) : Nat := xor32 (and32 e f) (and32 (not32 e) g)

/-- The SHA-256 round's Maj at word level. -/
def maj (a b c : Nat) : Nat :=
  xor32 (xor32 (and32 a b) (and32 a c)) (and32 b c)

/-- A chained mod adds like a total mod: the netlist's carry-checked sums yield
the total-mod word equations the composition hypotheses state. -/
theorem mod_add (a b : Nat) : (a % M32 + b) % M32 = (a + b) % M32 := by
  have h1 : (a % M32 + b) % M32
      = ((a % M32) % M32 + b % M32) % M32 :=
    Nat.add_mod (a % M32) b M32
  have h2 : (a % M32) % M32 = a % M32 :=
    Nat.mod_eq_of_lt (Nat.mod_lt a M32_pos)
  have h3 : (a + b) % M32 = (a % M32 + b % M32) % M32 :=
    Nat.add_mod a b M32
  rw [h1, h2, h3]

end BinaryJoltQed.Piop.Sha256
