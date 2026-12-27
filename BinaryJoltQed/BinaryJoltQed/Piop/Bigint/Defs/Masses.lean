import BinaryJoltQed.Piop.Bigint.Defs.Records

/-!
# Rust's loops for the two live masses

An Xbigint class uses two masses over its $m$ record variables. The live mass is
$\sum_{i < \mathit{live}} \mathrm{eq}(\tau, i)$. The weighted live mass is
$\sum_{i < \mathit{live}} \mathrm{eq}(\tau, i)\, \mathrm{eq}(\rho, i)$. Rust does not sum over
the records. Each mass runs one recurrence over the bits of the live count, from the high bit
down.

For the weighted mass, Rust first makes a pass from the low bit up. It caches the low prefix
products, then runs the recurrence and reads the cache. Lean has no cache. `lowPrefix` states the
cached value at each bit as a product. This file states the two recurrences as Rust runs them.
`Bigint/Proofs/Masses.lean` proves that each computes its sum.
`crates/binary-jolt-verifier/src/bitz/bridge/weights/tiles.rs::weighted_prefix_mass`

Rust items and their Lean names:

* `prefix_mass`, `prefix_step`: `prefixMassLoop`, `prefixMassStep`.
* `weighted_prefix_mass`: `weightedPrefixMassLoop`, `weightedMassStep`, `lowPrefix`.

## Main definitions

* `prefixMassLoop`: Rust's loop for the live mass.
* `weightedPrefixMassLoop`: Rust's loop for the weighted live mass.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Bigint

open Interactive Verifier.Transcript

/-- **One step of the live-mass loop**, at a coordinate $x$ of the point.

How to read it: the state is the pair (mass, scale). The scale is the weight of the high bits of
the live count read so far. If the live count's bit is set, the records with a zero bit there
lie below it. Their weight $\mathrm{scale} \cdot (1 - x)$ joins the mass. The scale then takes
the factor of the live count's bit.
`crates/binary-jolt-verifier/src/bitz/bridge/weight_recipe.rs::prefix_step` -/
def prefixMassStep (bitSet : Bool) (coordinate : F128) (state : F128 × F128) : F128 × F128 :=
  if bitSet then (state.1 + state.2 * (1 - coordinate), state.2 * coordinate)
  else (state.1, state.2 * (1 - coordinate))

/-- **Rust's loop for the live mass** $\sum_{i < \mathit{live}} \mathrm{eq}(\tau, i)$.

How to read it: a full record space has mass one. Otherwise the loop starts from mass zero and
scale one. It runs over the coordinates from the high one down, with the live count's bits.

What it leaves out: Rust rejects a live count above $2^m$ and a point too wide for a machine
word. The loop here takes any input. `prefixMassLoop_eq` assumes the live count fits.
`crates/binary-jolt-verifier/src/bitz/bridge/weights.rs::prefix_mass` -/
def prefixMassLoop {count : ℕ} (point : Fin count → F128) (live : ℕ) : F128 :=
  if live = 2 ^ count then 1
  else ((List.finRange count).reverse.foldl
    (fun state (bit : Fin count) => prefixMassStep (live.testBit bit.val) (point bit) state)
    (0, 1)).1

/-- **The low prefix** at bit $b$: $\prod_{j < b} (1 + \tau_j + \rho_j)$. In characteristic two
each factor is $\sum_{x \in \{0,1\}} \mathrm{eq}(\tau_j, x)\, \mathrm{eq}(\rho_j, x)$. It is the
value that Rust's first pass caches at bit $b$.
`crates/binary-jolt-verifier/src/bitz/bridge/weights/tiles.rs::weighted_prefix_mass` -/
def lowPrefix {count : ℕ} (tau rho : Fin count → F128) (bit : Fin count) : F128 :=
  ∏ j : Fin count, if j < bit then 1 + tau j + rho j else 1

/-- **One step of the weighted-mass loop**, at coordinates $t$ of $\tau$ and $r$ of $\rho$.

How to read it: the state is the pair (mass, suffix). The suffix is the weight of the live
count's high bits read so far. If the live count's bit is set, the records with a zero bit there
lie below it. Their weight is the low prefix times the zero digit $(1 + t)(1 + r)$ times the
suffix. The suffix then takes the factor of the live count's bit.
`crates/binary-jolt-verifier/src/bitz/bridge/weights/tiles.rs::weighted_prefix_mass` -/
def weightedMassStep (bitSet : Bool) (t r low : F128) (state : F128 × F128) : F128 × F128 :=
  if bitSet then (state.1 + low * ((1 + t) * (1 + r)) * state.2, state.2 * (t * r))
  else (state.1, state.2 * ((1 + t) * (1 + r)))

/-- **Rust's loop for the weighted live mass**
$\sum_{i < \mathit{live}} \mathrm{eq}(\tau, i)\, \mathrm{eq}(\rho, i)$.

How to read it: no live record gives zero. A full record space gives $\mathrm{eq}(\tau, \rho)
= \prod_j (1 + \tau_j + \rho_j)$. Otherwise the loop starts from mass zero and suffix one. It
runs over the coordinates from the high one down, with the live count's bits.

What it leaves out: Rust rejects a live count above $2^m$ and a point too wide for a machine
word. The loop here takes any input. `weightedPrefixMassLoop_eq` assumes the live count fits.
`crates/binary-jolt-verifier/src/bitz/bridge/weights/tiles.rs::weighted_prefix_mass` -/
def weightedPrefixMassLoop {count : ℕ} (tau rho : Fin count → F128) (live : ℕ) : F128 :=
  if live = 0 then 0
  else if live = 2 ^ count then ∏ j, (1 + tau j + rho j)
  else ((List.finRange count).reverse.foldl
    (fun state (bit : Fin count) => weightedMassStep (live.testBit bit.val) (tau bit) (rho bit)
      (lowPrefix tau rho bit) state) (0, 1)).1

end BinaryJoltQed.Piop.Bigint
