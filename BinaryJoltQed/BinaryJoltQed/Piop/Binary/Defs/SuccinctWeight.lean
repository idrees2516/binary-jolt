import BinaryJoltQed.Piop.Binary.Defs.Gather
import BinaryJoltQed.Piop.Binary.Defs.Records
import BinaryJoltQed.Records.PublicTiles.Mass

/-!
# The succinct evaluation of the gather weights

The record member's terminal needs the mixed gather weight $\Omega_\mu$ at the member's final
point $x$ and the word-bit point $r_{\mathrm{bit}}$. Lean defines it as a multilinear extension:
a sum over all $2^m$ record slots and 64 word bits. Rust never forms that sum. Each gather
weight is a short sum of tensors, one per public tile or live window, and Rust evaluates each
tensor in closed form.

* A role term $(s, k)$ on a class tile $t$ is the tensor
  $X^k \, \mathrm{eq}(\rho_{\mathrm{high}}, t) \cdot \mathrm{eq}(x_{\mathrm{low}},
  \rho_{\mathrm{low}})\, \mathrm{eq}(x_{\mathrm{high}}, t) \cdot \sum_b \mathrm{eq}(r_{\mathrm{bit}},
  b) X^b$. The first three factors are the two-point mass of the tile (`Tile.pairMass`).
* The `Advice` claim has one tensor per dyadic window of the live prefix, with the bit-zero
  selector $\prod_j (1 - r_{\mathrm{bit}, j})$ as its bit factor.
* The `Imm` claim has the same windows, with the packed word row as its bit factor.

This file transcribes that closed form. `Proofs/SuccinctWeight.lean` proves that it equals the
multilinear extension.

## Main definitions

* `packingAt`, `bitZeroAt`: the two bit factors.
* `liveWindows`: the dyadic windows of the live prefix.
* `BinaryView.TiledBy`: the view's classes are those of a public census.
* `BinaryView.roleWeightAt`, `BinaryView.claimWeightAt`, `BinaryView.gatherWeightAt`: the
  closed form of each claim weight and of each gather weight.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Binary

open Interactive Verifier.Transcript
open Integer (cubeWeight)
open Integer.Bridge (rawField wordBits)
open VirtualOperands (SourceId)
open Records.PublicTiles (Census Tile dyadicExponents dyadicStart)

variable {O : OracleBundle}

/-- **The packed word row at the word-bit point**: $\sum_{b < 64} \mathrm{eq}(r_{\mathrm{bit}}, b)
X^b$. It is the bit factor of every packed word window.

Rust contracts the row of `F128::from_raw(1 << b)` against the equality table of $r_{\mathrm{bit}}$.
`crates/binary-jolt-verifier/src/bitz/bridge/weights.rs::OmegaTensor::fold_bits`,
`crates/binary-jolt-verifier/src/bitz/bridge/weights.rs::OmegaTensor::packing` -/
def packingAt (bitPoint : Fin wordBits → F128) : F128 :=
  ∑ bit : Fin (2 ^ wordBits), cubeWeight bitPoint bit.val * rawField (2 ^ bit.val)

/-- **The bit-zero selector** $\prod_j (1 - r_{\mathrm{bit}, j})$: the bit factor of a scalar
window, which reads bit 0 of the word.
`crates/binary-jolt-verifier/src/bitz/bridge/weights.rs::bit_zero` -/
def bitZeroAt (bitPoint : Fin wordBits → F128) : F128 :=
  ∏ coordinate, (1 - bitPoint coordinate)

/-- **The dyadic windows of the live prefix**, one per set bit of `live` from the largest. The
window of bit $j$ starts at the larger bits of `live` and holds $2^j$ records.

How to read it: each window is a `Tile` with no class, so that it has a two-point mass.
`crates/binary-jolt-verifier/src/bitz/bridge/classes.rs::membership`,
`crates/binary-jolt-arith/src/family/capacity.rs::ranges` -/
def liveWindows (live : ℕ) : List (Tile Unit) :=
  (dyadicExponents live).map fun j => ⟨(), dyadicStart live j, j, dyadicStart live j⟩

namespace BinaryView

variable (view : BinaryView O)

/-- **The view's classes are those of a public census**: record `record` has the class that
`census` assigns to its rank, and no class from the live count on.

This is how the verifier knows the classes: it builds the class tiles from the public counts.
`crates/binary-jolt-verifier/src/bitz/bridge/gf.rs::register_with` -/
def TiledBy (census : Census (Fin 3)) : Prop :=
  ∀ record, view.classOf record = (census.unrank record).map Prod.fst

/-- **The coefficient of a role on a source for one class**: $\sum X^k$ over the terms $(s, k)$
of role `pick` of class `c` with $s$ = `source`.
`crates/binary-jolt-verifier/src/bitz/bridge/gf.rs::register_with` -/
def roleCoefficient (pick : ProductRoles → List RoleTerm) (c : Fin 3) (source : SourceId) :
    F128 :=
  (((pick (view.kind.roles c)).filter (·.source == source)).map
    fun term => rawField (2 ^ term.shift)).sum

/-- **The closed form of a role weight** at the record point `point`: one tensor per class tile
and role term, each its coefficient times the tile's two-point mass at `point` and $\rho$ times
the packed word row.
`crates/binary-jolt-verifier/src/bitz/bridge/gf.rs::register_with`,
`crates/binary-jolt-verifier/src/bitz/bridge/weights.rs::OmegaTensor::evaluate` -/
def roleWeightAt (census : Census (Fin 3)) (rho : Fin view.logRecords → F128)
    (pick : ProductRoles → List RoleTerm) (source : SourceId) (bitPoint : Fin wordBits → F128)
    (point : Fin view.logRecords → F128) : F128 :=
  (census.tiles.map fun t =>
    view.roleCoefficient pick t.classId source * t.pairMass point rho * packingAt bitPoint).sum

/-- **The live windows' mass** at the record point `point` and the membership point $\tau$: the
sum of the windows' two-point masses.
`crates/binary-jolt-verifier/src/bitz/bridge/classes.rs::membership_weights` -/
def windowMass (tau point : Fin view.logRecords → F128) : F128 :=
  ((liveWindows view.live).map fun w => w.pairMass point tau).sum

/-- **The closed form of claim `claim`'s weight on `source`**: the role weights of the three
product claims, the windows' mass times the bit-zero selector for `Advice`, and the windows'
mass times the packed word row for `Imm`.
`crates/binary-jolt-verifier/src/bitz/bridge/classes.rs::membership_weights` -/
def claimWeightAt (census : Census (Fin 3)) (rho tau : Fin view.logRecords → F128)
    (claim : Fin 5) (source : SourceId) (bitPoint : Fin wordBits → F128)
    (point : Fin view.logRecords → F128) : F128 :=
  if h : claim.val < 3 then
    view.roleWeightAt census rho (productRole ⟨claim.val, h⟩) source bitPoint point
  else if claim.val = 3 then
    (if source = .advice then view.windowMass tau point * bitZeroAt bitPoint else 0)
  else if source = .imm then view.windowMass tau point * packingAt bitPoint else 0

/-- **The closed form of a gather weight**: $\sum_c \lambda_c$ times the closed form of claim
$c$'s weight on the source. This is what `Omega::evaluate` computes for the source's gather.
`crates/binary-jolt-verifier/src/bitz/bridge/weights.rs::Omega::evaluate` -/
def gatherWeightAt (census : Census (Fin 3)) (rho tau : Fin view.logRecords → F128)
    (lambdas : Fin 5 → F128) (source : SourceId) (bitPoint : Fin wordBits → F128)
    (point : Fin view.logRecords → F128) : F128 :=
  ∑ claim, lambdas claim * view.claimWeightAt census rho tau claim source bitPoint point

end BinaryView

end BinaryJoltQed.Piop.Binary
