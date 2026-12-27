import BinaryJoltQed.Piop.Reduce.Ports.Defs.Ported.LayoutGeometry

/-!
# What the pointer products of a ported family read on honest pointers

`PortedGeometry.ofLayouts` reads each base pointer through two kinds of products of digit
reads. This file states what each kind reads when the pointer is the honest number on a record.
`PointerHonest.lean` proves both statements (`PortedLayouts.headProductsHonest`,
`PortedLayouts.carryProductsHonest`).

* The head of port `π` sums one product per carry path. On an honest base $A$ and lane
  $\ell$, the sum is $\mathrm{eq}(a_{\rm ram}, A + \ell)$. Only the true carry path can give a
  nonzero product, and its product is that equality weight, which may itself be zero. Rust's
  head is the shifted pointer factor.
* The bound on port `π` with $n$ words sums one carry product per generating digit. On an
  honest base $A$, the sum is the final carry of $A + (n - 1)$: at most one product is one.

## Main definitions

* `PortedLayouts.headProduct`, `PortedLayouts.HeadProductsHonest`: the head's sum of products.
* `PortedLayouts.carryProduct`, `PortedLayouts.CarryProductsHonest`: the bound's carry products.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Reduce.Ports.Ported

open Interactive Verifier.Transcript

namespace PortedLayouts

variable {ports : ℕ} (layouts : PortedLayouts ports)

/-- **The product of one carry path of the head of port `π`**, on base value `base` and lane
`lane`: the head factor of each digit with the path's carries. It is the factor that
`PortedGeometry.ofLayouts` gives as the field `head`.

`crates/binary-jolt-verifier/src/stages/link/pointer/shifted.rs::visit_products` -/
def headProduct (address : ℕ → F128) (π : Fin ports) (base lane : ℕ) (path : List Bool) :
    F128 :=
  ∏ k : Fin (layouts.baseWidths π).length,
    headEntry (layouts.baseWidths π) (layouts.portLaneBits π) address base lane k
      (pathCarryIn path k) (path.getD k false)

/-- **The head products read $\mathrm{eq}(a_{\rm ram}, A + \ell)$ on honest pointers.**

How to read it. For every port, base value $A$ and lane $\ell < 2^{\log_2 N_\pi}$ with
$A + \ell$ inside the pointer's width, the sum over the carry paths of `headProduct` is the
equality weight of $A + \ell$ at the RAM point. The width premise rules out a final carry,
which no path carries. The lane premise matches the lane bits that the head reads.

`PortedLayouts.headProductsHonest` in `PointerHonest.lean` proves it.

`crates/binary-jolt-verifier/src/stages/link/pointer/shifted.rs::PointerFactorPlan::new` -/
def HeadProductsHonest (address : ℕ → F128) : Prop :=
  ∀ (π : Fin ports) (base lane : ℕ), lane < 2 ^ layouts.portLaneBits π →
    base + lane < 2 ^ (layouts.baseWidths π).sum →
    ((layouts.paths π).map (layouts.headProduct address π base lane)).sum =
      digitWeight address 0 (layouts.baseWidths π).sum (base + lane)

/-- **The carry product of generating digit `j`** of the bound on port `π` with `words` words,
on base value `base`: the generate read of digit `j` times the propagate reads of every later
digit. It is the product of the factors that `PortedGeometry.ofLayouts` gives as `carry`.

`crates/binary-jolt-verifier/src/stages/link/pointer/scalar.rs::carry_factors` -/
def carryProduct (π : Fin ports) (words base j : ℕ) : F128 :=
  ∏ k ∈ Finset.range ((layouts.baseWidths π).length - j),
    carryRead (layouts.baseWidths π) base (j + k)
      (boundAddend (layouts.baseWidths π) words (j + k)) (k == 0)

/-- **The carry products read the final carry on honest pointers.**

How to read it. For every port, word count $n \ge 1$ and base value $A$ inside the pointer's
width, the sum of `carryProduct` over the generating digits is one when $A + (n - 1)$ leaves
the width, and zero otherwise. The premises say that both $A$ and $n - 1$ fit the width, so
the digits of the addend are those of $n - 1$.

`PortedLayouts.carryProductsHonest` in `PointerHonest.lean` proves it.

`crates/binary-jolt-verifier/src/stages/link/pointer/scalar.rs::ScalarPlan::bounds`,
`crates/binary-jolt-verifier/src/stages/link/pointer/scalar.rs::carry_factors` -/
def CarryProductsHonest : Prop :=
  ∀ (π : Fin ports) (words base : ℕ), 0 < words →
    words ≤ 2 ^ (layouts.baseWidths π).sum → base < 2 ^ (layouts.baseWidths π).sum →
    ((layouts.generators π words).map (layouts.carryProduct π words base)).sum =
      if 2 ^ (layouts.baseWidths π).sum ≤ base + (words - 1) then 1 else 0

end PortedLayouts

end BinaryJoltQed.Piop.Reduce.Ports.Ported
