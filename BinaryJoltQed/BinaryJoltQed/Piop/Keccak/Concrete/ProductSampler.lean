import BinaryJoltQed.Piop.Keccak.Concrete.Params

/-!
# The uniform draw of a Keccak product point

Each Keccak GKR layer draws a product point outside the subfield of order $2^{64}$. Rust draws
up to four field elements and keeps the first one outside that subfield. The Lean verifier
models the accepted point as a uniform draw from the product points. This is a standing design
decision: Rust's literal sampler aborts an honest layer with probability at most $2^{-256}$, and
that allowance belongs at the concrete transcript.

## Main definitions

* `productPoints_nonempty`: some field element is a product point.
* `uniformProductPoint`: the uniform draw from the product points of `ghashParams`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Keccak.Concrete

/-- **Some field element is a product point.** At least $2^{128} - 2^{64}$ elements lie outside
the subfield of order $2^{64}$ (`productPoints_card`), so the set is not empty. -/
instance productPoints_nonempty : Nonempty ghashParams.productPoints := by
  have hpos : 0 < productPoints.card := lt_of_lt_of_le (by norm_num) productPoints_card
  obtain ⟨s, hs⟩ := Finset.card_pos.mp hpos
  exact ⟨⟨s, hs⟩⟩

/-- **The uniform draw of a product point.** The verifier draws the product point uniformly
from the field elements outside the subfield of order $2^{64}$. This models Rust's accepted
point: the first of at most four uniform draws that lands outside the subfield.
`crates/binary-jolt-keccak-gkr/src/transcript.rs:130` (`product_point`) -/
instance uniformProductPoint : SampleableType ghashParams.productPoints :=
  SampleableType.ofFintype _

end BinaryJoltQed.Piop.Keccak.Concrete
