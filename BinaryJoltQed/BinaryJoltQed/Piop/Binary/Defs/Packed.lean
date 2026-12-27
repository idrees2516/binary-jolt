import BinaryJoltQed.Piop.Binary.Defs.Product

/-!
# The packed claim: opening the committed part of the product

The product zero-check reports $h$, the claimed value of $\tilde H(\rho)$, where $H_i$ is the
committed part of record $i$'s product. The prover commits the bits of a 64-bit word per record.
The packed claim opens $h$ as one linear read of those bits:
$$h = \sum_i \mathrm{eq}(\rho, i) \sum_{b < 64} \pi_{c_i}(b) \, h_{i,b},$$
where $\pi_{c}(b)$ is the field weight of bit $b$ for class $c$ (`BinaryKind.packWeight`).

Xgf128 reads its high increment at bits 64 to 127 over the whole record domain. Zbc reads one
window per live tile, with the packing weights of the tile's class, and nothing outside the
tiles. With no live Zbc record the verifier requires $h = 0$, which is the same read with zero
weights.

## Main definitions

* `BinaryView.packedRead`: the true value of the packed read.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Binary

open Interactive Verifier.Transcript
open Integer (cubeWeight)

variable {O : OracleBundle}

/-- **The true value of the packed read** at the final point $\rho$ of the zero-check:
$\sum_i \mathrm{eq}(\rho, i) \sum_{b < 64} \pi_{c_i}(b) \, h_{i,b}$ over all $2^m$ slots.

How to read it: `committed data i b` is bit $b$ of record $i$'s committed word. A slot outside
the tiles has class `none`, and its weights are zero for Zbc.
`crates/binary-jolt-verifier/src/stages/link/binary/gf.rs::packed_claim`,
`crates/binary-jolt-verifier/src/stages/link/binary/gf.rs::pack_h` -/
def BinaryView.packedRead (view : BinaryView O) (data : O.Data)
    (rho : Fin view.logRecords → F128) : F128 :=
  ∑ record ∈ Finset.range (2 ^ view.logRecords), cubeWeight rho record *
    ∑ bit ∈ Finset.range 64, view.kind.packWeight (view.classOf record) bit *
      view.committed data record bit

end BinaryJoltQed.Piop.Binary
