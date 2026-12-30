import BinaryJoltQed.Piop.Stages.M.Outer.Cert
import BinaryJoltQed.Piop.Stages.M.Outer.Sparse

/-!
# The draws of the sparse prologue of `spartan.outer`

Before the batch of `spartan.outer` on RV64IM the verifier draws, for each reserved M block in
opcode order, the challenges of the block's sparse checks
(`crates/binary-jolt-verifier/src/bitz/sparse.rs:703-825`): the comparison draws `τ, ξ, α, β`,
the decoder coefficients `c_Q, c_G` and the sign-extension draws `τ, ξ`. Each is one
`SparseDraw`: one challenge that turns the block's claim on the committed data into its claim at
the challenge, with the hosted group of the outer batch that reads that claim. The comparison
and decoder claims are the input claims of their members; no member reads the zero claim of a
sign extension, which Rust registers as a native endpoint
(`crates/binary-jolt-verifier/src/bitz/sparse.rs:832-843`).

## Main definitions

* `comparisonDraw`, `decoderDraw`, `signExtDraw`: the three draws of a block.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive
open BinaryJoltQed.Piop.Integer
open BinaryJoltQed.Verifier.Transcript (F128)
open scoped ENNReal

variable {O : OracleBundle} {X : Type}

/-- **The comparison draw of a division block**: `τ, ξ, α, β`, from records that pass the
comparison to the comparison claim at the draws, with error `(m + 7)/|F|`. Its group is the
comparison member, whose input claim is the whole claim after the draw.
`crates/binary-jolt-verifier/src/bitz/sparse.rs:739-769` -/
def comparisonDraw (block : M.ComparisonBlock O) : SparseDraw O X where
  Draws := block.Draws
  Before _ d := block.Passes d
  After _ c d := block.ClaimHolds d c
  loss := ((block.logCapacity + 7 : ℕ) : ℝ≥0∞) / Fintype.card F128
  cert _ Carry := M.comparisonDrawStage_cert block Carry
  Out := block.Output
  group := block.comparisonGroup.comap Prod.snd
  facts := block.comparisonMemberFacts.comap _
  undeferred := rfl
  Unhosted _ _ _ := True
  after_iff _ _ _ := ⟨fun h => ⟨h, trivial⟩, And.left⟩

/-- **The decoder draw of a `REM` or `REMW` block**: the coefficients `c_Q, c_G`, from true
pieces `proj x` to the true input claim of the decoder member, with error `1 / |F|`.
`crates/binary-jolt-verifier/src/bitz/sparse.rs:772-802` -/
def decoderDraw (B : DecoderBlock O) (proj : X → DecoderInput) : SparseDraw O X where
  Draws := Fin 2 → F128
  Before x d := (proj x).Holds B d
  After x c d := B.SumHolds ⟨proj x, c⟩ d
  loss := (Fintype.card F128 : ℝ≥0∞)⁻¹
  cert f Carry := decoderDrawStage_cert B (proj ∘ f) Carry
  Out := DecoderOutput B
  group := (decoderGroup B).comap fun p => ⟨proj p.1, p.2⟩
  facts := (decoderMemberFacts B).comap _
  undeferred := rfl
  Unhosted _ _ _ := True
  after_iff _ _ _ := ⟨fun h => ⟨h, trivial⟩, And.left⟩

/-- **The sign-extension draw of a W block**: `τ, ξ`, from sign-extended destination words to the
zero claim on `RdOut`, with error `(m + 6)/|F|`. No member hosts the claim: its group is empty,
and Rust registers the claim as a native endpoint
(`crates/binary-jolt-verifier/src/bitz/sparse.rs:832-843`).
`crates/binary-jolt-verifier/src/bitz/sparse.rs:806-816` -/
def signExtDraw (block : M.SignExtBlock O) : SparseDraw O X where
  Draws := block.Draws
  Before _ d := block.Extended d
  After _ c d := block.claim d c = 0
  loss := ((block.logCapacity + 6 : ℕ) : ℝ≥0∞) / Fintype.card F128
  cert _ Carry := M.signExtDrawStage_cert block Carry
  Out := Unit
  group := HostedGroup.empty
  facts := HostedGroup.empty_memberFacts
  undeferred := rfl
  Unhosted _ c d := block.claim d c = 0
  after_iff _ _ _ := ⟨fun h => ⟨trivial, h⟩, And.right⟩

end BinaryJoltQed.Piop.Stages
