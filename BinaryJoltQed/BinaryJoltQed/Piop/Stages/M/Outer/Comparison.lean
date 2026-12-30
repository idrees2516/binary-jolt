import BinaryJoltQed.Piop.Integer.Records.Proofs.Sparse.Bounds
import BinaryJoltQed.Piop.Stages.HostedBatch
import BinaryJoltQed.Piop.Stages.Scope

/-!
# Sparse comparison and sign-extension draws of `spartan.outer`

Before the batch of `spartan.outer` on RV64IM, the verifier visits every reserved M class in
opcode order and draws the challenges of its sparse checks
(`crates/binary-jolt-verifier/src/bitz/sparse.rs:703-825`, `SparsePrologue::draw_in`):
* for a division class, a record point `τ ∈ 𝔽^m`, a bit point
  `ξ ∈ 𝔽^6` and two weights `α, β` (lines 739-769); the comparison check is
  then a hosted member with input claim zero;
* for a W class, `τ ∈ 𝔽^m` and `ξ ∈ 𝔽^6` (lines 804-816); the
  sign-extension check is a linear claim of value zero on the destination bits (`RdOut`), which
  no member hosts (`crates/binary-jolt-verifier/src/bitz/sparse/endpoints.rs:246-266`).
Here `m` is the logarithm of the class capacity. All these draws, the decoder coefficients and the
auxiliary coefficients are drawn in one phase with one loss, the largest of `m + 7` per
comparison, `m + 6` per sign extension and, when the block has decoder pieces or an auxiliary
draw, `1` (`crates/binary-jolt-verifier/src/bitz/sparse.rs:386-438`,
`SparseGeometry::new`). Here each check is its own draw stage with its own error, in the order of
Rust's draws within a block.

The comparison member has `12 + m` variables, bits, then positions, then records, with degrees
3, 2 and 5 (`crates/binary-jolt-verifier/src/bitz/sparse.rs:90-101`, `EndpointValues::degrees`),
and the prover sends 7 endpoint values for an unsigned target and 8 for a signed one (lines
53-60). `comparisonGroup` is this member as a hosted group, which `hostExtend` merges into the
native batch.

## Main definitions

* `ComparisonBlock`, `SignExtBlock`: the public shape and the records of one block.
* `comparisonDrawStage`, `signExtDrawStage`: the draws.
* `ComparisonBlock.comparisonGroup`: the comparison member as a hosted group.
* `ComparisonBlock.Draws`, `ComparisonBlock.Passes`, `ComparisonBlock.ClaimHolds`: the draws
  `τ, ξ, α, β`, the claim before them (every slot passes the comparison) and the claim at them.
* `ComparisonBlock.honestEndpoints`, `ComparisonBlock.Output`: the honest endpoint values at a
  member point, and the member's output claims.
* `SignExtBlock.Draws`, `SignExtBlock.Extended`: the draws `τ, ξ`, and the claim before them
  (every destination word is sign-extended).

## Main statements

* `ComparisonBlock.summand_bounded`: the comparison member's summand is a polynomial with the
  degrees of `comparisonDegree`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages.M

open Interactive
open Verifier.Transcript (F128)
open Integer.Records (MOpcode MRecord Comparison SignExtended HostedMemberData MemberClaimHolds
  comparisonMember comparisonOf signExtensionClaim dummyRecord)
open scoped ENNReal

/-- The degree of round `j` of a comparison member: 3 for the six bit variables, 2 for the six
position variables and 5 for the record variables.
`crates/binary-jolt-verifier/src/bitz/sparse.rs:90-101` (`EndpointValues::degrees`) -/
def comparisonDegree (n : ℕ) (j : Fin (12 + n)) : ℕ :=
  if j.val < 6 then 3 else if j.val < 12 then 2 else 5

/-- **A division block**: its opcode and comparison, the logarithm `m` of its capacity, its live
count and its records, read from the committed data. The structure accepts any records; the
intended instance, `Integer.Records.SparseSources.records`, pads past the live count with the
public dummy record, and that padding is a requirement of the instance, not of this structure.
`crates/binary-jolt-verifier/src/bitz/sparse.rs:297-304` (`MemberBlock`) and its constructor,
`crates/binary-jolt-verifier/src/bitz/sparse.rs:306-322` -/
structure ComparisonBlock (O : OracleBundle) where
  /-- The opcode of the block. -/
  opcode : MOpcode
  /-- The comparison of its class. -/
  comparison : Comparison
  /-- The class of the opcode has this comparison. -/
  present : opcode.integerClass.comparison = some comparison
  /-- The logarithm `m` of the class capacity. -/
  logCapacity : ℕ
  /-- The number of live records. -/
  live : ℕ
  /-- The records of the block, by local index. -/
  records : O.Data → ℕ → MRecord

namespace ComparisonBlock

variable {O : OracleBundle} (block : ComparisonBlock O)

/-- **The draws of a comparison**: `τ`, then `ξ`, then `α`, then `β`, `m + 8`
values in Rust's order (`crates/binary-jolt-verifier/src/bitz/sparse.rs:743-761`). -/
abbrev Draws : Type := Fin (block.logCapacity + 8) → F128

/-- The record point `τ`, the first `m` draws. -/
def tau (c : block.Draws) : Fin block.logCapacity → F128 := fun j => c ⟨j, by omega⟩

/-- The bit point `ξ`, the next six draws. -/
def xi (c : block.Draws) : Fin 6 → F128 := fun j => c ⟨block.logCapacity + j, by omega⟩

/-- The body weight `α`. -/
def alpha (c : block.Draws) : F128 := c ⟨block.logCapacity + 6, by omega⟩

/-- The output weight `β`. -/
def beta (c : block.Draws) : F128 := c ⟨block.logCapacity + 7, by omega⟩

/-- **The comparison member** of the block on the data `d` at the draws `c`
(`Integer.Records.comparisonMember`). -/
def member (d : O.Data) (c : block.Draws) : HostedMemberData :=
  comparisonMember block.opcode block.logCapacity (block.records d) (block.tau c) (block.xi c)
    (block.alpha c) (block.beta c) block.live

/-- **Every slot passes the comparison**, the padding included. -/
def Passes (d : O.Data) : Prop :=
  ∀ i < 2 ^ block.logCapacity, block.comparison.Holds block.opcode.width (block.records d i)

/-- **The comparison claim holds at the draws**: the member's summand sums to zero. -/
def ClaimHolds (d : O.Data) (c : block.Draws) : Prop :=
  MemberClaimHolds (block.member d c)

/-- The number of endpoint values: 7 for an unsigned target, 8 for a signed one. -/
abbrev endpointCount : ℕ :=
  (comparisonOf block.opcode).target.endpointCount

/-- **The honest endpoint values** at a member point: the source values that the summand reads
there. They do not depend on the draws.
`crates/binary-jolt-verifier/src/bitz/sparse.rs:53-60` (`EndpointValues`) -/
def honestEndpoints (d : O.Data) (point : Fin (12 + block.logCapacity) → F128) :
    Fin block.endpointCount → F128 :=
  (comparisonMember block.opcode block.logCapacity (block.records d) 0 0 0 0 block.live).endpoints
    point

/-- **The terminal** at a member point from the endpoint values. It reads no record.
`crates/binary-jolt-verifier/src/bitz/sparse.rs:579-646` (`SparseMember::terminal_in`) -/
def terminal (c : block.Draws) (point : Fin (12 + block.logCapacity) → F128)
    (sent : Fin block.endpointCount → F128) : F128 :=
  (comparisonMember block.opcode block.logCapacity (fun _ => dummyRecord block.opcode)
    (block.tau c) (block.xi c) (block.alpha c) (block.beta c) block.live).terminal point sent

/-- The summand of the member is a polynomial with the degrees of `comparisonDegree`. -/
theorem summand_bounded (d : O.Data) (c : block.Draws) :
    Integer.Records.SparseProof.Bounded (comparisonDegree block.logCapacity)
      (block.member d c).summand :=
  Integer.Records.SparseProof.comparison_bound _ _ _ _ _ _ _ _

/-- **The summand as a polynomial** in the `12 + m` member variables. -/
def summandPoly (d : O.Data) (c : block.Draws) :
    MvPolynomial (Fin (12 + block.logCapacity)) F128 :=
  Classical.choose (block.summand_bounded d c)

/-- The output claims of the comparison member: its point and the endpoint values. -/
structure Output (block : ComparisonBlock O) where
  /-- The member point: bits, then positions, then records. -/
  point : Fin (12 + block.logCapacity) → F128
  /-- The endpoint values the prover sends. -/
  endpoints : Fin block.endpointCount → F128

/-- **The comparison member as a hosted group** of one member on `12 + m` rounds, from the
draws to the member point and its endpoint values. Its input claim is zero, its degrees are
those of `comparisonDegree`, it does not defer, and its output claim is that the endpoint
values are the source values at the member point.
`crates/binary-jolt-verifier/src/bitz/sparse.rs:543-547` (`SparseHost`) and its `Hosted` impl,
`crates/binary-jolt-verifier/src/bitz/sparse.rs:549-569` -/
def comparisonGroup : HostedGroup O block.Draws block.Output where
  Member := Unit
  rounds := 12 + block.logCapacity
  window _ := MemberWindow.full
  degree := comparisonDegree block.logCapacity
  degree_pos j := by unfold comparisonDegree; split_ifs <;> decide
  deferred := none
  SentOut := Fin block.endpointCount → F128
  claim _ _ := 0
  term c r sent _ := block.terminal c r sent
  makeOutput _ r _ sent _ := ⟨r, sent⟩
  summand c d _ := block.summandPoly d c
  honestSent _ r d := block.honestEndpoints d r
  Pre c d := block.ClaimHolds d c
  Post out d := out.endpoints = block.honestEndpoints d out.point

end ComparisonBlock

/-- **A W block**: its opcode, the sign bit `s` of its class, the logarithm `m` of its capacity
and its records, read from the committed data.
`crates/binary-jolt-verifier/src/bitz/sparse.rs:804-816` -/
structure SignExtBlock (O : OracleBundle) where
  /-- The opcode of the block. -/
  opcode : MOpcode
  /-- The sign bit of the destination word. -/
  signBit : ℕ
  /-- The class of the opcode sign-extends from this bit. -/
  present : opcode.integerClass.signExtension = some signBit
  /-- The sign bit lies in the 64-bit word. -/
  signBit_lt : signBit < 64
  /-- The logarithm `m` of the class capacity. -/
  logCapacity : ℕ
  /-- The records of the block, by local index. -/
  records : O.Data → ℕ → MRecord

namespace SignExtBlock

variable {O : OracleBundle} (block : SignExtBlock O)

/-- **The draws of a sign extension**: `τ`, then `ξ`, `m + 6` values in Rust's order. -/
abbrev Draws : Type := Fin (block.logCapacity + 6) → F128

/-- The record point `τ`, the first `m` draws. -/
def tau (c : block.Draws) : Fin block.logCapacity → F128 := fun j => c ⟨j, by omega⟩

/-- The bit point `ξ`, the last six draws. -/
def xi (c : block.Draws) : Fin 6 → F128 := fun j => c ⟨block.logCapacity + j, by omega⟩

/-- **The sign-extension claim** at the draws: the value of Rust's zero `PrimitiveEndpoint` on
`RdOut` at its weight, which the verifier registers with value zero.
`crates/binary-jolt-verifier/src/bitz/sparse/endpoints.rs:246-266` (`sign_extension`) -/
def claim (d : O.Data) (c : block.Draws) : F128 :=
  signExtensionClaim block.signBit block.logCapacity (block.records d) (block.tau c) (block.xi c)

/-- **Every slot's destination word is sign-extended** from the sign bit. -/
def Extended (d : O.Data) : Prop :=
  ∀ i < 2 ^ block.logCapacity, SignExtended block.signBit (block.records d i).rd

end SignExtBlock

variable {O : OracleBundle} {In : Type}

/-- **The comparison draw** of a division block. The verifier draws `τ, ξ, α, β`.
From records that pass the comparison and true carried claims, the comparison claim holds at
every draw; from a failing record it holds with probability at most `(m + 7)/|F|`.
`crates/binary-jolt-verifier/src/bitz/sparse.rs:739-769`,
`crates/binary-jolt-verifier/src/bitz/sparse.rs:400` (loss `m + 7`) -/
def comparisonDrawStage (block : ComparisonBlock O) (Carry : In → O.Data → Prop) :
    Stage O In (WithValue In block.Draws) :=
  drawStage block.Draws (fun x d => block.Passes d ∧ Carry x d)
    (fun y d => block.ClaimHolds d y.value ∧ Carry y.claims d)
    (((block.logCapacity + 7 : ℕ) : ℝ≥0∞) / (Fintype.card F128 : ℝ≥0∞))

/-- **The sign-extension draw** of a W block. The verifier draws `τ, ξ`; the zero claim on
`RdOut` holds at every draw when every destination word is sign-extended, and otherwise with
probability at most `(m + 6)/|F|`.
`crates/binary-jolt-verifier/src/bitz/sparse.rs:804-816`,
`crates/binary-jolt-verifier/src/bitz/sparse.rs:423` (loss `m + 6`) -/
def signExtDrawStage (block : SignExtBlock O) (Carry : In → O.Data → Prop) :
    Stage O In (WithValue In block.Draws) :=
  drawStage block.Draws (fun x d => block.Extended d ∧ Carry x d)
    (fun y d => block.claim d y.value = 0 ∧ Carry y.claims d)
    (((block.logCapacity + 6 : ℕ) : ℝ≥0∞) / (Fintype.card F128 : ℝ≥0∞))

end BinaryJoltQed.Piop.Stages.M
