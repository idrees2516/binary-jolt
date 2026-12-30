import BinaryJoltQed.Piop.Integer.Records.Proofs.Sparse.Bounds
import BinaryJoltQed.Piop.Stages.HostedBatch
import BinaryJoltQed.Piop.Stages.M.Front.Cert

/-!
# The sparse decoder member of `spartan.outer`

The integer front leaves, for each `REM` or `REMW` block of the reserved M table, two *decoder
pieces*: claims `v_Q = ∑_{i,t} ω_Q(i, t) Q_i[t]` and `v_G = ∑_{i,t} ω_G(i, t) G_i[t]` on the
quotient `Q_i` and the gap `G_i` of the packed advice word `W̄_i` of record `i` at its position
`k_i`, with public weights `ω_Q`, `ω_G`
(`crates/binary-jolt-verifier/src/bitz/front.rs::IntegerFront`, field `decoder`). For a
position below the width `w` of the block, `Q_i = ⌊W̄_i / 2^{k_i}⌋` and `G_i = W̄_i mod 2^{k_i}`;
for `k_i ≥ w`, as at the positions `32 ≤ k < 64` of `REMW`, both pieces are zero
(`split_packed`, `crates/binary-jolt-arith/src/integer/view.rs:193-206`). The verifier
closes them in `spartan.outer`, in two steps.

* **The draw.** In the sparse prologue the verifier draws one coefficient per piece, `c_Q` then
  `c_G` (`crates/binary-jolt-verifier/src/bitz/sparse.rs:772-789`), and the member's input claim
  is `c_Q v_Q + c_G v_G` (lines 776-778, `decoder_claim` at lines 142-151).
* **The member.** The outer batch hosts a Sum-check over the bit point `t` (`log w` variables, 5
  for `REMW` and 6 for `REM`), the position point `k` (6 variables) and the record point `i`
  (`ℓ` variables, the block's capacity exponent), bound in that order, of
  `K(i, t, k) W̄_i[t] D₀(i, k_lo) D₁(i, k_hi)`, where `K` is the public kernel
  `[k < w]([t ≥ k] ω̄_Q(i, t − k) + [t < k] ω̄_G(i, t))` of the coefficient-weighted weights and
  `D₀`, `D₁` are the one-hot chunks of the position (`decoderMember`). Its degrees are
  `[2; log w] ++ [2; 6] ++ [4; ℓ]` (`EndpointValues::degrees`, `sparse.rs:89-101`). After the
  rounds the prover sends the three endpoint values `[W̄, D₀, D₁]` at the member's point, and the
  verifier's term is `K(r) · W̄ · D₀ · D₁` (`SparseMember::terminal_in`, `sparse.rs:633-643`;
  the kernel at a point is `DecoderWeights::evaluate`,
  `crates/binary-jolt-verifier/src/bitz/sparse/decoder.rs:60-87`).

The member is one hosted group of one member, `decoderGroup`, whose window is all its rounds, so
that `hostExtend` places it at the tail of the outer batch. It has `log w + 6 + ℓ` rounds, which
may exceed the native `6 + t`; nothing here subtracts rounds.

In Rust the prologue is one phase: one grinding check priced by the largest loss of the phase,
then, for each reserved M block in opcode order, the comparison draws `τ, ξ, α, β`, the decoder
coefficients and the sign-extension draws `τ, ξ`
(`crates/binary-jolt-verifier/src/bitz/sparse.rs:677-825`), then the auxiliary coefficients
(`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs:409-449`). The decoder part of
the loss is `1` (`SparseGeometry::new`, `sparse.rs:391`). Here the decoder draw is its own stage,
`decoderDrawStage`, with error `1 / |F|`.

The member's polynomial is the one that `Records.SparseProof.decoder_bound` gives: its value at
every point is the summand of `decoderMember`, and its degree in each variable is at most the
member's degree there.

## Main definitions

* `DecoderBlock`: a `REM` or `REMW` block, its capacity exponent and its records.
* `DecoderInput`, `DecoderInput.Holds`: the two pieces of the block, and their truth.
* `DecoderBlock.pieces`, `DecoderBlock.claim`, `DecoderBlock.SumHolds`: the pieces with their
  coefficients, the member's input claim, and its truth.
* `DecoderBlock.member`, `DecoderBlock.poly`, `DecoderBlock.terminal`: the member's data, its
  polynomial and the verifier's term.
* `DecoderOutput`, `DecoderBlock.EndpointsHold`: the endpoint values at the member's point.
* `decoderDrawStage`: the draw of the two coefficients.
* `decoderGroup`: the member as a hosted group.
* `decoderPart`: the part that each piece projects, the quotient then the gap.
* `DecoderHandoff`: the front's decoder claims are the blocks' pieces (proved in `Handoff.lean`).

## Main statements

* `DecoderBlock.member_register`: the member registers its endpoint values at the block's live
  count, as Rust's `register` does.

`DecoderCert.lean` proves the certificate of the draw and the member facts.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive
open BinaryJoltQed.Piop.Integer
open BinaryJoltQed.Piop.Integer.Records (MOpcode MRecord DecoderPart DecoderPiece
  HostedMemberData decoderMember decoderProjection decoderBitVariables dummyRecord)
open BinaryJoltQed.Verifier.Transcript (F128)
open scoped ENNReal

/-- **A decoder block**: a reserved `REM` or `REMW` block with `2 ^ logCapacity` slots, its live
count, and its records as read from the committed data. Rust visits each decoder block of the
layout once, in opcode order (`crates/binary-jolt-verifier/src/bitz/sparse.rs:713-802`), and keeps
the layout's live count in `MemberBlock::records`
(`crates/binary-jolt-verifier/src/bitz/sparse.rs:297-322`). -/
structure DecoderBlock (O : OracleBundle) where
  /-- The opcode, `REM` or `REMW`. -/
  op : MOpcode
  /-- The opcode has a decoder: its class is the signed remainder. -/
  rem : op.shape = .rem
  /-- The capacity exponent `ℓ` of the block. -/
  logCapacity : ℕ
  /-- The number of live records. The registered advice claim reads the committed advice bits of
  the live records only (`live_weight`,
  `crates/binary-jolt-verifier/src/bitz/sparse/endpoints.rs:22-45`). -/
  live : ℕ
  /-- The records of the block, from the committed data; slot `i` is record `i`. -/
  records : O.Data → ℕ → MRecord

/-- The part that piece `j` of a block projects: piece `0` is the quotient and piece `1` the
gap, the order of the front's inventory
(`crates/binary-jolt-verifier/src/bitz/leaves.rs::BoundLeaves::split_decoder`). -/
def decoderPart : Fin 2 → DecoderPart :=
  ![.quotient, .gap]

/-- **The two decoder pieces of a block** as the front leaves them: for piece `j` (`0` the
quotient, `1` the gap) the public weight `ω_j(i, t)` of bit `t` of record `i`, and the claimed
value `v_j`. `crates/binary-jolt-verifier/src/bitz/leaves.rs::BoundPiece` -/
structure DecoderInput where
  /-- The weight of each piece. -/
  weight : Fin 2 → ℕ → ℕ → F128
  /-- The claimed value of each piece. -/
  value : Fin 2 → F128

variable {O : OracleBundle} (B : DecoderBlock O)

namespace DecoderBlock

/-- Piece `j` of the input as a decoder piece of the block's opcode. -/
def piece (x : DecoderInput) (j : Fin 2) : DecoderPiece :=
  ⟨B.op, decoderPart j, x.weight j⟩

end DecoderBlock

/-- **The pieces are true**: each claimed value is the weighted sum of the bits of the quotient or
the gap of the block's records, `v_j = ∑_{i < 2^ℓ} ∑_{t < w} ω_j(i, t) · bit t`
(`decoderProjection`). -/
def DecoderInput.Holds (x : DecoderInput) (d : O.Data) : Prop :=
  ∀ j, x.value j = decoderProjection B.op B.logCapacity (B.records d) (B.piece x j)

namespace DecoderBlock

/-- **The pieces with their coefficients**: the quotient piece, then the gap piece, each with its
coefficient `c_j` and claimed value `v_j`, in Rust's order of draws
(`crates/binary-jolt-verifier/src/bitz/sparse.rs:776-789`). -/
def pieces (x : WithValue DecoderInput (Fin 2 → F128)) : List (DecoderPiece × F128 × F128) :=
  [0, 1].map fun j => (B.piece x.claims j, x.value j, x.claims.value j)

/-- **The member's input claim** `c_Q v_Q + c_G v_G`
(`crates/binary-jolt-verifier/src/bitz/sparse.rs:777-779`). -/
def claim (x : WithValue DecoderInput (Fin 2 → F128)) : F128 :=
  ((B.pieces x).map fun p => p.2.1 * p.2.2).sum

/-- **The member's input claim is true**: it is `c_Q p_Q + c_G p_G` for the true projections
`p_j` of the block's records. -/
def SumHolds (x : WithValue DecoderInput (Fin 2 → F128)) (d : O.Data) : Prop :=
  B.claim x =
    ((B.pieces x).map fun p => p.2.1 * decoderProjection B.op B.logCapacity (B.records d) p.1).sum

/-- The number of rounds of the member, `log w + 6 + ℓ`: the bit, position and record variables
(`crates/binary-jolt-verifier/src/bitz/sparse.rs:89-101`). -/
abbrev rounds : ℕ :=
  decoderBitVariables B.op + 6 + B.logCapacity

/-- **The member's degree schedule** `[2; log w] ++ [2; 6] ++ [4; ℓ]`
(`crates/binary-jolt-verifier/src/bitz/sparse.rs:93`). -/
def degree (j : Fin B.rounds) : ℕ :=
  if j.val < decoderBitVariables B.op + 6 then 2 else 4

/-- **The member's data** on the records of `d`: summand, endpoints, terminal, and the
registration of its endpoint values at the block's live count (`decoderMember`). Rust registers
the masked advice value over the live prefix of the records, then the two position digits
(`crates/binary-jolt-verifier/src/bitz/sparse/endpoints.rs:224-238`). -/
def member (x : WithValue DecoderInput (Fin 2 → F128)) (d : O.Data) : HostedMemberData :=
  decoderMember B.op B.logCapacity (B.records d) (B.pieces x) B.live

/-- **The member registers its endpoint values at the block's live count**: the masked advice
value at the bit point and the live prefix of the records, then the two position digits, as Rust's
`register` does with `MemberBlock::records`
(`crates/binary-jolt-verifier/src/bitz/sparse/endpoints.rs:224-238`). -/
theorem member_register (x : WithValue DecoderInput (Fin 2 → F128)) (d : O.Data) :
    (B.member x d).register = Records.registerDecoder (logCapacity := B.logCapacity)
      (bitVariables := decoderBitVariables B.op) B.op B.live :=
  rfl

/-- **The member's polynomial**: its value at every point is the summand of `decoderMember`, and
it has degree at most `degree j` in variable `j` (`Records.SparseProof.decoder_bound`). -/
def poly (x : WithValue DecoderInput (Fin 2 → F128)) (d : O.Data) :
    MvPolynomial (Fin B.rounds) F128 :=
  Classical.choose
    (Records.SparseProof.decoder_bound B.op B.logCapacity (B.records d) B.live
      (B.pieces x))

/-- **The verifier's term** at the member's point from the three endpoint values `[W̄, D₀, D₁]`:
`K(r) · W̄ · D₀ · D₁`, with the public kernel `K` of the weighted pieces. The kernel does not
read the records (`crates/binary-jolt-verifier/src/bitz/sparse.rs:633-643`). -/
def terminal (x : WithValue DecoderInput (Fin 2 → F128)) (r : Fin B.rounds → F128)
    (values : Fin 3 → F128) : F128 :=
  (decoderMember B.op B.logCapacity (fun _ => dummyRecord B.op) (B.pieces x)).terminal r values

end DecoderBlock

/-- **The output claims of the decoder member**: its input claims, its point (the last
`log w + 6 + ℓ` coordinates of the outer point) and the three endpoint values `[W̄, D₀, D₁]`
(`crates/binary-jolt-verifier/src/bitz/sparse.rs::EndpointValues`, variant `Decoder`). -/
structure DecoderOutput where
  /-- The pieces and the coefficients. -/
  input : WithValue DecoderInput (Fin 2 → F128)
  /-- The member's point. -/
  point : Fin B.rounds → F128
  /-- The endpoint values `[W̄, D₀, D₁]`. -/
  values : Fin 3 → F128

/-- **The endpoint values are true**: they are the extensions, at the member's point, of the
truncated advice bits `W̄_i[t]` and of the two one-hot chunks of the position. The verifier
registers them as pending claims on the committed advice and position cells
(`crates/binary-jolt-verifier/src/bitz/sparse.rs:832-860`). -/
def DecoderBlock.EndpointsHold (y : DecoderOutput B) (d : O.Data) : Prop :=
  y.values = (B.member y.input d).endpoints y.point

/-- **The draw of the decoder coefficients** `c : Fin 2 → F`, from the input claims, whose pieces
`proj` reads, and claims `Q` that the draw does not touch. The claim after the draw is the
member's input claim. From false pieces the draw makes it true with probability at most
`1 / |F|`: the gap `∑_j c_j (v_j − p_j)` is affine in `c`.
`crates/binary-jolt-verifier/src/bitz/sparse.rs:772-789` -/
def decoderDrawStage {I : Type} (proj : I → DecoderInput) (Q : I → O.Data → Prop) :
    Stage O I (WithValue I (Fin 2 → F128)) :=
  drawStage (Fin 2 → F128) (fun x d => (proj x).Holds B d ∧ Q x d)
    (fun y d => B.SumHolds ⟨proj y.claims, y.value⟩ d ∧ Q y.claims d)
    (Fintype.card F128 : ℝ≥0∞)⁻¹

/-- **The decoder member as a hosted group** of one member, on all of its `log w + 6 + ℓ` rounds,
with the degree schedule `[2; log w] ++ [2; 6] ++ [4; ℓ]`. Its input claim is `c_Q v_Q + c_G v_G`;
the prover sends `[W̄, D₀, D₁]`; the term is `K(r) · W̄ · D₀ · D₁`; the output claim is that the
sent values are the extensions of the records' advice and position at the member's point. The
member does not defer its terminal.
`crates/binary-jolt-verifier/src/bitz/sparse.rs::SparseHost` (lines 544-569) -/
def decoderGroup : HostedGroup O (WithValue DecoderInput (Fin 2 → F128)) (DecoderOutput B) where
  Member := Unit
  rounds := B.rounds
  window _ := .full
  degree := B.degree
  degree_pos j := by unfold DecoderBlock.degree; split <;> omega
  deferred := none
  SentOut := Fin 3 → F128
  claim x _ := B.claim x
  term x r sent _ := B.terminal x r sent
  makeOutput x r _ sent _ := ⟨x, r, sent⟩
  summand x d _ := B.poly x d
  honestSent x r d := (B.member x d).endpoints r
  Pre := B.SumHolds
  Post := B.EndpointsHold

/-- **The front's decoder claims are the blocks' pieces.** For a family of
decoder blocks on the data after the front, with the pieces `inputOf i split` that the verifier
reads from the front's split for block `i`: the front's decoder claims on the logical record bits
all hold exactly when every block's pieces hold on its records. The records layer proves this
handoff on its sparse plan (`Records.ExponentHandoff`, `Records.ExponentWeights`), and
`Integer.configured_routing` transports it to the configured front `IntegerStage`. `Handoff.lean`
proves it for the decoder class blocks, with the pieces read from the split, from the decoder part
of that transport (`Rv64imContext.decoderHandoff_rv64im`, through `DecoderRouting`, which
`Rv64imContext.decoderRouting` proves for every context).
`crates/binary-jolt-verifier/src/bitz/leaves.rs::BoundLeaves::split_decoder`,
`crates/binary-jolt-verifier/src/bitz/sparse.rs:713-736` -/
def DecoderHandoff (ctx : Rv64imContext) {ι : Type} (blocks : ι → DecoderBlock ctx.front.extended)
    (inputOf : ι → ctx.front.Split → DecoderInput) : Prop :=
  ∀ split d, (∀ claim ∈ (ctx.front.claims split).decoder, claim.Holds (ctx.front.bits d.1)) ↔
    ∀ i, (inputOf i split).Holds (blocks i) d

end BinaryJoltQed.Piop.Stages
