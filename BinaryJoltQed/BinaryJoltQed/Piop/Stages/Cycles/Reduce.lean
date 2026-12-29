import BinaryJoltQed.Piop.Stages.Cycles.Defs

/-!
# The final cycle reduction `reduce.cycles` as a draw and a batch

`reduce.cycles` receives the claims that the earlier stages leave about tables read from the
trace, each at its own point, and the mirror identities of the one-hot chunks, and reduces all of
them to the values `C = Trace(r₆, ·)` of the trace columns at one cycle point `r₆`.

The input claims (`CycleInputClaims`), with the stage that leaves each (Rust gathers them in
`crates/binary-jolt-verifier/src/stages/reduce/cycles/verify.rs::from_upstream`, lines
171-279, and the family claims in `draw_family`, lines 284-313):

* from `memory.bytecode`, the bytecode address claim `z_bc` (`bytecodeAddressSum`) at the
  address point `a_bc` and the cycle points `r₃, r₄, r₅`, with the folds `h₀, …, h₄`;
* from `memory.read`, the RAM address claim `ramRa_read = RamRa(a_ram, r₄)`;
* from `memory.value`, the RAM address claim `ramRa_val = RamRa(a_ram, r₅)` and the increment
  claim `Inc(x_{s,0:6}, r₅)`;
* from `router.cycles`, the router claims `VariantBits(x_{s,0:10}, r₃)`, `Pos₀(x_{s,6:9}, r₃)`,
  `Pos₁(x_{s,9:12}, r₃)` and `ShouldBranch(r₃)`, and among the added column claims `v_i` the
  IncLink and straddle claims;
* after the `router.cycles` batch, when the program has integer arithmetic, the bridge claim,
  another added column claim
  (`crates/binary-jolt-verifier/src/verifier/lanes.rs::read_cycles`, lines 692-795, passed at
  `crates/binary-jolt-verifier/src/verifier/reduce.rs:38`). The integer arithmetic proofs
  (BitZ: proofs over prime fields that end at weighted claims on trace words) read some committed
  trace columns that no router claim covers; the bridge claim is a random combination of those
  reads and of the bigint increment column at `r₃`;
* from the integer, arithmetic, binary, Keccak, bigint and port family records, the tensor claims
  `t_i`, which include the deferred Keccak values
  (`crates/binary-jolt-verifier/src/verifier/reduce.rs::family_claims`, lines 80-137). No stage
  of `Piop/Stages/` models those families yet, so no modelled stage leaves the tensor claims:
  that is a known gap;
* for each chunk `c` of the mirror set, the mirror identity
  `∑_j eq(r₃, j) Chunk_c(u_c, j) Flip_c(u_c, j) = ∏_p u_{c,p} (1 + u_{c,p})`. Rust tests these
  identities only here, at digit points drawn earlier
  (`crates/binary-jolt-verifier/src/stages/reduce/cycles/chunk_mirror.rs::ChunkMirror`, lines
  20-24). For a RAM chunk of `ramMirrorChunks`, `u_c` is a slice of `a_ram` and the identity is the
  claim `RamMirrorPending` that `memory.read` leaves when `Bits₀` is the committed bit table
  (`ramMirror_iff_pending`). For a bytecode chunk `u_c` is a slice of `a_bc`, drawn by the address
  rounds of `memory.bytecode`, and the identity is the claim `BytecodeMirrorPending` that
  `memory.bytecode` leaves (`bytecodeMirror_iff_pending`, `Memory/BytecodeCycles.lean`). For a `Pos`
  chunk `u_c` is a position slot of `x_s`, drawn by `router.slots`, and the identity is the claim
  `PosMirrorAtCycle` that `router.cycles` binds at `r₃` (`routerCyclesDeferred_post_iff_tailPre`,
  `Router/TailSeam.lean`). The identity at every chunk follows from the claim
  `ChunkMirrorsRestricted` that `router.cycles` leaves at `r₃` from its input claim that every chunk
  is one-hot (`Router/ToTail.lean`).

The block `cycleReduction` is two stages in sequence:

```
protocol
  input x
  run drawn ← fun _ => (cycleDraw view shape).script x
  run y, oracles o ← fun _ => (cycleBatch view shape).stage.script drawn
  output y, oracles o
```

* `x` holds the claimed values of the input claims with their points and folds; `o` is the
  committed data, which the stage passes on unchanged.
* The first `run` is the draw `cycleDraw` of the member coefficients `θ = (δ, κ, γ, μ, γ_F)`
  (`CycleCoefficients`), which combine the input claims into one claim per member: after the
  draw each member's claim is its sum over the `2^logT` cycles (`CycleSumsHold`).
* The second `run` is the batch `cycleBatch` (`Batch.lean`) of the members below over the `logT`
  cycle rounds, every member on all of them, each round of degree
  `D = max(3, 1 + m_bc, 1 + m_ram)` (`cycleDegree`), the largest member degree.
* The output `y` is the claims `C_y = Trace(r₆, y)` and, when the family member defers, the
  family endpoint (`CycleOutputClaims`).

**Notation.**

* `x_{s,a:b}` is coordinates `a` to `b − 1` of the slot point `x_s`.
* `L` fixes `logT` and the chunk widths (`m_bc` bytecode chunks, `m_ram` RAM chunks).
* `view` is the committed table, with `W_T` trace columns `Trace(j, y)` and the committed columns
  `Cells(j, z)`, the trace columns and then the *growth sheets*; the table *grows* when it has
  growth sheets.
* `Bits₀` is sheet 0 of the trace (`tableBits`). The one-hot tables `BcRa`, `RamRa`, the router
  tables `VariantBits`, `Pos₀`, `Pos₁`, `ShouldBranch`, the increment table `Inc` and the digit
  vectors `Chunk_c` of the one-hot chunks are read from it. `T(u, r)` is the extension of a table
  `T` at `(u, r)` (`tableAt`).
* `eq(u, q) = ∏_p (1 + u_p + q_p)`, and
  `next(r, j) = ∑_i (∏_{l<i} r_l (1 + j_l)) (1 + r_i) j_i ∏_{l>i} (1 + r_l + j_l)` is the
  successor weight (`Protocol.next`), which on cycles is `1` when `j = r + 1` and `0` otherwise,
  with no wraparound. The cycle weights of the bytecode read are `E₀ = eq(r₃, ·)`,
  `E₁ = eq(r₄, ·)`, `E₂ = eq(r₅, ·)`, `E₃ = eq(0, ·)` and `E₄ = next(r₃, ·)`.
* `shape` fixes a *mirror set* that contains every chunk wider than one bit (in Rust exactly
  those, `crates/binary-jolt-arith/src/layout.rs::Layout::certified_chunks`, lines 698-706; the
  RAM part is `ramMirrorChunks` of `Memory/Mirror.lean`), the number of added column claims
  and, when a family record is live, the number of tensor claims.
* The input `x` holds the slot point `x_s`, the cycle points `r₃, r₄, r₅`, the address points
  `a_ram`, `a_bc`, the bytecode folds `h₀, …, h₄`, and the claimed values; `u_c` is the
  digit point of chunk `c` (`digitPoint`).
* `Chunk_c(u, j)` is the digit vector of chunk `c` at cycle `j` read at the digit point `u`
  (`chunkValueAt`), and `Flip_c(u, ·) = Chunk_c(1 + u, ·)` is the same chunk read at the
  complemented digit point `1 + u` (`flippedChunkValueAt`). On a one-hot chunk
  `∑_j eq(r₃, j) Chunk_c(u, j) Flip_c(u, j) = ∏_p u_p (1 + u_p)`, which the mirror member tests.
  `Chunk_c(u, C)` and `Flip_c(u, C)` are the same reads from sheet 0 of the column values `C`.

**The members** (`CycleBatchMember`), with their claims after the draw, their terms
`term_m(r₆, C)` at `r₆` from the sent column values `C` (`CycleBatchMember.claim`,
`CycleBatchMember.term`) and the degree of their summands in each cycle variable:

* bytecode read: `z_bc`, term `(∑_ℓ h_ℓ E_ℓ(r₆)) ∏_c Chunk_c(u_c, C)` over the bytecode chunks,
  degree `m_bc + 1`;
* RAM address: `γ₀ ramRa_read + γ₁ ramRa_val`, term
  `(γ₀ eq(r₄, r₆) + γ₁ eq(r₅, r₆)) ∏_c Chunk_c(u_c, C)` over the RAM chunks, degree `m_ram + 1`;
* bits reduction: the `δ`-combination of the router and increment claims with the digit-zero
  corrections of `Pos₀` and `Pos₁`, plus `∑_i κ_i v_i` over the added column claims; its term is
  linear in `C`, degree 2;
* chunk mirror: `∑_k μ_k ∏_p u_{c_k,p} (1 + u_{c_k,p})`, term
  `eq(r₃, r₆) ∑_k μ_k Chunk_{c_k}(u_{c_k}, C) Flip_{c_k}(u_{c_k}, C)`, degree 3;
* family, present only when a family record is live: `∑_i γ_{F,i} t_i` over the tensor claims,
  term `∑_i γ_{F,i} ∑_y ω̂_i(r₆, y) C_y`, degree 2.

When the table grows, the family's term reads growth columns, which `C` does not hold: the family
member *defers* (`cycleDeferred`). The verifier then skips the terminal check and outputs the
residual `v' − ∑_{m ≠ F} β_m term_m(r₆, C)` as the family endpoint, which `open.columns` proves
equal to `β_F` times the family's value at `r₆`.

**Pass-through.** The family's tensor claims and coefficients `γ_F` pass into the endpoint; no
input claim passes through unchanged otherwise.

**The error** is `(2 + logT · D) / |F|` (`cycleReductionStage_errBound`): `1 / |F|` at `θ`,
`1 / |F|` at the batching coefficients and `D / |F|` at each round.

## Main definitions

* `cycleDegree`, `tableBits`, `CycleCoefficients`, `CycleBatchMember`: the round degree, `Bits₀`,
  the draw `θ` and the members, with their claims, terms and polynomials.
* `CycleCoefficients.Tuple`, `.equiv`: `θ` as the tuple of vectors that the verifier samples.
* `bytecodeWeight`, `ramWeight`, `chunkTable`, `flipTable`, `columnTable`: the cycle tables whose
  products are the members' polynomials.
* `bytecodeAddressSum`, `mirrorSum`, `CycleInputClaims`, `CycleSumsHold`, `CycleOutputClaims`:
  the input claims, the claims after the draw and the output claims.
* `cycleDeferred`, `familyWeight`: the deferred member and the family's batching coefficient.
* `cycleDraw`, `cycleBatch`, `cycleReductionStage`, `cycleReduction`, `cycleTranscript`: the
  draw, the batch, the stage, its block and its transcript.

## Main statements

* `cycleDegree_eq`: `D` is the degree of the verifier's model.
* `CycleBatchMember.sum_univ`: a sum over the members is the sum of the native
  terms and, when a family record is live, the family term.
* `cycleReductionStage_pre`, `cycleReductionStage_post`: the stage's input and output claims.
* `cycleReductionStage_errBound`: the stage's error.
* `cycleReduction_eq_script`: the block is the script of the stage, by `rfl`.
* `eval_cycleReduction`: the verifier's checks on a full transcript, in transcript order.

`Cycles/Defs.lean` states the records and `Cycles/Tables.lean` the table identities that the
members need; `Cycles/ReduceCert.lean` certifies the stage (`cycleReductionStage_cert`).

## Implementation notes

Rust draws the member coefficients one scalar at a time, `δ` and `κ`, then `γ`, then `μ`
(`crates/binary-jolt-verifier/src/stages/reduce/cycles/mod.rs::draw_challenges`, lines 98-115), then
`γ_F` (`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/hosted.rs::FamilyMember::bind`,
lines 110-142); no prover message falls between them, so one uniform draw of `θ` has their
distribution. `κ` holds the coefficient of the IncLink claim (the sixth bits coefficient when `Inc`
is linked), of the bridge claim and of the straddle claims
(`crates/binary-jolt-verifier/src/stages/reduce/cycles/bits_reduction.rs:406-436`). Rust's family
input terms are the tensor claims and then the deferred Keccak values
(`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/hosted.rs::FamilyMember::input_terms`,
lines 187-193), and `bind` draws their coefficients interleaved by a draw schedule (lines 124-131);
here the deferred Keccak values are among the tensor claims `t_i`, with one coefficient of `γ_F`
each, and since the coefficients are independent and uniform the draw order does not change their
distribution. The family claims that Rust receives before these draws
(`crates/binary-jolt-verifier/src/stages/reduce/cycles/verify.rs::draw_family`, lines 284-313) are
part of the input `x`. Rust hosts the family member in the engine
(`crates/binary-jolt-verifier/src/stages/engine.rs::verify`, lines 684-810): its terminal returns
`None` when `FamilyMember::defers_columns` holds
(`crates/binary-jolt-verifier/src/stages/reduce/cycles/verify.rs::FamilyHost::terminal`, lines
441-453), and the engine then writes the residual in place of the terminal check
(`crates/binary-jolt-verifier/src/stages/engine.rs::verify`, lines 766-796). Rust's output `Reduced`
(`crates/binary-jolt-verifier/src/stages/reduce/cycles/verify.rs::Reduced`, lines 344-349) also
carries every member's output points; they are functions of `r₆` and the input points, so
`CycleOutputClaims` keeps only `r₆`.

## References

* `crates/binary-jolt-verifier/src/stages/reduce/cycles/verify.rs::verify_in` (lines 353-371)
  and `verify_drawn` (lines 375-414).
* `crates/binary-jolt-verifier/src/stages/reduce/cycles/family/hosted.rs::FamilyMember::defer`
  (lines 279-298), the family endpoint `Deferred` (lines 31-36).
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive Interaction OracleComp
open BinaryJoltQed.Protocol BinaryJoltQed.Verifier BinaryJoltQed.Verifier.Transcript
open scoped ENNReal Interactive.Choreo.ProtocolNotation

variable {L : StageLayout} {O : OracleBundle} (view : TableView L O)
  (shape : CycleBatchShape L)

/-- **The degree `D` of the rounds**: `D = max(3, 1 + m_bc, 1 + m_ram)`. The bytecode read member
multiplies one factor per bytecode chunk with a cycle weight, the RAM address member one factor
per RAM chunk with a cycle weight; the family member has degree two, the bits reduction two and
the chunk mirror three. The member degrees are
`crates/binary-jolt-verifier/src/claims/bytecode_read.rs:763-765` (`chunks + 1`),
`crates/binary-jolt-verifier/src/claims/ram/ra_product.rs:63-65` (`chunks + 1`),
`crates/binary-jolt-verifier/src/claims/bits_reduction.rs:198-200` (2),
`crates/binary-jolt-verifier/src/claims/chunk_mirror.rs:101-103` (3) and
`crates/binary-jolt-verifier/src/stages/reduce/cycles/family.rs:34` (`FAMILY_DEGREE = 2`); the
engine reads the degree of each round from the batch's degree schedule at
`crates/binary-jolt-verifier/src/stages/engine.rs:734`. -/
abbrev cycleDegree (L : StageLayout) : ℕ :=
  max 3 (max (1 + L.widths.bytecode.length) (1 + L.widths.ram.length))

/-- `cycleDegree` is the degree of the final Sum-check in the verifier's model. -/
theorem cycleDegree_eq (L : StageLayout) :
    cycleDegree L = Verifier.Stages.Reduce.Cycles.degreeFor L.widths :=
  rfl

/-- The table `Bits₀`: `Bits₀(j, y)` is column `y` of sheet 0 of the trace at cycle `j`. -/
def tableBits (d : O.Data) : Fin (2 ^ L.logT) → Fin 256 → F128 :=
  fun j => sheetZero (view.traceRow d j)

/-- **The member coefficients** that the verifier draws before the batch.
`crates/binary-jolt-verifier/src/stages/reduce/cycles/mod.rs::draw_challenges` (lines 98-115),
`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/hosted.rs::FamilyMember::bind`
(lines 110-142) -/
structure CycleCoefficients (shape : CycleBatchShape L) where
  /-- `δ`, for the five column claims of the bits reduction. -/
  δ : Fin 5 → F128
  /-- `κ`, for the added column claims: IncLink, the bridge claim and the straddle claims. -/
  κ : Fin shape.addedCount → F128
  /-- `γ`, for the RAM address claims at `r₄` and `r₅`. -/
  γ : Fin 2 → F128
  /-- `μ`, for the chunks of the mirror set. -/
  μ : Fin shape.mirror.chunks.card → F128
  /-- `γ_F`, for the tensor claims of the family member, the deferred Keccak values included. -/
  γF : Fin (familySize shape) → F128

/-- The member coefficients as one tuple `(δ, κ, γ, μ, γ_F)`, the form in which they are drawn
uniformly. -/
abbrev CycleCoefficients.Tuple : Type :=
  (Fin 5 → F128) × (Fin shape.addedCount → F128) × (Fin 2 → F128) ×
    (Fin shape.mirror.chunks.card → F128) × (Fin (familySize shape) → F128)

/-- The member coefficients are the tuple `(δ, κ, γ, μ, γ_F)`. -/
def CycleCoefficients.equiv : CycleCoefficients.Tuple shape ≃ CycleCoefficients shape where
  toFun c := ⟨c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2⟩
  invFun θ := (θ.δ, θ.κ, θ.γ, θ.μ, θ.γF)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The verifier draws `θ` uniformly. -/
instance : SampleableType (CycleCoefficients shape) :=
  .ofEquiv (CycleCoefficients.equiv shape)

/-! ## The cycle tables -/

variable {view shape} in
/-- **The cycle weight of the bytecode read**, `W_bc(j) = h₀ eq(r₃, j) + h₁ eq(r₄, j) +
h₂ eq(r₅, j) + h₃ eq(0, j) + h₄ next(r₃, j)`: the cycle weights `E_ℓ` with the folds `h_ℓ`.
`crates/binary-jolt-verifier/src/stages/reduce/cycles/bytecode_read_cycle.rs::BytecodeReadCycle` -/
def bytecodeWeight (x : CycleInput view shape) (j : Fin (2 ^ L.logT)) : F128 :=
  x.base.folds[0] * Protocol.eq (pointOf x.base.r₃) (Protocol.bits j) +
    x.base.folds[1] * Protocol.eq (pointOf x.base.r₄) (Protocol.bits j) +
    x.base.folds[2] * Protocol.eq (pointOf x.base.r₅) (Protocol.bits j) +
    x.base.folds[3] * Protocol.eq (fun _ => (0 : F128)) (Protocol.bits j) +
    x.base.folds[4] * Protocol.next (pointOf x.base.r₃) (Protocol.bits j)

variable {view shape} in
/-- **The cycle weight of the RAM address member**, `γ₀ eq(r₄, j) + γ₁ eq(r₅, j)`.
`crates/binary-jolt-verifier/src/stages/reduce/cycles/ram_ra_product.rs::RamRaProduct` -/
def ramWeight (x : CycleInput view shape) (γ : Fin 2 → F128) (j : Fin (2 ^ L.logT)) :
    F128 :=
  γ 0 * Protocol.eq (pointOf x.base.r₄) (Protocol.bits j) +
    γ 1 * Protocol.eq (pointOf x.base.r₅) (Protocol.bits j)

/-- The chunk read `Chunk_c(u, j)` of chunk `c` at the digit point `u` on the trace row of cycle
`j`. -/
def chunkTable (d : O.Data) (c : Fin (Layout.constraintChunks L.widths).length)
    (u : Fin (digitWidth L.widths c) → F128) (j : Fin (2 ^ L.logT)) : F128 :=
  chunkValueAt L.widths (tableBits view d j) c u

/-- The flipped chunk read `Flip_c(u, j)` on the trace row of cycle `j`. -/
def flipTable (d : O.Data) (c : Fin (Layout.constraintChunks L.widths).length)
    (u : Fin (digitWidth L.widths c) → F128) (j : Fin (2 ^ L.logT)) : F128 :=
  flippedChunkValueAt L.widths (tableBits view d j) c u

/-- The combination `∑_y a_y Trace(j, y)` of the trace columns on the row of cycle `j`. -/
def columnTable (d : O.Data) (a : Fin view.traceColumns → F128) (j : Fin (2 ^ L.logT)) :
    F128 :=
  ∑ y, a y * view.traceRow d j y

/-- **The members of the batch**, in the order of their batching coefficients; `live` says whether a
family record is live, and the family member exists only then.
`crates/binary-jolt-verifier/src/stages/reduce/cycles/verify.rs::Prepared::inputs` (lines 483-541)
gathers the native claims in this order, and
`crates/binary-jolt-verifier/src/stages/engine.rs::verify` appends the hosted family claim after
them (lines 711-713). -/
inductive CycleBatchMember (live : Bool)
  /-- The bytecode read-cycle member, for the bytecode address claim. -/
  | bytecodeRead
  /-- The RAM address-product member, for the RAM address claims at `r₄` and `r₅`. -/
  | ramAddress
  /-- The bits-reduction member, for the column claims. -/
  | bitsReduction
  /-- The chunk-mirror member, for the mirror identities. -/
  | chunkMirror
  /-- The joint family member, for the tensor claims. -/
  | family (present : live = true)
  deriving DecidableEq

namespace CycleBatchMember

/-- The members form a finite type: the native members, and the family when it
is live. -/
instance (live : Bool) : Fintype (CycleBatchMember live) where
  elems := if h : live = true then
      {bytecodeRead, ramAddress, bitsReduction, chunkMirror, family h}
    else {bytecodeRead, ramAddress, bitsReduction, chunkMirror}
  complete m := by cases m <;> split <;> simp_all

/-- A sum over the members is the sum of the native terms and, when a family record is live, the
family term. -/
theorem sum_univ {live : Bool} (f : CycleBatchMember live → F128) :
    ∑ m, f m = f bytecodeRead + f ramAddress + f bitsReduction + f chunkMirror +
      if h : live = true then f (family h) else 0 := by
  cases live
  · change ∑ m ∈ {bytecodeRead, ramAddress, bitsReduction, chunkMirror}, f m = _
    simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self,
      not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, add_assoc, Bool.false_eq_true,
      ↓reduceDIte, add_zero]
  · change ∑ m ∈ {bytecodeRead, ramAddress, bitsReduction, chunkMirror, family rfl}, f m = _
    simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self,
      not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, add_assoc, ↓reduceDIte]

variable {view shape} {live : Bool}

/-- **The claim of each member after the draw**, from the input `x` and the coefficients `θ`.
* bytecode read: the bytecode address claim `z_bc`;
* RAM address: `γ₀ ramRa_read + γ₁ ramRa_val`;
* bits reduction: `δ₀ VariantBits + δ₁ Pos₀ + δ₂ Pos₁ + δ₃ ShouldBranch + δ₄ Inc`, plus the
  digit-zero corrections `δ₁ eq(x_{s,6:9}, 0) + δ₂ eq(x_{s,9:12}, 0)`, plus `∑_i κ_i v_i`;
* chunk mirror: `∑_k μ_k ∏_p u_{c_k,p} (1 + u_{c_k,p})` over the chunks `c_k` of the mirror set;
* family: `∑_i γ_{F,i} t_i` over the tensor claims.

The tables `Pos₀`, `Pos₁` restore digit zero as one plus the sum of the stored digits, so the
correction `eq(u, 0)` makes each position claim a linear form in the stored digits, since adding
and subtracting agree in characteristic two. The verifier computes the corrections at
`crates/binary-jolt-verifier/src/stages/reduce/cycles/bits_reduction.rs:112-143` and adds them
to the claim at `crates/binary-jolt-verifier/src/claims/bits_reduction.rs:258-262`. -/
def claim (x : CycleInput view shape) (θ : CycleCoefficients shape) :
    CycleBatchMember live → F128
  | bytecodeRead => x.base.claims.addressClaim
  | ramAddress => θ.γ 0 * x.base.claims.ramRaRead + θ.γ 1 * x.base.claims.ramRaVal
  | bitsReduction =>
    θ.δ 0 * x.base.claims.variantBits + θ.δ 1 * x.base.claims.posRa0 +
      θ.δ 2 * x.base.claims.posRa1 + θ.δ 3 * x.base.claims.shouldBranch +
      θ.δ 4 * x.base.claims.inc +
      θ.δ 1 * Protocol.eq (EvalContext.slice (pointOf x.base.x) 6 3) (fun _ => 0) +
      θ.δ 2 * Protocol.eq (EvalContext.slice (pointOf x.base.x) 9 3) (fun _ => 0) +
      ∑ i, θ.κ i * (x.added i).value
  | chunkMirror => ∑ k, θ.μ k *
      ∏ p, digitPoint x.base (mirrorIndex shape.mirror k) p *
        (1 + digitPoint x.base (mirrorIndex shape.mirror k) p)
  | family _ => ∑ i, θ.γF i * (x.family i).value

/-- **The term of each member** at `r₆` from the column values `C`, as the verifier computes it;
`Chunk_c(u, C)` reads chunk `c` at the digit point `u` from sheet 0 of `C`, and
`Flip_c(u, C) = Chunk_c(1 + u, C)` reads it at the complemented point (`flippedChunkValueAt`).
* bytecode read: `(h₀ eq(r₃, r₆) + h₁ eq(r₄, r₆) + h₂ eq(r₅, r₆) + h₃ eq(0, r₆) +
  h₄ next(r₃, r₆)) ∏_c Chunk_c(u_c, C)` over the bytecode chunks;
* RAM address: `(γ₀ eq(r₄, r₆) + γ₁ eq(r₅, r₆)) ∏_c Chunk_c(u_c, C)` over the RAM chunks;
* bits reduction: `∑_y (A_y eq(r₃, r₆) + B_y eq(r₅, r₆)) C_y + ∑_i κ_i ∑_y w_{i,y} eq(r₃, r₆) C_y`,
  where `A_y`, `B_y` are the `δ`-combined weights of column `y` in the column claims
  (`bitsColumnWeight` with the arguments `(1, 0)` for the reads at `r₃` and `(0, 1)` for the read
  at `r₅`), and `w_{i,y}` its weight in the added claim `v_i`;
* chunk mirror: `eq(r₃, r₆) ∑_k μ_k Chunk_{c_k}(u_{c_k}, C) Flip_{c_k}(u_{c_k}, C)`;
* family: `∑_i γ_{F,i} ∑_y ω̂_i(r₆, y) C_y` over the trace columns, where
  `ω̂_i(r₆, y) = ∑_j eq(r₆, j) ω_i(j, y)` (`familyTerm`); a deferred family's term is not read.
The native terms are
`crates/binary-jolt-verifier/src/stages/reduce/cycles/verify.rs::Prepared::native_terminal`
(lines 564-635), the family's
`crates/binary-jolt-verifier/src/stages/reduce/cycles/verify.rs::FamilyHost::terminal`
(lines 441-453). -/
def term (x : CycleInput view shape) (θ : CycleCoefficients shape)
    (r₆ : Fin L.logT → F128) (C : Fin view.traceColumns → F128) :
    CycleBatchMember live → F128
  | bytecodeRead =>
    (x.base.folds[0] * Protocol.eq (pointOf x.base.r₃) r₆ +
        x.base.folds[1] * Protocol.eq (pointOf x.base.r₄) r₆ +
        x.base.folds[2] * Protocol.eq (pointOf x.base.r₅) r₆ +
        x.base.folds[3] * Protocol.eq (fun _ => 0) r₆ +
        x.base.folds[4] * Protocol.next (pointOf x.base.r₃) r₆) *
      ∏ c, chunkValueAt L.widths (sheetZero C) (bytecodeChunk L.widths c)
        (digitPoint x.base (bytecodeChunk L.widths c))
  | ramAddress =>
    (θ.γ 0 * Protocol.eq (pointOf x.base.r₄) r₆ + θ.γ 1 * Protocol.eq (pointOf x.base.r₅) r₆) *
      ∏ c, chunkValueAt L.widths (sheetZero C) (ramChunk L.widths c)
        (digitPoint x.base (ramChunk L.widths c))
  | bitsReduction =>
    ∑ y : Fin view.traceColumns,
      (bitsColumnWeight x.base θ.δ 1 0 y * Protocol.eq (pointOf x.base.r₃) r₆ +
        bitsColumnWeight x.base θ.δ 0 1 y * Protocol.eq (pointOf x.base.r₅) r₆) * C y +
      ∑ i, θ.κ i * ∑ y, (x.added i).columnWeight y * Protocol.eq (pointOf x.base.r₃) r₆ * C y
  | chunkMirror =>
    Protocol.eq (pointOf x.base.r₃) r₆ * ∑ k, θ.μ k *
      chunkValueAt L.widths (sheetZero C) (mirrorIndex shape.mirror k)
        (digitPoint x.base (mirrorIndex shape.mirror k)) *
      flippedChunkValueAt L.widths (sheetZero C) (mirrorIndex shape.mirror k)
        (digitPoint x.base (mirrorIndex shape.mirror k))
  | family _ => familyTerm view x.family θ.γF r₆ C

variable (view) in
/-- **The polynomial of each member** in the `logT` cycle variables, whose sum over the cycles
its claim states: each is a sum of products of the extensions of cycle tables (`onePartProd`).
* bytecode read: `W_bc · ∏_c Chunk_c(u_c, ·)` over the bytecode chunks;
* RAM address: `(γ₀ eq(r₄, ·) + γ₁ eq(r₅, ·)) ∏_c Chunk_c(u_c, ·)` over the RAM chunks;
* bits reduction: `eq(r₃, ·) ∑_y A_y Trace(·, y) + eq(r₅, ·) ∑_y B_y Trace(·, y) +
  ∑_i κ_i eq(r₃, ·) ∑_y w_{i,y} Trace(·, y)`;
* chunk mirror: `∑_k μ_k eq(r₃, ·) Chunk_{c_k}(u_{c_k}, ·) Flip_{c_k}(u_{c_k}, ·)`;
* family: `∑_i γ_{F,i} ∑_z ω_i(·, z) Cells(·, z)` over all committed columns. -/
def summand (x : CycleInput view shape) (θ : CycleCoefficients shape) (d : O.Data) :
    CycleBatchMember live → MvPolynomial (Fin L.logT) F128
  | bytecodeRead => onePartProd (bytecodeWeight x :: List.ofFn fun c =>
      chunkTable view d (bytecodeChunk L.widths c)
        (digitPoint x.base (bytecodeChunk L.widths c)))
  | ramAddress => onePartProd (ramWeight x θ.γ :: List.ofFn fun c =>
      chunkTable view d (ramChunk L.widths c)
        (digitPoint x.base (ramChunk L.widths c)))
  | bitsReduction =>
    onePartProd [fun j => Protocol.eq (pointOf x.base.r₃) (Protocol.bits j),
        columnTable view d fun y => bitsColumnWeight x.base θ.δ 1 0 y] +
      onePartProd [fun j => Protocol.eq (pointOf x.base.r₅) (Protocol.bits j),
        columnTable view d fun y => bitsColumnWeight x.base θ.δ 0 1 y] +
      ∑ i, MvPolynomial.C (θ.κ i) *
        onePartProd [fun j => Protocol.eq (pointOf x.base.r₃) (Protocol.bits j),
          columnTable view d (x.added i).columnWeight]
  | chunkMirror => ∑ k, MvPolynomial.C (θ.μ k) *
      onePartProd [fun j => Protocol.eq (pointOf x.base.r₃) (Protocol.bits j),
        chunkTable view d (mirrorIndex shape.mirror k)
          (digitPoint x.base (mirrorIndex shape.mirror k)),
        flipTable view d (mirrorIndex shape.mirror k)
          (digitPoint x.base (mirrorIndex shape.mirror k))]
  | family _ => ∑ i, MvPolynomial.C (θ.γF i) *
      ∑ z, onePartProd [fun j => (x.family i).weight j z, fun j => view.cells d j z]

end CycleBatchMember

open CycleBatchMember

/-! ## The claims -/

/-- **The bytecode address sum** that the bytecode address claim states:
`∑_q eq(a_bc, q) ∑_j W_bc(j) BcRa(q, j)`, with
`W_bc(j) = h₀ eq(r₃, j) + h₁ eq(r₄, j) + h₂ eq(r₅, j) + h₃ eq(0, j) + h₄ next(r₃, j)`.
`crates/binary-jolt-verifier/src/claims/bytecode_read.rs::BytecodeReadCycleInputClaims` -/
def bytecodeAddressSum (x : CycleInput view shape) (d : O.Data) : F128 :=
  ∑ q, Protocol.eq (pointOf x.base.aBc) (Protocol.bits q) * ∑ j,
    bytecodeWeight x j * Tables.bcRa L.widths (tableBits view d) q j

/-- **The mirror sum** of the `k`-th chunk `c` of the mirror set at its digit point `u = u_c`:
`∑_j eq(r₃, j) Chunk_c(u, j) Flip_c(u, j)`.
`crates/binary-jolt-verifier/src/claims/chunk_mirror.rs::ChunkMirrorSymbolic` -/
def mirrorSum (x : CycleInput view shape) (d : O.Data) (k : Fin shape.mirror.chunks.card) :
    F128 :=
  ∑ j, Protocol.eq (pointOf x.base.r₃) (Protocol.bits j) *
    chunkValueAt L.widths (tableBits view d j) (mirrorIndex shape.mirror k)
      (digitPoint x.base (mirrorIndex shape.mirror k)) *
    flippedChunkValueAt L.widths (tableBits view d j) (mirrorIndex shape.mirror k)
      (digitPoint x.base (mirrorIndex shape.mirror k))

/-- **The input claims of `reduce.cycles`** about the committed data `d`: the claims that the
earlier stages leave, each at the points where it was left, and the mirror identities, which state
that the one-hot chunks are well formed. Those of the RAM chunks are equivalent to the claim
`RamMirrorPending` that `memory.read` leaves (`ramMirror_iff_pending`); those of the other chunks
follow from the claim `ChunkMirrorsRestricted` that `router.cycles` leaves at `r₃` from its input
claim that every chunk is one-hot (`Router.ToTail`).
`crates/binary-jolt-verifier/src/stages/reduce/cycles/verify.rs::from_upstream` (lines 171-279)
-/
structure CycleInputClaims (x : CycleInput view shape) (d : O.Data) : Prop where
  /-- The bytecode address claim, `z_bc = bytecodeAddressSum`. -/
  address : x.base.claims.addressClaim = bytecodeAddressSum view shape x d
  /-- The RAM read-address claim: `RamRa(a_ram, r₄)`. -/
  ramRaRead : x.base.claims.ramRaRead =
    tableAt (pointOf x.base.aRam) (pointOf x.base.r₄) (Tables.ramRa L.widths
      (tableBits view d))
  /-- The RAM value-address claim: `RamRa(a_ram, r₅)`. -/
  ramRaVal : x.base.claims.ramRaVal =
    tableAt (pointOf x.base.aRam) (pointOf x.base.r₅) (Tables.ramRa L.widths
      (tableBits view d))
  /-- The instruction-variant claim: `VariantBits(x_{s,0:10}, r₃)`. -/
  variantBits : x.base.claims.variantBits =
    tableAt (EvalContext.slice (pointOf x.base.x) 0 10) (pointOf x.base.r₃)
      (Tables.variantBits L.widths (tableBits view d))
  /-- The first position claim: `Pos₀(x_{s,6:9}, r₃)`, with digit zero restored as one plus
  the sum of the stored digits. -/
  pos₀ : x.base.claims.posRa0 =
    tableAt (EvalContext.slice (pointOf x.base.x) 6 3) (pointOf x.base.r₃)
      (Tables.posTable (tableBits view d) 0)
  /-- The second position claim: `Pos₁(x_{s,9:12}, r₃)`, likewise. -/
  pos₁ : x.base.claims.posRa1 =
    tableAt (EvalContext.slice (pointOf x.base.x) 9 3) (pointOf x.base.r₃)
      (Tables.posTable (tableBits view d) 1)
  /-- The branch claim: `ShouldBranch(r₃) = ∑_j eq(r₃, j) ShouldBranch(j)`. -/
  shouldBranch : x.base.claims.shouldBranch =
    ∑ j, Protocol.eq (pointOf x.base.r₃) (Protocol.bits j) * Tables.sbTable (tableBits view d) j
  /-- The register increment claim: `Inc(x_{s,0:6}, r₅)`. -/
  inc : x.base.claims.inc =
    tableAt (EvalContext.slice (pointOf x.base.x) 0 6) (pointOf x.base.r₅)
      (Tables.incTable (tableBits view d))
  /-- Each added column claim: `v_i = ∑_j eq(r₃, j) ∑_y w_{i,y} Trace(j, y)`. -/
  added : ∀ i, (x.added i).value = ∑ j, Protocol.eq (pointOf x.base.r₃) (Protocol.bits j) *
    ∑ y, (x.added i).columnWeight y * view.traceRow d j y
  /-- Each tensor claim: `t_i = ∑_j ∑_z ω_i(j, z) Cells(j, z)`, growth sheets included. -/
  family : ∀ i, (x.family i).value = ∑ j, ∑ z, (x.family i).weight j z * view.cells d j z
  /-- The mirror identity of the `k`-th chunk `c` of the mirror set:
  `mirrorSum = ∏_p u_{c,p} (1 + u_{c,p})`, the value that a one-hot digit vector gives. The
  earlier stages read the one-hot chunks as if they were well formed; this claim tests it. It
  says that the chunk's batched mirror residual vanishes at `(r₃, u_c)` (`mirrorSum_eq_iff`); for
  the RAM chunks it is `RamMirrorPending` (`ramMirror_iff_pending`), for the bytecode chunks
  `BytecodeMirrorPending`, and for every chunk it follows from `ChunkMirrorsRestricted`, which
  `router.cycles` leaves.
  The verifier computes the right side, weighted by `μ`, at
  `crates/binary-jolt-verifier/src/stages/reduce/cycles/chunk_mirror.rs::ChunkMirror::mirror_input`
  (lines 109-127), and the summand is
  `crates/binary-jolt-verifier/src/claims/chunk_mirror.rs::ChunkMirrorSymbolic` (lines 69-71). -/
  mirror : ∀ k, mirrorSum view shape x d k =
    ∏ p, digitPoint x.base (mirrorIndex shape.mirror k) p *
      (1 + digitPoint x.base (mirrorIndex shape.mirror k) p)

/-- **The claims after the draw**: each member's claim is the sum of its polynomial over the
`2^logT` cycles. From true input claims they hold at every `θ`; from false input claims the draw
makes them hold with probability at most `1 / |F|`. -/
def CycleSumsHold (x : WithValue (CycleInput view shape) (CycleCoefficients shape))
    (d : O.Data) : Prop :=
  ∀ m : CycleBatchMember shape.familyCount.isSome,
    m.claim x.claims x.value = Hosted.cubeSum (m.summand view x.claims x.value d)

/-- **The output claims of `reduce.cycles`** about the committed data `d`.
`crates/binary-jolt-verifier/src/stages/reduce/cycles/verify.rs::Reduced` -/
structure CycleOutputClaims (out : CycleOutput view shape) (d : O.Data) : Prop where
  /-- Each column value is the trace column at `r₆`: `C_y = Trace(r₆, y)`. -/
  columns : ∀ y, out.columns y = columnValuesAt view out.point d y
  /-- The family endpoint is present exactly when the family member defers. -/
  deferred : out.endpoint.isSome = familyDeferred view shape
  /-- The endpoint's residual is the family's weight `β_F` times its value at `r₆`,
  `∑_i γ_{F,i} ∑_z ω̂_i(r₆, z) Cells(r₆, z)` over all committed columns. `open.columns` proves
  it. -/
  endpoint : ∀ ep ∈ out.endpoint,
    ep.residual = ep.weight * familyGrowthValue view ep.claims ep.gammas out.point d

/-! ## The stage -/

/-- **The deferred member**: the family member when a family record is live and the table grows,
and none otherwise; Rust's test is `FamilyMember::defers_columns`
(`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/hosted.rs:176-178`). -/
def cycleDeferred : Option (CycleBatchMember shape.familyCount.isSome) :=
  if h : familyDeferred view shape = true then some (family (Bool.and_eq_true _ _ ▸ h).1)
  else none

variable {shape} in
/-- **The family's batching coefficient** `β_F`, zero when no family record is live. -/
def familyWeight (β : CycleBatchMember shape.familyCount.isSome → F128) : F128 :=
  if h : shape.familyCount.isSome = true then β (family h) else 0

/-- **The draw of `θ = (δ, κ, γ, μ, γ_F)`**, from the input claims `CycleInputClaims` to the
claims after the draw `CycleSumsHold`, at error `1 / |F|`. The prover sends nothing and the
verifier checks nothing. -/
def cycleDraw : Stage O (CycleInput view shape)
    (WithValue (CycleInput view shape) (CycleCoefficients shape)) :=
  drawStage (CycleCoefficients shape) (CycleInputClaims view shape) (CycleSumsHold view shape)
    (Fintype.card F128 : ℝ≥0∞)⁻¹

/-- **The batch of `reduce.cycles`**, over the `logT` cycle rounds of degree `D`, every member on
all of them (`MemberWindow.full`), from `CycleSumsHold`. The prover sends the column values
`C = Trace(r₆, ·)`; the terms are `CycleBatchMember.term`; the family defers when the table
grows (`cycleDeferred`). The output is `r₆`, `C` and, with the residual, the family endpoint
with the tensor claims, `γ_F` and `β_F`.
`crates/binary-jolt-verifier/src/stages/reduce/cycles/verify.rs::verify_drawn` (lines 375-414) -/
def cycleBatch : Batch O (WithValue (CycleInput view shape) (CycleCoefficients shape))
    (CycleOutput view shape) where
  Member := CycleBatchMember shape.familyCount.isSome
  rounds := L.logT
  window _ := .full
  degree _ := cycleDegree L
  degree_pos _ := le_trans (by decide) (le_max_left _ _)
  deferred := cycleDeferred view shape
  Points := Fin L.logT → F128
  SentOut := Fin view.traceColumns → F128
  points _ r := r
  claim x m := m.claim x.claims x.value
  term x r C m := m.term x.claims x.value r C
  makeOutput x r β C residual :=
    ⟨r, C, residual.map fun ρ => ⟨x.claims.family, x.value.γF, familyWeight β, ρ⟩⟩
  summand x d m := m.summand view x.claims x.value d
  honestSent _ r d := columnValuesAt view r d
  Pre := CycleSumsHold view shape
  Post := CycleOutputClaims view shape

/-- **`reduce.cycles`**, from the input claims `CycleInputClaims` to the output claims
`CycleOutputClaims`.

1. The verifier draws `θ = (δ, κ, γ, μ, γ_F)` (`cycleDraw`).
2. It draws one batching coefficient `β_m` per member present.
3. The `logT` rounds of degree `D` run from `∑_m β_m claim_m`: in each the prover sends the round
   polynomial `gᵢ`, the verifier checks `gᵢ(0) + gᵢ(1)` against the running claim (implicit in
   the compressed encoding, see `eval_cycleReduction`) and draws
   `rᵢ`; the challenges are `r₆` and the last target is the final value `v'`.
4. The prover sends the column values `C`.
5. Unless the family member defers, the verifier checks `v' = ∑_m β_m term_m(r₆, C)`.
6. It outputs `r₆`, `C` and, when the family defers, the endpoint with the residual
   `v' − ∑_{m ≠ F} β_m term_m(r₆, C)`.

`cycleReductionStage_pre` and `cycleReductionStage_post` state the input and output claims,
`eval_cycleReduction` the checks; the error is `cycleReductionStage_errBound`. -/
def cycleReductionStage : Stage O (CycleInput view shape) (CycleOutput view shape) :=
  (cycleDraw view shape).seq (cycleBatch view shape).stage id

/-- **The input claims of `reduce.cycles`**: the claims that the earlier stages leave and the
mirror identities (`CycleInputClaims`). -/
theorem cycleReductionStage_pre (x : CycleInput view shape) (d : O.Data) :
    (cycleReductionStage view shape).Pre x d ↔ CycleInputClaims view shape x d :=
  Iff.rfl

/-- **The output claims of `reduce.cycles`**: the column values are the trace columns at `r₆`,
and the family endpoint, present exactly when the family defers, carries `β_F` times the family's
value at `r₆` as its residual (`CycleOutputClaims`). -/
theorem cycleReductionStage_post (y : CycleOutput view shape) (d : O.Data) :
    (cycleReductionStage view shape).Post y d ↔ CycleOutputClaims view shape y d :=
  Iff.rfl

/-- **The error of `reduce.cycles`** is `(2 + logT · D) / |F|`: `1 / |F|` at `θ`, `1 / |F|` at
`β` and `D / |F|` at each of the `logT` rounds. -/
theorem cycleReductionStage_errBound : (cycleReductionStage view shape).errBound =
    (2 + L.logT * cycleDegree L : ℝ≥0∞) / Fintype.card F128 := by
  have q : (Fintype.card F128 : NNReal) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have degree (j) : (cycleBatch view shape).degree j = cycleDegree L := rfl
  have rounds : (cycleBatch view shape).rounds = L.logT := rfl
  simp only [cycleReductionStage, Stage.seq, cycleDraw, drawStage, Batch.stage, BatchSpec.errBound,
    degree, Finset.sum_const, Finset.card_univ, Fintype.card_fin, rounds, nsmul_eq_mul,
    ENNReal.coe_div q]
  generalize cycleDegree L = D
  push_cast [div_eq_mul_inv]
  ring

/-- **The block of `reduce.cycles`**: the draw of `θ`, then the batch. -/
def cycleReduction : Choreo.OracleScript (CycleInput view shape) O
    (CycleOutput view shape) O (cycleReductionStage view shape).spec Unit Unit :=
  protocol
    input x
    run drawn ← fun _ => (cycleDraw view shape).script x
    run y, oracles o ← fun _ => (cycleBatch view shape).stage.script drawn
    output y, oracles o

/-- **The block is the script of the stage**, by definition. -/
theorem cycleReduction_eq_script :
    cycleReduction view shape = (cycleReductionStage view shape).script :=
  rfl

/-- **The transcript of `reduce.cycles`**, in transcript order: `θ`, the batching coefficients
`β`, the rounds and the column values `C`. -/
def cycleTranscript (θ : CycleCoefficients shape)
    (β : CycleBatchMember shape.familyCount.isSome → F128)
    (rounds : OracleTranscript (cycleBatch view shape).roundsSpec)
    (C : Fin view.traceColumns → F128) : OracleTranscript (cycleReductionStage view shape).spec :=
  (cycleDraw view shape).seqTranscript (input := id) (cycleBatch view shape).stage ⟨θ, ⟨⟩⟩
    ((cycleBatch view shape).transcript β rounds C)

/-- **The verifier's checks** (steps 1-6 of `cycleReductionStage`). On `θ`, `β`, the rounds and
`C`, with `σ = ∑_m β_m claim_m`, the decoded rounds from `σ`, their point `r₆` and final value `v'`,
and `e = ∑_m β_m term_m(r₆, C)` over the members that do not defer, the verifier makes the round
checks, then the terminal check `v' = e` unless the family defers, and outputs `r₆`, `C` and,
when the family defers, the endpoint with the residual `v' − e`. The round checks pass on every
transcript (`roundChecks_decodeRounds`), so the terminal check is the test.
`crates/binary-jolt-verifier/src/stages/engine.rs::verify` (lines 684-810) -/
theorem eval_cycleReduction (x : CycleInput view shape) (d : O.Data)
    (θ : CycleCoefficients shape) (β : CycleBatchMember shape.familyCount.isSome → F128)
    (rounds : OracleTranscript (cycleBatch view shape).roundsSpec)
    (C : Fin view.traceColumns → F128) :
    (cycleReduction view shape x).eval d (cycleTranscript view shape θ β rounds C) =
      let B := cycleBatch view shape
      let σ := ∑ m, β m * m.claim x θ
      let tr := B.decode σ rounds
      let r₆ := B.point tr
      let v' := B.finalValue σ tr
      let e := ∑ m, if cycleDeferred view shape = some m then 0 else β m * m.term x θ r₆ C
      (B.roundChecks σ tr ++ [⟨"terminal", decide (cycleDeferred view shape ≠ none ∨ v' = e)⟩],
        ⟨r₆, C, ((cycleDeferred view shape).map fun _ => v' - e).map fun ρ =>
          ⟨x.family, θ.γF, familyWeight β, ρ⟩⟩, d) := by
  rw [cycleReduction_eq_script]
  refine (eval_drawStage_seq (cycleBatch view shape) id x d θ β rounds C).trans ?_
  have full (m : (cycleBatch view shape).Member) (r : Fin (cycleBatch view shape).rounds → F128) :
      ((cycleBatch view shape).window m).idleScale r = 1 :=
    MemberWindow.idleScale_full r
  simp only [BatchSpec.Terminal, BatchSpec.residual, BatchSpec.expected, full, mul_one]
  rfl

end BinaryJoltQed.Piop.Stages
