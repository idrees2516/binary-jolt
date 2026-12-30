import BinaryJoltQed.Piop.Stages.Memory.Read
import BinaryJoltQed.Piop.Stages.Openings
import BinaryJoltQed.Verifier.Stages.Memory.Bytecode

/-!
# The bytecode stage `memory.bytecode`: a halt check, a draw and a batch

`memory.bytecode` reduces the claims about fields fetched from the public program, which
`router.cycles`, `memory.read` and `memory.value` leave at their cycle points, to one claim
`z_bc` at a bytecode address point `a_bc`, which `reduce.cycles` checks. Before the reduction
the verifier checks that the final row of the public program is the halt that the statement's
panic bit claims (`haltCheckStage`). Each fetched field at
cycle `j` is `∑_k BcRa[k, j] ρ(k)` for a public row function `ρ` read at a field point, where
`BcRa[k, j]` is one exactly when cycle `j` fetches row `k`. The field point is the bit point
`p = x_{0:6}` of the slot point `x` of `router.slots`, and `lift(w, p)` is the 64-bit word `w`
read at `p`, `∑_{i < 64} eq(p, i) w_i` (`Protocol.lift`). With `b = log K_bc` and the cycle
weights `E_e` of the five groups `e` (`router: eq(r₃, ·)`, `read: eq(r₄, ·)`,
`value: eq(r₅, ·)`, `entry: eq(0, ·)`, `next: next(r₃, ·)`; `Tables.bytecodeCycleWeight`), each
input claim is a *term* `t` (`BytecodeTerm`) with a claimed value `c_t` (`claimedValue`) and a
true value `∑_k ρ_t(k) A_t(k)` (`termTrueValue`). For every term but the membership term,
`A_t = R_e` is the weighted bytecode table `R_e[k] = ∑_j E_e(j) BcRa[k, j]` of its group `e`
(`bytecodeReadTable`); for a fetched claim the true value is then the field `ρ_t` fetched at the
cycle point. The input claims (`BytecodeInputHolds`) are `c_t = termTrueValue t` for every term:

* the fetched claims `imm`, `fall_through_pc`, `pc_plus_imm`, `pc`, `variant`, `shift_kind`,
  `access_kind`, `key_kind`, `branch` at `r₃`, `rs1_ra`, `rs2_ra`, `rd_wa` at `r₄` and `rd_wa`,
  `store` at `r₅`, each its fetched field at its point;
* the entry term: the PC fetched at cycle zero, read at the bit point `p`, is the entry PC;
* the next term: the PC fetched at the successor of each cycle,
  `∑_j next(r₃, j) lift(PC_fetched(j), p)`, is the `NextPC` claim plus
  `(∏_i r₃ᵢ) lift(final, p)`. On Boolean cycles `next(r₃, j)` weights `j = i + 1` by
  `eq(r₃, i)`, without wraparound, so the last cycle `T − 1` contributes nothing. `NextPC(r₃)`
  does count the last cycle, whose successor is the final PC, with weight
  `eq(r₃, T − 1) = ∏_i r₃ᵢ`; the next term is `NextPC(r₃) − (∏_i r₃ᵢ) lift(final, p)`, and in
  characteristic two that subtraction is the addition written here;
* the membership term: the variant lanes of the final row `f` sum to one, `A_κ` being their
  sum (`laneSum`) and `ρ_κ = eq(f, ·)`. Both depend only on the public program and the final PC.

The fetched and next conjuncts restate the claims that `router.cycles`, `memory.read` and
`memory.value` leave, read through the definition of each virtual polynomial (`Imm`, `NextPC`,
…) as the field fetched at its cycle. The completeness proof of the tail derives
`BytecodeInputHolds` from those stages' output claims and the input claims of the tail
(`completeAt_rv64iTail`, `Piop/Stages/TailCert.lean`). The entry conjunct is the claim of no
earlier stage: it is a condition on the witness, that the first cycle fetches the entry row, which
only this stage tests. The membership conjunct is the claim of no earlier stage either: it depends
only on public data, the public program and the final PC. Besides these claims the stage assumes
`FinalRowHalts`: the final row is the halt that the statement's panic bit claims. This claim
depends only on the public program and the statement, and only the halt check tests it in full.
The mirror claim `BytecodeMirrorRestricted` is left by `router.cycles` from its input claim that
every chunk is one-hot (`bytecodeMirrorRestricted_of_post`, `Router/ToTail.lean`). Rust's
`memory.bytecode` reads no mirror claim, and Rust tests the bytecode chunks only in `reduce.cycles`
(`ChunkMirror`), which consumes the pending claim `BytecodeMirrorPending` that this stage leaves.
The claim is true when the tested bytecode chunks are one-hot at every cycle, since the residual is
then the zero polynomial (`OneHotMirror.batchedResidual_eq_zero_iff`; `bytecode_selectors` in
`Piop/Composition/Proofs/Honest/Selectors.lean` derives the same statement,
`Bytecode.BytecodeMirrorsVanish`, from `ChunksOneHot`). A tested chunk that is not one-hot passes it
at a uniform `r₃` with probability at most `log T / |F|` (`prob_bytecodeMirrorRestricted_le`,
`Memory/BytecodeCycles.lean`), a term that `router.cycles` charges within its round error, since
`r₃` is its point.

The block `memoryBytecode` is the halt check and then the address reduction:

```
protocol
  input x
  run checked ← fun _ => (haltCheckStage admitted bitsOf).script x
  run y, oracles o ← fun _ => (bytecodeAddressStage admitted bitsOf).script checked
  output y, oracles o
```

and the address reduction `bytecodeAddressStage` is the draw and then the batch:

```
protocol
  input checked
  run drawn ← fun _ => (bytecodeDraw admitted bitsOf).script checked
  run y, oracles o ← fun _ => (bytecodeBatch admitted bitsOf).stage.script drawn
  output y, oracles o
```

The address reduction runs the batch with its mirror side (`Batch.stageWithSide`). The side
adds no message and no check, so its script is the batch's script. The first display is the
script of `memoryBytecodeStage` and the second is the script of `bytecodeAddressStage`, both by
`rfl` (`memoryBytecode_eq_script`, `bytecodeAddress_eq_script`).

* `x` is the input record `BytecodeInput`, the points and claimed values above; `o` is the
  committed data, which `memory.bytecode` passes on unchanged; `y` is the output
  `BytecodeOutput`.
* The first `run` is the public halt check `haltCheckStage`: the verifier checks that the final
  row `f` is the halt that the statement's panic bit claims (`haltCheck`, which holds exactly
  when `FinalRowHalts` does, `haltCheck_iff`), and passes `x` on as `checked`. It reads only the
  public program and the statement, and it draws nothing. It passes exactly when
  `FinalRowHalts` holds, so it adds no error.
* The draw `bytecodeDraw` draws the coefficients `γ_t` of the terms, which combine the claims
  into one, `c_in = ∑_t γ_t c_t` (`inputClaim`).
* The batch `bytecodeBatch` has one member over the `b` address rounds of degree two: its
  polynomial is `g = ∑_t γ_t ρ̃_t Ã_t` (`bytecodeSummand`), whose sum over the
  rows is `∑_t γ_t termTrueValue t`. The rounds run from `β c_in`, with the batching
  coefficient `β`, to the final value `v'`. The prover sends `z_bc`, and the verifier checks
  `v' = β (z_bc + γ_κ eq(f, a_bc) ∑_y col_y(a_bc))` over the variant lanes `y`
  (`variantColumnSum`).
* The output claim (`BytecodePost`) is `z_bc = ∑_e h_e R̃_e(a_bc)`, with the folds
  `h_e = ∑_{t ∈ e} γ_t ρ̃_t(a_bc)` (`bytecodeFold`), which the verifier computes and
  `reduce.cycles` reads.

The address rounds bind the digits of the bytecode chunks, so they reduce the mirror claim of
those chunks, a side family of the batch (`bytecodeMirror`), from `BytecodeMirrorRestricted` at
`r₃`, which `router.cycles` leaves (above), to `BytecodeMirrorPending` at `r₃` and `a_bc`
(`Memory/Mirror.lean`).

This file covers RV64I with a public program only: no committed program, continuation, exit
claim (Rust's `from_upstream` always passes it, but its consumer is present only when
`Configuration::ap()` holds, which is false for RV64I), register pairs, advice, straddle,
family consumers or hosted families (Rust's batch also hosts members of the Keccak, integer,
binary, bigint and port families).

## Main definitions

* `BytecodeInput`, `BytecodeTerm`, `BytecodeOutput`: the input claims, the terms and the output.
* `termRow`, `termTable`, `termTrueValue`, `claimedValue`, `BytecodeInputHolds`: the terms'
  tables and values and the true input claims.
* `laneSum`, `variantColumnSum`, `bytecodeReadTable`: the lane sum of a packed row, the sum of
  the variant columns at a point and the weighted bytecode table of a group.
* `inputClaim`, `bytecodeSummand`, `BytecodeSumHolds`: the combined claim, the polynomial and the
  claim after the draw.
* `bytecodeFold`, `trueAddressClaim`, `BytecodePost`: the folds and the true output claim.
* `eqFinalAt`: `eq(f, ·)` at the final row `f`, the weight of the membership term.
* `haltCheckStage`: the public halt check.
* `bytecodeDraw`, `bytecodeBatch`, `bytecodeMirror`: the draw of `γ`, the batch and its mirror
  side.
* `bytecodeAddressStage`: the address reduction, the draw and then the batch.
* `bytecodeAddress`: the block of `bytecodeAddressStage` in the `protocol` notation.
* `memoryBytecodeStage`: the stage, the halt check and then the address reduction.
* `memoryBytecode`: the block of `memoryBytecodeStage` in the `protocol` notation.
* `bytecodeAddressTranscript`, `bytecodeTranscript`: full transcripts of the address reduction
  and of the block, for `eval_bytecodeAddressStage` and `eval_memoryBytecode`.

## Main statements

* `memoryBytecodeStage_pre`, `memoryBytecodeStage_post`: the input and output claims.
* `memoryBytecodeStage_errBound`: the error is `(2b + 2) / |F|`; the halt check adds none.
* `memoryBytecode_eq_script`, `bytecodeAddress_eq_script`: each block is the script of its
  stage, by `rfl`.
* `eval_bytecodeAddressStage`, `eval_memoryBytecode`: the verifier's checks on a full transcript
  of the address reduction and of the block.

`Memory/BytecodeCert.lean` certifies the stage (`memoryBytecodeStage_cert`).

## Implementation notes

Rust draws the coefficients one scalar at a time and the model draws them as one uniform
function `γ : BytecodeTerm → F`; no prover message falls between the scalars, so the two have
the same distribution. Rust's message also carries a grinding nonce for each round
(`Verifier.Stages.Memory.Bytecode.Msg`), which this model omits: the nonce only hardens
Fiat–Shamir and plays no part in the interactive soundness. Rust's polynomial groups the
terms by cycle weight, `∑_e H̃_e R̃_e + γ_κ eq̃(f, ·) Ã_κ` with `H_e = ∑_{t ∈ e} γ_t ρ_t`; since
the multilinear extension is linear this is the polynomial `g`.

Before the draw of `γ` Rust makes three checks on public data:

1. the bytecode aperture is valid: an aligned base, an extent of at most `2^b` rows and a PC
   range that does not wrap (`Bytecode::check_aperture`, which `BytecodeReadAddress::new` calls
   first);
2. the final PC is an aligned PC that indexes a row of the program (`check_final_pc`, which
   `BytecodeReadAddress::new` calls next);
3. when the proof's role has no output (a single proof or the last chunk), the final row is the
   halt row of the kind that the panic bit selects (`check_public_halt`).

The model makes the third check as the stage `haltCheckStage`, at the same place as Rust, right
before the draw of `γ`. On the admitted path the program is public and the role is a single proof,
so Rust always makes this check. The model omits the first two checks. The two omitted checks read
no prover message and no challenge, so Rust accepts a subset of the transcripts that the model
accepts, and a soundness bound for the model bounds Rust. `check_final_pc` adds no condition for
completeness: it rejects only runs whose membership claim is false. A final PC that it rejects has
no final row (`PublicRows.finalRow` is `none`, which mirrors `check_final_pc` for RV64I), so
`eqFinalAt` is zero, the true value of the membership term is zero and its claim `1 = 0` already
fails. `check_aperture` adds the condition on the public program that its geometry is valid. The
membership term stays in the batch, as Rust still runs it: it tests that the final row is valid,
which `FinalRowHalts` implies.

## References

* `crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::from_upstream`
  (lines 124-146) assembles the claims; its `upstream_cells` (lines 157-223) passes the `exit`
  claim at line 208, which
  `crates/binary-jolt-verifier/src/claims/bytecode_read.rs::BytecodeConsumer::catalogue`
  (lines 57-60) keeps only when `ap()` holds.
* `crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::check_public_halt`
  (lines 325-349) checks the halt row when the role has no output (line 333).
* `crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::draw_host_challenges`
  (lines 354-363) runs that check and draws `γ`;
  `crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` calls it after
  `memory.value` (lines 116-118).
* The constructor
`crates/binary-jolt-verifier/src/stages/memory/bytecode/bytecode_read.rs::BytecodeReadAddress::new`
  (lines 49-74) checks the aperture (line 58,
  `crates/binary-jolt-arith/src/bytecode/table.rs::Bytecode::check_aperture`, lines 96-114) and
  the final PC (`crates/binary-jolt-verifier/src/statement.rs::check_final_pc`, lines 554-586),
  and computes the entry and final PCs.
* `crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::finish` (lines 467-501)
  computes the folds.
* `crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::Shape` (lines 785-795):
  the hosted families.
* `crates/binary-jolt-verifier/src/claims/bytecode_read.rs::BytecodeReadAddressSymbolic`: the
  degree two, `input_expression` (lines 561-674) and `output_value` (lines 487-511).
* `crates/binary-jolt-verifier/src/public/bytecode.rs::BytecodeWeights::row_parts`
  (lines 522-550) and `fold_pc` (lines 553-556): the row functions of each group.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive Interaction OracleComp
open MvPolynomial (C)
open BinaryJoltQed.Protocol
open BinaryJoltQed.Protocol.EvalContext (mleAt slice)
open BinaryJoltQed.Protocol.Tables (BytecodeGroup)
open BinaryJoltQed.Verifier (Admitted)
open BinaryJoltQed.Verifier.Stages.Memory.Bytecode (haltCheck)
open BinaryJoltQed.Verifier.Transcript (F128)
open scoped ENNReal Interactive.Choreo.ProtocolNotation

variable (admitted : Admitted)

/-! ## The claims -/

/-- **The input claims of `memory.bytecode`**: the slot point `x` of `router.slots`, the RAM
address point `a_ram` of `memory.read`, whose top coordinates are the register point
(`registerPoint`), the cycle points `r₃`, `r₄`, `r₅` and the claimed values.
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::from_upstream`
(lines 124-146) -/
structure BytecodeInput where
  /-- The slot point `x`; `p = x_{0:6}` is the bit point and the kind points are slices of it. -/
  x : Fin 17 → F128
  /-- The RAM address point `a_ram`. -/
  aRam : Fin admitted.logKRam → F128
  /-- The cycle point `r₃` of `router.cycles`. -/
  r₃ : Fin admitted.logT → F128
  /-- The cycle point `r₄` of `memory.read`. -/
  r₄ : Fin admitted.logT → F128
  /-- The cycle point `r₅` of `memory.value`. -/
  r₅ : Fin admitted.logT → F128
  /-- The claimed openings that `router.cycles`, `memory.read` and `memory.value` leave. -/
  claims : Verifier.Stages.Memory.Bytecode.Claims

/-- **The terms of the input claim**, in the order in which Rust draws their coefficients.
`crates/binary-jolt-verifier/src/claims/bytecode_read.rs::BytecodeReadAddressChallenges`
(lines 346-371) -/
inductive BytecodeTerm
  /-- `Imm` at `r₃`, from `router.cycles`. -/
  | imm
  /-- `FallThroughPC` at `r₃`, from `router.cycles`. -/
  | fallThroughPC
  /-- `PCPlusImm` at `r₃`, from `router.cycles`. -/
  | pcPlusImm
  /-- `PC` at `r₃`, from `router.cycles`. -/
  | pc
  /-- `Variant` at `r₃`, from `router.cycles`. -/
  | variant
  /-- `ShiftKind` at `r₃`, from `router.cycles`. -/
  | shiftKind
  /-- `AccessKind` at `r₃`, from `router.cycles`. -/
  | accessKind
  /-- `KeyKind` at `r₃`, from `router.cycles`. -/
  | keyKind
  /-- `Branch` at `r₃`, from `router.cycles`. -/
  | branch
  /-- `Rs1Ra` at `r₄`, from `memory.read`. -/
  | rs1Ra
  /-- `Rs2Ra` at `r₄`, from `memory.read`. -/
  | rs2Ra
  /-- `RdWa` at `r₄`, from `memory.read`. -/
  | rdWaRead
  /-- `RdWa` at `r₅`, from `memory.value`. -/
  | rdWaWrite
  /-- `Store` at `r₅`, from `memory.value`. -/
  | store
  /-- The entry term: the PC fetched at cycle zero is the entry PC. -/
  | entry
  /-- `NextPC` at `r₃`, from `router.cycles`, with the final-PC correction. -/
  | next
  /-- The membership term `κ`: the variant lanes of the final row sum to one. -/
  | kappa
  deriving DecidableEq

/-- The terms form a finite type. -/
instance : Fintype BytecodeTerm :=
  ⟨{.imm, .fallThroughPC, .pcPlusImm, .pc, .variant, .shiftKind, .accessKind, .keyKind, .branch,
    .rs1Ra, .rs2Ra, .rdWaRead, .rdWaWrite, .store, .entry, .next, .kappa},
    fun t => by cases t <;> simp⟩

/-- **The cycle-weight group of each term**; the membership term has none.
`crates/binary-jolt-verifier/src/public/bytecode.rs::BytecodeWeights::row_parts` -/
def BytecodeTerm.group : BytecodeTerm → Option BytecodeGroup
  | .imm | .fallThroughPC | .pcPlusImm | .pc | .variant | .shiftKind | .accessKind | .keyKind
  | .branch => some .router
  | .rs1Ra | .rs2Ra | .rdWaRead => some .read
  | .rdWaWrite | .store => some .value
  | .entry => some .entry
  | .next => some .next
  | .kappa => none

variable {admitted}

/-- `eq(f, u)` for the final row `f` of the public program, zero when the final PC has no row,
which Rust rejects.
`crates/binary-jolt-verifier/src/stages/memory/bytecode/bytecode_read.rs::BytecodeReadAddress::new`
(lines 49-74) -/
def eqFinalAt (u : Fin admitted.logKBytecode → F128) : F128 :=
  match admitted.pub.finalRow with
  | some f => eq (bits f) u
  | none => 0

/-- **The sum of the variant lanes** of the packed bytecode row `k`, one at a valid row.
`crates/binary-jolt-verifier/src/claims/bytecode_read.rs::BytecodeReadAddressSymbolic::membership`
-/
def laneSum (k : Fin (2 ^ admitted.logKBytecode)) : F128 :=
  ∑ y : Fin Batches.variantLanes,
    Tables.ofBool (packedSheet admitted.lowestAddress.toBitVec admitted.pub k
      (Fin.castLE (by decide) y))

/-- **The sum of the variant columns at `a`**, `∑_y col_y(a)`, the column `col_y` being the
multilinear extension of lane `y` of the packed rows; it is the extension of `laneSum` at `a`.
`crates/binary-jolt-verifier/src/claims/bytecode_read.rs::BytecodeReadAddressSymbolic::output_value`
(lines 487-511) -/
def variantColumnSum (a : Fin admitted.logKBytecode → F128) : F128 :=
  ∑ y : Fin Batches.variantLanes,
    mleAt a fun k => Tables.ofBool (packedSheet admitted.lowestAddress.toBitVec admitted.pub k
      (Fin.castLE (by decide) y))

/-- **The weighted bytecode table** `R_e[k] = ∑_j E_e(j) BcRa[k, j]` of group `e`, with the cycle
weights `E_e` of `Tables.bytecodeCycleWeight` (`Tables.bytecodeWeighted`). -/
def bytecodeReadTable (x : BytecodeInput admitted) (bits : BitTable admitted) (e : BytecodeGroup) :
    Fin (2 ^ admitted.logKBytecode) → F128 :=
  Tables.bytecodeWeighted admitted.widths (fieldTable bits)
    (Tables.bytecodeCycleWeight x.r₃ x.r₄ x.r₅ e)

/-- **The public row function `ρ_t` of each term**, read at its point: a word field at
`p = x_{0:6}` (`lift`), a kind selector at its slice of `x`, a register selector at the register
point, a flag, the PC for the entry and next terms, and `eq(f, ·)` for the membership term.
`crates/binary-jolt-verifier/src/public/bytecode.rs::BytecodeWeights::row_parts` -/
def termRow (x : BytecodeInput admitted) : BytecodeTerm → Fin (2 ^ admitted.logKBytecode) → F128
  | .imm => fun k => lift (admitted.pub.imm k) (slice x.x 0 6)
  | .fallThroughPC => fun k => lift (admitted.pub.ft k) (slice x.x 0 6)
  | .pcPlusImm => fun k => lift (admitted.pub.pcImm k) (slice x.x 0 6)
  | .pc | .entry | .next => fun k => lift (admitted.pub.pc k) (slice x.x 0 6)
  | .variant => fun k => mleAt (slice x.x 10 6) fun q => Tables.ofBool (admitted.pub.variant k q)
  | .shiftKind => fun k => mleAt (slice x.x 12 3) fun q =>
      Tables.ofBool (admitted.pub.shiftKind k q)
  | .accessKind => fun k => mleAt (slice x.x 11 4) fun q =>
      Tables.ofBool (admitted.pub.accessKind k q)
  | .keyKind => fun k => mleAt (slice x.x 14 3) fun q => Tables.ofBool (admitted.pub.keyKind k q)
  | .branch => fun k => Tables.ofBool (admitted.pub.branch k)
  | .rs1Ra => fun k => mleAt (registerPoint x.aRam) fun u => Tables.ofBool (admitted.pub.rs1Ra k u)
  | .rs2Ra => fun k => mleAt (registerPoint x.aRam) fun u => Tables.ofBool (admitted.pub.rs2Ra k u)
  | .rdWaRead | .rdWaWrite => fun k =>
      mleAt (registerPoint x.aRam) fun u => Tables.ofBool (admitted.pub.rdWa k u)
  | .store => fun k => Tables.ofBool (admitted.pub.store k)
  | .kappa => fun k => eqFinalAt (bits k)

/-- **The witness table `A_t` of each term**: the weighted bytecode table of its group, and the
lane sum for the membership term. -/
def termTable (x : BytecodeInput admitted) (bits : BitTable admitted) (t : BytecodeTerm) :
    Fin (2 ^ admitted.logKBytecode) → F128 :=
  match t.group with
  | some e => bytecodeReadTable x bits e
  | none => laneSum

/-- **The true value of term `t`**, `∑_k ρ_t(k) A_t(k)`. -/
def termTrueValue (x : BytecodeInput admitted) (bits : BitTable admitted) (t : BytecodeTerm) :
    F128 :=
  ∑ k, termRow x t k * termTable x bits t k

/-- **The claimed value of term `t`**: the claim itself for a fetched claim; `NextPC` plus the
final-PC term `(∏_i r₃ᵢ) lift(final, p)` for the next term; `lift(entry, p)` for the entry term;
one for the membership term.
`crates/binary-jolt-verifier/src/claims/bytecode_read.rs::BytecodeReadAddressSymbolic`
(`input_expression`, lines 561-674), with the entry and final PCs of
`crates/binary-jolt-verifier/src/stages/memory/bytecode/bytecode_read.rs::BytecodeReadAddress::new`
(lines 66-69) -/
def claimedValue (x : BytecodeInput admitted) : BytecodeTerm → F128
  | .imm => x.claims.imm
  | .fallThroughPC => x.claims.fallThroughPC
  | .pcPlusImm => x.claims.pcPlusImm
  | .pc => x.claims.pc
  | .variant => x.claims.variant
  | .shiftKind => x.claims.shiftKind
  | .accessKind => x.claims.accessKind
  | .keyKind => x.claims.keyKind
  | .branch => x.claims.branch
  | .rs1Ra => x.claims.rs1Ra
  | .rs2Ra => x.claims.rs2Ra
  | .rdWaRead => x.claims.rdWaRead
  | .rdWaWrite => x.claims.rdWaWrite
  | .store => x.claims.store
  | .entry => lift admitted.pub.entry (slice x.x 0 6)
  | .next => x.claims.nextPC + (∏ i, x.r₃ i) * lift admitted.pub.final (slice x.x 0 6)
  | .kappa => 1

/-- **The input claims hold** for the witness `bits`: every term's claimed value is its true value.
The fetched and next conjuncts restate claims that earlier stages leave: `bytecodeTerms_iff`
(`Router/BytecodeSeam.lean`) shows that they hold exactly when the values that `router.cycles` sends
are the true openings (`FetchedAgree`), and the completeness proof of the tail derives them from the
outputs of the memory stages (`completeAt_rv64iTail`, `TailCert.lean`). The entry conjunct is a
condition on the witness that only this stage tests; the membership conjunct depends only on the
public program and the final PC of the admitted proof header (module docstring). -/
def BytecodeInputHolds (x : BytecodeInput admitted) (bits : BitTable admitted) : Prop :=
  ∀ t, claimedValue x t = termTrueValue x bits t

/-- **The combined input claim** `c_in = ∑_t γ_t c_t`. -/
def inputClaim (x : BytecodeInput admitted) (γ : BytecodeTerm → F128) : F128 :=
  ∑ t, γ t * claimedValue x t

/-- **The polynomial of the batch** in the `b` address variables, `g = ∑_t γ_t ρ̃_t Ã_t`.
`crates/binary-jolt-verifier/src/claims/bytecode_read.rs::BytecodeReadAddressSymbolic`
(`input_expression`, lines 561-674), with the row functions of
`crates/binary-jolt-verifier/src/public/bytecode.rs::BytecodeWeights::row_parts` (lines 522-550) -/
def bytecodeSummand (x : BytecodeInput admitted) (γ : BytecodeTerm → F128)
    (bits : BitTable admitted) : MvPolynomial (Fin admitted.logKBytecode) F128 :=
  ∑ t, C (γ t) * onePartProd [termRow x t, termTable x bits t]

/-- **The claim after the draw**: the combined claim is the sum of `g` over the rows. -/
def BytecodeSumHolds (x : WithValue (BytecodeInput admitted) (BytecodeTerm → F128))
    (bits : BitTable admitted) : Prop :=
  inputClaim x.claims x.value = Hosted.cubeSum (bytecodeSummand x.claims x.value bits)

/-- **The fold `h_e` of group `e`** at the address point `a`: `∑_{t ∈ e} γ_t ρ̃_t(a)`.
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::finish` (lines 467-501) -/
def bytecodeFold (x : BytecodeInput admitted) (γ : BytecodeTerm → F128)
    (a : Fin admitted.logKBytecode → F128) (e : BytecodeGroup) : F128 :=
  ∑ t, if t.group = some e then γ t * mleAt a (termRow x t) else 0

/-- **The true address claim** `z_bc = ∑_e h_e R̃_e(a)` at the address point `a`, the extension
at `a` of `Tables.bytecodeAddressClaim`, which the prover computes in
`crates/binary-jolt-prover/src/optimized/address.rs::AddressKernel::output_claims`
(lines 252-266). -/
def trueAddressClaim (x : BytecodeInput admitted) (γ : BytecodeTerm → F128)
    (a : Fin admitted.logKBytecode → F128) (bits : BitTable admitted) : F128 :=
  ∑ e, bytecodeFold x γ a e * mleAt a (bytecodeReadTable x bits e)

variable (admitted)

/-- **The output of `memory.bytecode`**: the input record, the coefficients `γ`, the address
point `a_bc` and the address claim `z_bc`. The Rust `Output` holds the address claim, `a_bc`, the
folds `bytecode_folds` (line 55) and the column point, and no input record: the caller passes the
router outputs to each later stage
(`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify`, lines 110-114). Keeping the
input here is a modelling choice that lets later claims be stated at the output; `Stage.Keeps`
says the two readings agree. The folds are `bytecodeFold` of the kept input, `γ` and `a_bc`.
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::Output` (lines 50-59) -/
structure BytecodeOutput where
  /-- The input record. -/
  input : BytecodeInput admitted
  /-- The coefficients `γ`. -/
  γ : BytecodeTerm → F128
  /-- The address point `a_bc`, the round challenges. -/
  aBc : Fin admitted.logKBytecode → F128
  /-- The address claim `z_bc`. -/
  zBc : F128

variable {admitted}

/-- **The true output claim**: `z_bc` is the true address claim at `a_bc`. -/
def BytecodePost (y : BytecodeOutput admitted) (bits : BitTable admitted) : Prop :=
  y.zBc = trueAddressClaim y.input y.γ y.aBc bits

/-! ## The stage -/

variable (admitted) {O : OracleBundle} (bitsOf : O.Data → BitTable admitted)

/-- **The batch of `memory.bytecode`**: one member over the `b` address rounds of degree two,
from the claim after the draw. Its term at the sent `z_bc` is
`z_bc + γ_κ eq(f, a) ∑_y col_y(a)` (`variantColumnSum`).
`crates/binary-jolt-verifier/src/stages/memory/bytecode/mod.rs::MemoryBytecodeBatchSumchecks`
(lines 20-24), the term
`crates/binary-jolt-verifier/src/claims/bytecode_read.rs::BytecodeReadAddressSymbolic::output_value`
(lines 487-511) -/
def bytecodeBatch : Batch O (WithValue (BytecodeInput admitted) (BytecodeTerm → F128))
    (BytecodeOutput admitted) where
  Member := Unit
  rounds := admitted.logKBytecode
  window _ := .full
  degree _ := 2
  degree_pos _ := by omega
  deferred := none
  Points := Fin admitted.logKBytecode → F128
  SentOut := F128
  points _ r := r
  claim x _ := inputClaim x.claims x.value
  term x a z _ := z + x.value .kappa * eqFinalAt a * variantColumnSum a
  makeOutput x a _ z _ := ⟨x.claims, x.value, a, z⟩
  summand x d _ := bytecodeSummand x.claims x.value (bitsOf d)
  honestSent x a d := trueAddressClaim x.claims x.value a (bitsOf d)
  Pre x d := BytecodeSumHolds x (bitsOf d)
  Post y d := BytecodePost y (bitsOf d)

/-- **The bytecode mirror claim as a side family of the batch**, one polynomial per tested
bytecode chunk (`bytecodeMirrorPoly`), of degree at most two in each address round. -/
def bytecodeMirror : (bytecodeBatch admitted bitsOf).Side
    {c // c ∈ bytecodeMirrorChunks admitted} where
  poly x d := bytecodeMirrorPoly admitted x.claims.r₃ (bitsOf d)
  degree_le _ _ := degreeOf_bytecodeMirrorPoly_le admitted _ _
  post y d := BytecodeMirrorPending admitted y.input.r₃ y.aBc (bitsOf d)
  post_iff x d r _ _ _ :=
    (bytecodeMirrorPoly_eval_eq_zero_iff admitted x.claims.r₃ (bitsOf d) r).symm

/-- **The draw of `γ`**, from the input claims and the mirror claim to the claim after the draw
and the mirror claim, which the draw does not touch. From false input claims the draw makes the
claim after the draw true with probability at most `1 / |F|`: the claim is affine in `γ`.
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::draw_host_challenges`
(lines 354-363) -/
def bytecodeDraw : Stage O (BytecodeInput admitted)
    (WithValue (BytecodeInput admitted) (BytecodeTerm → F128)) :=
  drawStage (BytecodeTerm → F128)
    (fun x d => BytecodeInputHolds x (bitsOf d) ∧ BytecodeMirrorRestricted admitted x.r₃ (bitsOf d))
    (fun x d => BytecodeSumHolds x (bitsOf d) ∧
      BytecodeMirrorRestricted admitted x.claims.r₃ (bitsOf d))
    (Fintype.card F128 : ℝ≥0∞)⁻¹

/-- **The public halt check** of `memory.bytecode`: the verifier checks that the final row of the
public program is the halt that the statement's panic bit claims (`haltCheck`), and passes the
input record on. It reads only public data: no prover message and no challenge. Its input claims
are `BytecodeInputHolds`, `BytecodeMirrorRestricted` and `FinalRowHalts`. Its output claims are
the first two, which are the input claims of the draw. A false
`FinalRowHalts` fails the check (`haltCheck_iff`), so the check adds no error.
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::check_public_halt`
(lines 325-349), which `draw_host_challenges` (lines 354-363) runs right before the draw of `γ` -/
def haltCheckStage : Stage O (BytecodeInput admitted) (BytecodeInput admitted) :=
  checkStage "public halt" (fun _ => haltCheck admitted) id
    (fun x d => BytecodeInputHolds x (bitsOf d) ∧
      BytecodeMirrorRestricted admitted x.r₃ (bitsOf d) ∧
      FinalRowHalts admitted.widths admitted.pub admitted.statement.panic)
    fun x d => BytecodeInputHolds x (bitsOf d) ∧ BytecodeMirrorRestricted admitted x.r₃ (bitsOf d)

/-- **The address reduction of `memory.bytecode`** (steps 2-7 of `memoryBytecodeStage`): the
verifier draws `γ` (`bytecodeDraw`), then runs the batch with its mirror side. It draws `β`, runs
the `b` rounds, receives `z_bc` and checks
`v' = β (z_bc + γ_κ eq(f, a_bc) ∑_y col_y(a_bc))`. It goes from `BytecodeInputHolds` and
`BytecodeMirrorRestricted` to the true address claim `BytecodePost` and
`BytecodeMirrorPending`. -/
def bytecodeAddressStage : Stage O (BytecodeInput admitted) (BytecodeOutput admitted) :=
  (bytecodeDraw admitted bitsOf).seq ((bytecodeBatch admitted bitsOf).stageWithSide
    (bytecodeMirror admitted bitsOf)) id

/-- **`memory.bytecode`** for the RV64I public program, from the input claims
(`BytecodeInputHolds`), `BytecodeMirrorRestricted` and the claimed halt (`FinalRowHalts`) to the
true address claim (`BytecodePost`) and `BytecodeMirrorPending`:

1. The verifier checks that the final row is the claimed halt (`haltCheckStage`).
2. It draws `γ` (`bytecodeDraw`).
3. It draws the batching coefficient `β`.
4. The `b` rounds of degree two run from `β c_in`, ending at `a_bc` with the final value `v'`.
   In each round the prover sends the round polynomial without its coefficient of `X`, which
   the verifier recovers from the round's target, so the round checks hold by construction and
   the terminal check of step 6 is the test.
5. The prover sends `z_bc`.
6. The verifier checks `v' = β (z_bc + γ_κ eq(f, a_bc) ∑_y col_y(a_bc))`.
7. It outputs `z_bc` at `a_bc` with `γ`, from which it computes the folds (`bytecodeFold`).

The mirror claim, which `router.cycles` leaves and `reduce.cycles` tests in the end, adds no
message and no check. Rust also makes two checks on public data before step 1, when it builds
the batch (`check_aperture`, `check_final_pc`). The model omits them, and soundness for the model
still bounds Rust. Completeness for Rust also needs the condition that `check_aperture` tests;
`check_final_pc` rejects only runs whose membership claim is false (module
docstring). The error is `0` at the halt check, `1 / |F|` at `γ`, `1 / |F|` at `β` and `2 / |F|`
at each of the `b` rounds (`memoryBytecodeStage_errBound`). -/
def memoryBytecodeStage : Stage O (BytecodeInput admitted) (BytecodeOutput admitted) :=
  (haltCheckStage admitted bitsOf).seq (bytecodeAddressStage admitted bitsOf) id

/-- **The input claims of `memory.bytecode`**: every term's claimed value is its true value
(`BytecodeInputHolds`), the bytecode mirror claim that `router.cycles` leaves at `r₃`
(`BytecodeMirrorRestricted`), and the final row of the public program is the halt that the
statement's panic bit claims (`FinalRowHalts`), which the halt check tests. -/
theorem memoryBytecodeStage_pre (x : BytecodeInput admitted) (d : O.Data) :
    (memoryBytecodeStage admitted bitsOf).Pre x d ↔
      BytecodeInputHolds x (bitsOf d) ∧ BytecodeMirrorRestricted admitted x.r₃ (bitsOf d) ∧
        FinalRowHalts admitted.widths admitted.pub admitted.statement.panic :=
  Iff.rfl

/-- **The output claims of `memory.bytecode`**: `z_bc` is the true address claim at `a_bc`
(`BytecodePost`), and the bytecode mirror claim is pending at `a_bc` for `reduce.cycles`
(`BytecodeMirrorPending`). -/
theorem memoryBytecodeStage_post (y : BytecodeOutput admitted) (d : O.Data) :
    (memoryBytecodeStage admitted bitsOf).Post y d ↔
      BytecodePost y (bitsOf d) ∧ BytecodeMirrorPending admitted y.input.r₃ y.aBc (bitsOf d) :=
  Iff.rfl

/-- **The error of `memory.bytecode`** is `(2b + 2) / |F|`: `0` at the halt check, which draws
nothing, `1 / |F|` at `γ`, `1 / |F|` at `β` and `2 / |F|` at each of the `b` rounds. -/
theorem memoryBytecodeStage_errBound : (memoryBytecodeStage admitted bitsOf).errBound =
    (2 * admitted.logKBytecode + 2 : ℝ≥0∞) / Fintype.card F128 := by
  have q : (Fintype.card F128 : NNReal) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have degree (j) : (bytecodeBatch admitted bitsOf).degree j = 2 := rfl
  have rounds : (bytecodeBatch admitted bitsOf).rounds = admitted.logKBytecode := rfl
  simp only [memoryBytecodeStage, haltCheckStage, checkStage, bytecodeAddressStage, Stage.seq,
    zero_add, bytecodeDraw, drawStage, Batch.stageWithSide, BatchSpec.errBound, degree,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, rounds, nsmul_eq_mul,
    Nat.cast_ofNat, ENNReal.coe_div q]
  push_cast [div_eq_mul_inv]
  ring

/-- **The block of `memory.bytecode`**: the halt check, then the address reduction (the draw of
`γ` and then the batch). -/
def memoryBytecode : Choreo.OracleScript (BytecodeInput admitted) O (BytecodeOutput admitted) O
    (memoryBytecodeStage admitted bitsOf).spec Unit Unit :=
  protocol
    input x
    run checked ← fun _ => (haltCheckStage admitted bitsOf).script x
    run y, oracles o ← fun _ => (bytecodeAddressStage admitted bitsOf).script checked
    output y, oracles o

/-- **The block is the script of the stage**, by definition. -/
theorem memoryBytecode_eq_script :
    memoryBytecode admitted bitsOf = (memoryBytecodeStage admitted bitsOf).script :=
  rfl

/-- **The block of the address reduction**: the draw of `γ`, then the batch. The mirror side of
the batch adds no message and no check, so the batch's script stands for it. -/
def bytecodeAddress : Choreo.OracleScript (BytecodeInput admitted) O (BytecodeOutput admitted) O
    (bytecodeAddressStage admitted bitsOf).spec Unit Unit :=
  protocol
    input checked
    run drawn ← fun _ => (bytecodeDraw admitted bitsOf).script checked
    run y, oracles o ← fun _ => (bytecodeBatch admitted bitsOf).stage.script drawn
    output y, oracles o

/-- **The block of the address reduction is the script of its stage**, by definition. -/
theorem bytecodeAddress_eq_script :
    bytecodeAddress admitted bitsOf = (bytecodeAddressStage admitted bitsOf).script :=
  rfl

/-- **The transcript of the address reduction**: `γ`, `β`, the rounds and `z_bc`. -/
def bytecodeAddressTranscript (γ : BytecodeTerm → F128) (β : Unit → F128)
    (rounds : OracleTranscript (bytecodeBatch admitted bitsOf).roundsSpec) (z : F128) :
    OracleTranscript (bytecodeAddressStage admitted bitsOf).spec :=
  (bytecodeDraw admitted bitsOf).seqTranscript (input := id)
    (bytecodeBatch admitted bitsOf).stage ⟨γ, ⟨⟩⟩
    ((bytecodeBatch admitted bitsOf).transcript β rounds z)

/-- **The transcript of `memory.bytecode`**: the halt check sends and draws nothing, then `γ`,
`β`, the rounds and `z_bc`. -/
def bytecodeTranscript (γ : BytecodeTerm → F128) (β : Unit → F128)
    (rounds : OracleTranscript (bytecodeBatch admitted bitsOf).roundsSpec) (z : F128) :
    OracleTranscript (memoryBytecodeStage admitted bitsOf).spec :=
  (haltCheckStage admitted bitsOf).seqTranscript (input := id)
    (bytecodeAddressStage admitted bitsOf) ⟨⟩
    (bytecodeAddressTranscript admitted bitsOf γ β rounds z)

/-- **The verifier's checks of the address reduction**, in transcript order (steps 2-7 of
`memoryBytecodeStage`): the round checks of the rounds from `β c_in`, with each coefficient of
`X` recovered from its target (`decode`), which give `a_bc` and `v'`, then the terminal check,
and the output `z_bc` at `a_bc` with `γ`. -/
theorem eval_bytecodeAddressStage (x : BytecodeInput admitted) (d : O.Data)
    (γ : BytecodeTerm → F128) (β : Unit → F128)
    (rounds : OracleTranscript (bytecodeBatch admitted bitsOf).roundsSpec) (z : F128) :
    ((bytecodeAddressStage admitted bitsOf).script x).eval d
        (bytecodeAddressTranscript admitted bitsOf γ β rounds z) =
      let B := bytecodeBatch admitted bitsOf
      let claim := β () * inputClaim x γ
      let tr := B.decode claim rounds
      let a := B.point tr
      let v' := B.finalValue claim tr
      (B.roundChecks claim tr ++
          [⟨"terminal", decide (v' = β () * (z + γ .kappa * eqFinalAt a * variantColumnSum a))⟩],
        ⟨x, γ, a, z⟩, d) := by
  dsimp -zeta only [bytecodeAddressStage, bytecodeDraw, bytecodeAddressTranscript]
  refine (eval_drawStage_seq (bytecodeBatch admitted bitsOf) _ x d γ β rounds z).trans ?_
  have one (f : (bytecodeBatch admitted bitsOf).Member → F128) : ∑ m, f m = f () :=
    Fintype.sum_unique (ι := Unit) f
  simp only [BatchSpec.Terminal, BatchSpec.residual, BatchSpec.combinedClaim, one,
    show (bytecodeBatch admitted bitsOf).deferred = none from rfl,
    ne_eq, not_true_eq_false, false_or, Option.map_none]
  erw [BatchSpec.expected_of_full _ (fun _ => rfl) rfl, one]
  rfl

/-- **The verifier's checks**, in transcript order (steps 1-7 of `memoryBytecodeStage`): the
public halt check (`haltCheck`), then the round checks of the rounds from `β c_in`, with each
coefficient of `X` recovered from its target (`decode`), which give `a_bc` and `v'`, then the
terminal check, and the output `z_bc` at `a_bc` with `γ`. Because each coefficient of `X` is
recovered from the target, the round checks pass on every transcript
(`roundChecks_decodeRounds`), so the halt check and the terminal check are the tests. Rust's
other checks on public data before step 1 are omitted (module docstring).
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::check_public_halt`
(lines 325-349) makes the halt check, and `native_terminal` (lines 1039-1055) the terminal check,
with the term of
`crates/binary-jolt-verifier/src/claims/bytecode_read.rs::BytecodeReadAddressSymbolic::output_value`
(lines 487-511). -/
theorem eval_memoryBytecode (x : BytecodeInput admitted) (d : O.Data) (γ : BytecodeTerm → F128)
    (β : Unit → F128) (rounds : OracleTranscript (bytecodeBatch admitted bitsOf).roundsSpec)
    (z : F128) :
    (memoryBytecode admitted bitsOf x).eval d (bytecodeTranscript admitted bitsOf γ β rounds z) =
      let B := bytecodeBatch admitted bitsOf
      let claim := β () * inputClaim x γ
      let tr := B.decode claim rounds
      let a := B.point tr
      let v' := B.finalValue claim tr
      (⟨"public halt", haltCheck admitted⟩ :: (B.roundChecks claim tr ++
          [⟨"terminal", decide (v' = β () * (z + γ .kappa * eqFinalAt a * variantColumnSum a))⟩]),
        ⟨x, γ, a, z⟩, d) := by
  rw [memoryBytecode_eq_script]
  refine (Stage.eval_seq (haltCheckStage admitted bitsOf) (bytecodeAddressStage admitted bitsOf) id
    x d ⟨⟩ (bytecodeAddressTranscript admitted bitsOf γ β rounds z)).trans ?_
  exact congrArg (fun r => (⟨"public halt", haltCheck admitted⟩ :: r.1, r.2.1, r.2.2))
    (eval_bytecodeAddressStage admitted bitsOf x d γ β rounds z)

end BinaryJoltQed.Piop.Stages
