import BinaryJoltQed.Constraints.Run.Defs.Tables
import BinaryJoltQed.Piop.Stages.HostedBatch
import BinaryJoltQed.Piop.Stages.Memory.Bytecode

/-!
# `memory.bytecode` on configured rows

Under a configuration with add-ons the verifier reads the public program in the configured
encoding: the dense variant list of the configuration fixes the selector of each variant, so the
halt variant and the variant lanes sit at other positions than under RV64I
(`crates/binary-jolt-arith/src/configuration.rs::Configuration::selector`, lines 122-129). The
stage keeps the reduction of the RV64I stage (`Memory/Bytecode.lean`), read on the configured
rows, with two changes.

* The halt check reads the configured selector of the halt variant, and holds exactly when
  `Constraints.Run.FinalRowHalts` of the configuration does.
* The input claim has *added router terms* after the 17 native terms: Rust draws one coefficient
  for each added claim after the 17 native ones
  (`crates/binary-jolt-verifier/src/stages/memory/bytecode/bytecode_read.rs::draw_challenges`,
  lines 384-438). Each added term `a` has a public row value `ρ_a` and a claimed value `c_a`; its
  true value is `∑_k ρ_a(k) R_router[k]`, so it joins the router fold
  (`crates/binary-jolt-verifier/src/public/bytecode.rs::BytecodeWeights::row_parts`, lines
  532-540). The `Advice` consumer and the straddle code are such terms. The draw of the
  coefficients is one uniform draw of `γ : BytecodeTerm ⊕ A → F`.

A `BytecodeView` holds what the stage reads of an admitted proof: the stage layout, the
configuration, the configured public rows with their packed-row identities and PC range, and the
panic bit. The stage takes its input claims in any record `J` that `inp` reads as `Input`, and
writes its output in any record `Out` that `mk` and `fst` translate from and to `Output`.

## Main definitions

* `BytecodeView`, `BytecodeView.haltCheck`, `BytecodeView.FinalRowHalts`,
  `BytecodeView.haltCheckStage`: the view and the halt check on its rows.

## Main statements

* `BytecodeView.haltCheck_iff`: the halt check holds exactly when the final row is the claimed
  halt: the configured packed-row identities give an invalid row no variant selector, so a row
  that selects the halt variant is valid.
* `BytecodeView.Points`, `BytecodeView.Input`, `BytecodeView.Output`: the claims.
* `BytecodeView.trueValue`, `BytecodeView.claimed`, `BytecodeView.InputHolds`,
  `BytecodeView.SumHolds`, `BytecodeView.trueAddressClaim`, `BytecodeView.Post`.
* `BytecodeView.batch`, `BytecodeView.mirror`, `BytecodeView.draw`: the pieces.
* `BytecodeView.addressStage`, `BytecodeView.stage`, `BytecodeView.hostedAddressStage`,
  `BytecodeView.hostedStage`: the stage with no hosted member and with a hosted group.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive Interaction OracleComp
open MvPolynomial (C)
open BinaryJoltQed.Protocol
open BinaryJoltQed.Protocol.EvalContext (mleAt slice)
open BinaryJoltQed.Protocol.Tables (BytecodeGroup PublicRows)
open BinaryJoltQed.Bytecode (Configuration)
open BinaryJoltQed.Verifier.Transcript (F128)
open scoped ENNReal

/-- **What `memory.bytecode` reads of an admitted proof**: the layout, the configuration, the
lowest program address, the panic bit, and the public rows in the configured encoding with their
packed-row identities and PC range.
`crates/binary-jolt-verifier/src/stages/memory/bytecode/bytecode_read.rs::BytecodeReadAddress::new`
(lines 50-75) -/
structure BytecodeView where
  /-- The trace exponent and the chunk widths. -/
  layout : StageLayout
  /-- The configuration of the codec. -/
  configuration : Configuration
  /-- The lowest program address, the base of the packed PC lanes. -/
  lowest : BitVec 64
  /-- The panic bit of the statement, which picks the halt variant. -/
  panic : Bool
  /-- The public rows in the configured encoding. -/
  pub : PublicRows layout.logKRam layout.logKBytecode
  /-- The rows satisfy the packed-row identities of `configuration`. -/
  encoded : Configured.RowsEncoded configuration lowest pub
  /-- The PC base is aligned and the address range does not wrap. -/
  pcRange : pub.PcRangeFits

namespace BytecodeView

variable (V : BytecodeView)

/-! ## The halt check -/

/-- `Configured.SelectsVariant` is decided by a scan of the 64 selector positions. -/
instance {cfg : Configuration} {w : Layout.ChunkWidths}
    (pub : PublicRows (Tables.logKRam w) (Tables.logKBytecode w))
    (k : Fin (2 ^ Tables.logKBytecode w)) (v : Bytecode.Variant) :
    Decidable (Configured.SelectsVariant cfg w pub k v) := by
  unfold Configured.SelectsVariant; infer_instance

/-- **The halt check on the configured rows**: the checked final row exists, sets the configured
selector of `haltVariant panic`, has zero low 32 immediate bits, and its two source register
indicators have equal XORs.
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::check_public_halt`
(lines 332-356), which passes `view.configuration()` to `HaltSuccessor::matches_encoded`
(lines 344-349). -/
def haltCheck : Bool :=
  match V.pub.finalRow with
  | none => false
  | some f =>
    decide (Configured.SelectsVariant V.configuration V.layout.widths V.pub f
        (haltVariant V.panic)) &&
      decide ((V.pub.imm f).setWidth 32 = 0#32) &&
      decide (registerXor (V.pub.rs1Ra f) = registerXor (V.pub.rs2Ra f))

/-- **The claimed halt** on the configured rows: `Constraints.Run.FinalRowHalts` of the
configuration at the panic bit. -/
def FinalRowHalts : Prop :=
  Constraints.Run.FinalRowHalts V.configuration V.layout.widths V.pub V.panic

/-- On the configured rows, a row that selects a variant is valid: the configured packed-row
identities give an invalid row no variant selector. -/
theorem valid_of_selectsVariant {f : Fin (2 ^ V.layout.logKBytecode)} {v : Bytecode.Variant}
    (h : Configured.SelectsVariant V.configuration V.layout.widths V.pub f v) :
    V.pub.valid f = true := by
  obtain ⟨q, hq, -⟩ := h
  by_contra hv
  have := (V.encoded.invalid f ((Bool.not_eq_true _).mp hv)).1 q
  exact absurd (hq.symm.trans this) (by decide)

/-- **The halt check holds exactly when the final row is the claimed halt** under the
configuration. -/
theorem haltCheck_iff : V.haltCheck = true ↔ V.FinalRowHalts := by
  unfold haltCheck FinalRowHalts Constraints.Run.FinalRowHalts
  constructor
  · intro h
    split at h
    · cases h
    · rename_i f hf
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hs, hi⟩, hr⟩ := h
      exact ⟨V.pcRange, f, hf, V.valid_of_selectsVariant hs, hs, hi, hr⟩
  · rintro ⟨-, f, hf, -, hs, hi, hr⟩
    rw [hf]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨hs, hi⟩, hr⟩

/-- **The public halt check** as a stage that forwards the claims `P` of the next stage: from
`P (next x)` and the claimed halt to `P (next x)`. It reads only public data. `next` lets the
check also embed its input.
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::draw_host_challenges`
(lines 361-370) runs the check right before the draw of the coefficients. -/
def haltCheckStage {O : OracleBundle} {In Out : Type} (next : In → Out)
    (P : Out → O.Data → Prop) : Stage O In Out :=
  checkStage "public halt" (fun _ => V.haltCheck) next (fun x d => P (next x) d ∧ V.FinalRowHalts)
    P

/-! ## The claims -/

variable (L : StageLayout) (A : Type)

/-- **The points and claims of `memory.bytecode` that its terms read**: the slot point `x`, the
register point `a_reg` (the top five coordinates of the RAM address point), the cycle points
`r₃`, `r₄`, `r₅` and the 15 fetched claims.
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::from_upstream`
(lines 131-153) -/
structure Points where
  /-- The slot point `x`; `p = x_{0:6}` is the bit point and the kind points are slices of it. -/
  x : Fin 17 → F128
  /-- The register point `a_reg`. -/
  aReg : Fin 5 → F128
  /-- The cycle point `r₃` of `router.cycles`. -/
  r₃ : Fin L.logT → F128
  /-- The cycle point `r₄` of `memory.read`. -/
  r₄ : Fin L.logT → F128
  /-- The cycle point `r₅` of `memory.value`. -/
  r₅ : Fin L.logT → F128
  /-- The claimed openings that `router.cycles`, `memory.read` and `memory.value` leave. -/
  claims : Verifier.Stages.Memory.Bytecode.Claims

/-- **The input claims**: the points and fetched claims, and the claimed value of each added
term, zero when its producer is absent. -/
structure Input where
  /-- The points and the fetched claims. -/
  points : Points L
  /-- The claimed value of each added term. -/
  added : A → F128

/-- **The output of `memory.bytecode`**: the input record, the coefficients, the address point
`a_bc` and the address claim `z_bc`.
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::Output` (lines 50-59) -/
structure Output (J : Type) where
  /-- The input record. -/
  input : J
  /-- The 17 native coefficients and one coefficient per added term. -/
  γ : BytecodeTerm ⊕ A → F128
  /-- The address point `a_bc`, the round challenges. -/
  aBc : Fin L.logKBytecode → F128
  /-- The address claim `z_bc`. -/
  zBc : F128

variable {L A}

/-- `eq(f, u)` for the final row `f` of `pub`, zero when the final PC has no row. -/
def eqFinal {a b : ℕ} (pub : PublicRows a b) (u : Fin b → F128) : F128 :=
  match pub.finalRow with
  | some f => eq (bits f) u
  | none => 0

/-- **The row function `ρ_t` of a native term**, read on the public rows `pub`, as `termRow` of
the RV64I stage.
`crates/binary-jolt-verifier/src/public/bytecode.rs::BytecodeWeights::row_parts`
(lines 522-550) -/
def nativeRow {a b : ℕ} (pub : PublicRows a b) (x : Points L) :
    BytecodeTerm → Fin (2 ^ b) → F128
  | .imm => fun k => lift (pub.imm k) (slice x.x 0 6)
  | .fallThroughPC => fun k => lift (pub.ft k) (slice x.x 0 6)
  | .pcPlusImm => fun k => lift (pub.pcImm k) (slice x.x 0 6)
  | .pc | .entry | .next => fun k => lift (pub.pc k) (slice x.x 0 6)
  | .variant => fun k => mleAt (slice x.x 10 6) fun q => Tables.ofBool (pub.variant k q)
  | .shiftKind => fun k => mleAt (slice x.x 12 3) fun q => Tables.ofBool (pub.shiftKind k q)
  | .accessKind => fun k => mleAt (slice x.x 11 4) fun q => Tables.ofBool (pub.accessKind k q)
  | .keyKind => fun k => mleAt (slice x.x 14 3) fun q => Tables.ofBool (pub.keyKind k q)
  | .branch => fun k => Tables.ofBool (pub.branch k)
  | .rs1Ra => fun k => mleAt x.aReg fun u => Tables.ofBool (pub.rs1Ra k u)
  | .rs2Ra => fun k => mleAt x.aReg fun u => Tables.ofBool (pub.rs2Ra k u)
  | .rdWaRead | .rdWaWrite => fun k => mleAt x.aReg fun u => Tables.ofBool (pub.rdWa k u)
  | .store => fun k => Tables.ofBool (pub.store k)
  | .kappa => fun k => eqFinal pub (bits k)

/-- **The claimed value of a native term**, read on the public rows `pub`, as `claimedValue` of
the RV64I stage.
`crates/binary-jolt-verifier/src/claims/bytecode_read.rs::BytecodeReadAddressSymbolic`
(`input_expression`, lines 565-678) -/
def nativeClaimed {a b : ℕ} (pub : PublicRows a b) (x : Points L) : BytecodeTerm → F128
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
  | .entry => lift pub.entry (slice x.x 0 6)
  | .next => x.claims.nextPC + (∏ i, x.r₃ i) * lift pub.final (slice x.x 0 6)
  | .kappa => 1

/-- Lane `y` of the configured packed bytecode sheet as a table over the bytecode rows. -/
def column (y : Fin 256) : Fin (2 ^ V.layout.logKBytecode) → F128 :=
  fun k => Tables.ofBool (Configured.packedSheet V.configuration V.lowest V.pub k y)

/-- The configured variant lane `y` as a lane of the 256-lane sheet. -/
def variantLane (y : Fin (Configured.variantCount V.configuration)) : Fin 256 :=
  Fin.castLE ((Configured.variantCount_le _).trans (by decide)) y

/-- **The sum of the configured variant lanes** of packed row `k`, one at a valid row.
`crates/binary-jolt-verifier/src/claims/bytecode_read.rs::BytecodeReadAddressSymbolic::membership`
(lines 517-530) -/
def laneSum (k : Fin (2 ^ V.layout.logKBytecode)) : F128 :=
  ∑ y, V.column (V.variantLane y) k

/-- **The sum of the configured variant columns at `a`**, the extension of `laneSum`.
`crates/binary-jolt-verifier/src/claims/bytecode_read.rs::BytecodeReadAddressSymbolic::output_value`
(lines 491-515) -/
def columnSum (a : Fin V.layout.logKBytecode → F128) : F128 :=
  ∑ y, mleAt a (V.column (V.variantLane y))

/-- **The weighted bytecode table** `R_e[k] = ∑_j E_e(j) BcRa[k, j]` of group `e`. -/
def readTable (x : Points L) (bits : L.BitTable) (e : BytecodeGroup) :
    Fin (2 ^ L.logKBytecode) → F128 :=
  Tables.bytecodeWeighted L.widths (bitsField bits)
    (Tables.bytecodeCycleWeight x.r₃ x.r₄ x.r₅ e)

/-- **The cycle-weight group of each term**: the native group, and the router group for every
added term, whose row value joins the router fold.
`crates/binary-jolt-verifier/src/public/bytecode.rs::BytecodeWeights::row_parts` (lines 532-540) -/
def group : BytecodeTerm ⊕ A → Option BytecodeGroup :=
  Sum.elim BytecodeTerm.group fun _ => some .router

variable [Fintype A] (addedRow : A → Fin (2 ^ V.layout.logKBytecode) → F128)

/-- **The row function of each term**: `nativeRow` on the configured rows for a native term, the
public row value `addedRow a` for an added term. -/
def row (x : Points V.layout) : BytecodeTerm ⊕ A → Fin (2 ^ V.layout.logKBytecode) → F128 :=
  Sum.elim (nativeRow V.pub x) addedRow

/-- **The witness table of each term**: the weighted bytecode table of its group, and the lane
sum for the membership term. -/
def table (x : Points V.layout) (bits : V.layout.BitTable) (s : BytecodeTerm ⊕ A) :
    Fin (2 ^ V.layout.logKBytecode) → F128 :=
  match group s with
  | some e => readTable x bits e
  | none => V.laneSum

/-- **The true value of term `s`**, `∑_k ρ_s(k) A_s(k)`. -/
def trueValue (x : Points V.layout) (bits : V.layout.BitTable) (s : BytecodeTerm ⊕ A) : F128 :=
  ∑ k, V.row addedRow x s k * V.table x bits s k

/-- **The claimed value of term `s`**: `nativeClaimed` on the configured rows for a native term,
the claim `x.added a` for an added term. -/
def claimed (x : Input V.layout A) : BytecodeTerm ⊕ A → F128 :=
  Sum.elim (nativeClaimed V.pub x.points) x.added

/-- **The input claims hold** for the witness `bits`: every term's claimed value is its true
value. -/
def InputHolds (x : Input V.layout A) (bits : V.layout.BitTable) : Prop :=
  ∀ s, V.claimed x s = V.trueValue addedRow x.points bits s

/-- **The combined input claim** `c_in = ∑_s γ_s c_s`. -/
def inputClaim (x : Input V.layout A) (γ : BytecodeTerm ⊕ A → F128) : F128 :=
  ∑ s, γ s * V.claimed x s

/-- **The polynomial of the batch** in the `b` address variables, `g = ∑_s γ_s ρ̃_s Ã_s`. -/
def summand (x : Points V.layout) (γ : BytecodeTerm ⊕ A → F128) (bits : V.layout.BitTable) :
    MvPolynomial (Fin V.layout.logKBytecode) F128 :=
  ∑ s, C (γ s) * onePartProd [V.row addedRow x s, V.table x bits s]

/-- **The claim after the draw**: the combined claim is the sum of `g` over the rows. -/
def SumHolds (x : Input V.layout A) (γ : BytecodeTerm ⊕ A → F128) (bits : V.layout.BitTable) :
    Prop :=
  V.inputClaim x γ = Hosted.cubeSum (V.summand addedRow x.points γ bits)

/-- **The fold `h_e` of group `e`** at the address point `a`: `∑_{s ∈ e} γ_s ρ̃_s(a)`.
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::finish` (lines 493-530) -/
def fold (x : Points V.layout) (γ : BytecodeTerm ⊕ A → F128)
    (a : Fin V.layout.logKBytecode → F128) (e : BytecodeGroup) : F128 :=
  ∑ s, if group s = some e then γ s * mleAt a (V.row addedRow x s) else 0

/-- **The true address claim** `z_bc = ∑_e h_e R̃_e(a)` at the address point `a`. -/
def trueAddressClaim (x : Points V.layout) (γ : BytecodeTerm ⊕ A → F128)
    (a : Fin V.layout.logKBytecode → F128) (bits : V.layout.BitTable) : F128 :=
  ∑ e, V.fold addedRow x γ a e * mleAt a (readTable x bits e)

variable {J : Type} (inp : J → Input V.layout A)

/-- **The true output claim**: `z_bc` is the true address claim at `a_bc`. -/
def Post (y : Output V.layout A J) (bits : V.layout.BitTable) : Prop :=
  y.zBc = V.trueAddressClaim addedRow (inp y.input).points y.γ y.aBc bits

/-! ## The pieces of the stage -/

variable {O : OracleBundle} (bitsOf : O.Data → V.layout.BitTable) {I Out : Type} (rec : I → J)
  (mk : Output V.layout A J → Out) (fst : Out → Output V.layout A J)

/-- **The native batch**: one member over the `b` address rounds of degree two, from the claim
after the draw on the input record `rec x`. Its term at the sent `z_bc` is
`z_bc + γ_κ eq(f, a) ∑_y col_y(a)` over the configured variant lanes. The output record is
`mk ⟨rec x, γ, a, z_bc⟩`, from which `fst` reads the output back.
`crates/binary-jolt-verifier/src/stages/memory/bytecode/mod.rs::MemoryBytecodeBatchSumchecks`
(lines 21-25), the term
`crates/binary-jolt-verifier/src/claims/bytecode_read.rs::BytecodeReadAddressSymbolic::output_value`
(lines 491-515) -/
def batch : Batch O (WithValue I (BytecodeTerm ⊕ A → F128)) Out where
  Member := Unit
  rounds := V.layout.logKBytecode
  window _ := .full
  degree _ := 2
  degree_pos _ := by omega
  deferred := none
  Points := Fin V.layout.logKBytecode → F128
  SentOut := F128
  points _ r := r
  claim x _ := V.inputClaim (inp (rec x.claims)) x.value
  term x a z _ := z + x.value (.inl .kappa) * eqFinal V.pub a * V.columnSum a
  makeOutput x a _ z _ := mk ⟨rec x.claims, x.value, a, z⟩
  summand x d _ := V.summand addedRow (inp (rec x.claims)).points x.value (bitsOf d)
  honestSent x a d := V.trueAddressClaim addedRow (inp (rec x.claims)).points x.value a (bitsOf d)
  Pre x d := V.SumHolds addedRow (inp (rec x.claims)) x.value (bitsOf d)
  Post y d := V.Post addedRow inp (fst y) (bitsOf d)

/-- **The bytecode mirror claim as a side family of the batch**, one polynomial per tested
bytecode chunk, of degree at most two in each address round, as `bytecodeMirror` of the RV64I
stage: it reads only the bytecode address chunks of the trace. -/
def mirror (fst_mk : ∀ y, fst (mk y) = y) :
    (V.batch addedRow inp bitsOf rec mk fst).Side {c // c ∈ bytecodeMirrorChunks V.layout} where
  poly x d := bytecodeMirrorPoly V.layout (inp (rec x.claims)).points.r₃ (bitsOf d)
  degree_le _ _ := degreeOf_bytecodeMirrorPoly_le V.layout _ _
  post y d := BytecodeMirrorPending V.layout (inp (fst y).input).points.r₃ (fst y).aBc (bitsOf d)
  post_iff x d r _ _ _ := by
    simp only [batch, fst_mk]
    exact (bytecodeMirrorPoly_eval_eq_zero_iff V.layout _ (bitsOf d) r).symm

/-- **The draw of the coefficients** `γ : BytecodeTerm ⊕ A → F`, 17 native and one per added
term, from the input claims of the record `rec x`, and claims `Q` that the draw does not touch.
From false input claims the draw makes the claim after the draw true with probability at most
`1 / |F|`: the claim is affine in `γ`.
`crates/binary-jolt-verifier/src/stages/memory/bytecode/bytecode_read.rs::draw_challenges`
(lines 384-438) -/
def draw (Q : I → O.Data → Prop) : Stage O I (WithValue I (BytecodeTerm ⊕ A → F128)) :=
  drawStage (BytecodeTerm ⊕ A → F128)
    (fun x d => V.InputHolds addedRow (inp (rec x)) (bitsOf d) ∧ Q x d)
    (fun y d => V.SumHolds addedRow (inp (rec y.claims)) y.value (bitsOf d) ∧ Q y.claims d)
    (Fintype.card F128 : ℝ≥0∞)⁻¹

/-- **The address reduction with no hosted member**: the draw of the coefficients, then the
native batch with its mirror side. -/
def addressStage (fst_mk : ∀ y, fst (mk y) = y) : Stage O J Out :=
  (V.draw addedRow inp bitsOf id
      fun x d => BytecodeMirrorRestricted V.layout (inp x).points.r₃ (bitsOf d)).seq
    ((V.batch addedRow inp bitsOf id mk fst).stageWithSide
      (V.mirror addedRow inp bitsOf id mk fst fst_mk)) id

/-- **`memory.bytecode` with no hosted member**, from input claims `In` that `next` embeds: the
halt check on the configured rows, then the address reduction. -/
def stage (fst_mk : ∀ y, fst (mk y) = y) {In : Type} (next : In → J) : Stage O In Out :=
  (V.haltCheckStage next fun x d => V.InputHolds addedRow (inp x) (bitsOf d) ∧
      BytecodeMirrorRestricted V.layout (inp x).points.r₃ (bitsOf d)).seq
    (V.addressStage addedRow inp bitsOf mk fst fst_mk) id

/-- **The address reduction with a hosted group `G`**: the draw of the coefficients, which
passes the group's input claims on, then the native batch extended by `G` (`hostExtend`), with
the native block at the native offset `max b n_h − b`, and the mirror side of the native batch.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs:195-200` builds the senders that
`memory_bytecode::verify::verify` hosts. -/
def hostedAddressStage (fst_mk : ∀ y, fst (mk y) = y) {In₁ Out₁ : Type}
    (G : HostedGroup O In₁ Out₁) : Stage O (J × In₁) (Out × Out₁) :=
  (V.draw addedRow inp bitsOf Prod.fst
      fun x d => BytecodeMirrorRestricted V.layout (inp x.1).points.r₃ (bitsOf d) ∧
        G.Pre x.2 d).seq
    ((hostExtend (V.batch addedRow inp bitsOf id mk fst) G).stageWithSide
      (hostExtendSide (V.mirror addedRow inp bitsOf id mk fst fst_mk)))
    fun y => (⟨y.claims.1, y.value⟩, y.claims.2)

/-- **`memory.bytecode` with a hosted group `G`**: the halt check on the configured rows, then
the hosted address reduction. -/
def hostedStage (fst_mk : ∀ y, fst (mk y) = y) {In₁ Out₁ : Type}
    (G : HostedGroup O In₁ Out₁) : Stage O (J × In₁) (Out × Out₁) :=
  (V.haltCheckStage id fun x d => V.InputHolds addedRow (inp x.1) (bitsOf d) ∧
      BytecodeMirrorRestricted V.layout (inp x.1).points.r₃ (bitsOf d) ∧ G.Pre x.2 d).seq
    (V.hostedAddressStage addedRow inp bitsOf mk fst fst_mk G) id

end BytecodeView

end BinaryJoltQed.Piop.Stages
