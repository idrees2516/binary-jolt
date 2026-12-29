import BinaryJoltQed.Constraints.Run.Defs.Tables
import BinaryJoltQed.Piop.Stages.HostedBatch
import BinaryJoltQed.Piop.Stages.Memory.Bytecode
import BinaryJoltQed.Protocol.Bytecode.Configured

/-!
# The configured bytecode stage `memory.bytecode`

Under a configuration with add-ons the verifier reads the public program in the configured
encoding (`NativeConfiguration`): under RV64IM the rows carry the `ADVICE` variant at selector 44
and `SUCCESS` moves to selector 45
(`crates/binary-jolt-arith/src/configuration.rs::Configuration::selector`, lines 122-129). The
stage is the RV64I stage of `Memory/Bytecode.lean` with three changes.

* The halt check reads the configured rows and the configured selector of the halt variant, and
  holds exactly when `Constraints.Run.FinalRowHalts` of the configuration does
  (`nativeHaltCheck_iff`).
* The input claim has *added router terms* after the 17 native terms: Rust draws one coefficient
  for each consumer claim of the configuration after the 17 native ones
  (`crates/binary-jolt-verifier/src/stages/memory/bytecode/bytecode_read.rs::draw_challenges`,
  lines 355-380). Each added term `a` has a public row value `ρ_a` and a claimed value `c_a`; its
  true value is `∑_k ρ_a(k) R_router[k]`, so it joins the router fold
  (`crates/binary-jolt-verifier/src/public/bytecode.rs::BytecodeWeights::row_parts`, lines
  532-540). Under RV64IM the one added term is the `Advice` consumer
  (`crates/binary-jolt-verifier/src/claims/bytecode_read.rs::BytecodeConsumer::present`, lines
  67-88), with row value one exactly on `ADVICE` rows (`adviceRowTable`, `row_value`, lines
  135-139). Its claim is `Advice(r₃)` from `router.cycles` when M has reserved ranks, even with
  zero live records, and zero when no M rank is reserved (`BytecodeConsumer::producer`, lines
  92-97; `input_expression`, lines 657-664; `OccupiedLinks::of_families`).
  The coefficient is drawn in both cases, so the stage draws 18 coefficients
  (`Configuration::bytecode_coefficients`,
  `crates/binary-jolt-arith/src/configuration.rs:194-196`).
* The membership term sums the configured variant lanes, `45 + adv` of them
  (`crates/binary-jolt-verifier/src/claims/bytecode_read.rs:517-530`, `membership`).

The added terms are a finite family `A` with row values `addedRow`, and every added term joins
the router fold (`configuredGroup`). RV64IM takes one term, the `Advice` consumer, which Rust
weights this way. A configuration whose added terms join other folds, such as the `Pair` and
reflected consumers of an occupied `Xgf128` configuration, or whose terms Rust adds only when a
family is occupied, needs a fold assignment and occupancy conditions that this definition does
not give. The draw of the coefficients is one uniform draw of
`γ : BytecodeTerm ⊕ A → F`, which charges `1 / |F|` whatever the number of coefficients.

The batch may host members of other parts of the protocol, such as the record reduction of the
integer multiplication rows (`crates/binary-jolt-verifier/src/verifier/memory/stream.rs:192-197`,
the senders of `memory_bytecode::verify::verify`). `configuredHostedAddressStage` extends the
batch by a hosted group (`hostExtend`), with the native block at the native offset
`max b n_h − b`; with no hosted member the stage is `configuredBytecodeStage`.

## Main definitions

* `nativeHaltCheck`, `configuredHaltCheckStage`: the halt check on the configured rows.
* `ConfiguredBytecodeInput`, `configuredClaimedValue`, `configuredTrueValue`,
  `ConfiguredInputHolds`: the input claims with the added terms.
* `configuredBytecodeSummand`, `configuredTrueAddressClaim`, `ConfiguredBytecodePost`.
* `configuredBytecodeBatch`, `configuredBytecodeDraw`, `configuredAddressStage`,
  `configuredBytecodeStage`, `configuredHostedAddressStage`, `configuredHostedBytecodeStage`.
* `rv64imAdvice`, `configuredBytecodeEmpty`: the RV64IM stage with no reserved M rank.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive Interaction OracleComp
open MvPolynomial (C)
open BinaryJoltQed.Protocol
open BinaryJoltQed.Protocol.EvalContext (mleAt slice)
open BinaryJoltQed.Protocol.Tables (BytecodeGroup PublicRows)
open BinaryJoltQed.Piop.Memory.Bytecode (NativeConfiguration adviceRowTable)
open BinaryJoltQed.Bytecode (Configuration)
open BinaryJoltQed.Verifier (Admitted)
open BinaryJoltQed.Verifier.Transcript (F128)
open scoped ENNReal

/-! ## The halt check -/

/-- `Configured.SelectsVariant` is decided by a scan of the 64 selector positions. -/
instance {cfg : Configuration} {w : Layout.ChunkWidths}
    (pub : PublicRows (Tables.logKRam w) (Tables.logKBytecode w))
    (k : Fin (2 ^ Tables.logKBytecode w)) (v : Bytecode.Variant) :
    Decidable (Protocol.Configured.SelectsVariant cfg w pub k v) := by
  unfold Protocol.Configured.SelectsVariant; infer_instance

variable {admitted : Admitted} (native : NativeConfiguration admitted)

/-- **The halt check on the configured rows**: the checked final row exists, sets the configured
selector of `haltVariant panic` (`SUCCESS` at selector 45 under RV64IM), has zero low 32
immediate bits, and its two source register indicators have equal XORs.
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::check_public_halt`
(lines 325-349), which passes `view.configuration()` to `HaltSuccessor::matches_encoded`
(lines 337-342). -/
def nativeHaltCheck : Bool :=
  match native.pub.finalRow with
  | none => false
  | some f =>
    decide (Protocol.Configured.SelectsVariant native.configuration admitted.widths native.pub f
        (haltVariant admitted.statement.panic)) &&
      decide ((native.pub.imm f).setWidth 32 = 0#32) &&
      decide (registerXor (native.pub.rs1Ra f) = registerXor (native.pub.rs2Ra f))

/-- **The claimed halt** on the configured rows: `Constraints.Run.FinalRowHalts` of the
configuration, at the statement's panic bit. -/
def ConfiguredFinalRowHalts : Prop :=
  Constraints.Run.FinalRowHalts native.configuration admitted.widths native.pub
    admitted.statement.panic

/-- **The public halt check** of the configured `memory.bytecode`, as a stage that forwards the
claims `P` of the next stage: from `P (next x)` and the claimed halt to `P (next x)`. It reads
only public data, so it adds no error. `next` lets the check also embed its input, as the stage
with no reserved M rank embeds the RV64I input claims with a zero `Advice` claim.
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::draw_host_challenges`
(lines 354-363) runs the check right before the draw of the coefficients. -/
def configuredHaltCheckStage {O : OracleBundle} {In Out : Type} (next : In → Out)
    (P : Out → O.Data → Prop) : Stage O In Out :=
  checkStage "public halt" (fun _ => nativeHaltCheck native) next
    (fun x d => P (next x) d ∧ ConfiguredFinalRowHalts native) P

/-! ## The claims -/

variable (admitted) in
/-- **The input claims of the configured `memory.bytecode`**: the RV64I input claims and the
claimed values of the added router terms. -/
structure ConfiguredBytecodeInput (A : Type) where
  /-- The points and the 15 fetched claims of the RV64I stage. -/
  base : BytecodeInput admitted
  /-- The claimed value of each added term, zero when its producer is absent. -/
  added : A → F128

/-- `eq(f, u)` for the final row `f` of `pub`, zero when the final PC has no row. -/
def eqFinalOn (pub : PublicRows admitted.logKRam admitted.logKBytecode)
    (u : Fin admitted.logKBytecode → F128) : F128 :=
  match pub.finalRow with
  | some f => eq (bits f) u
  | none => 0

/-- **The row function `ρ_t` of a native term**, read on the public rows `pub`: `termRow` of the
RV64I stage with `pub` in place of the admitted RV64I rows.
`crates/binary-jolt-verifier/src/public/bytecode.rs::BytecodeWeights::row_parts`
(lines 522-550) -/
def nativeTermRow (pub : PublicRows admitted.logKRam admitted.logKBytecode)
    (x : BytecodeInput admitted) : BytecodeTerm → Fin (2 ^ admitted.logKBytecode) → F128
  | .imm => fun k => lift (pub.imm k) (slice x.x 0 6)
  | .fallThroughPC => fun k => lift (pub.ft k) (slice x.x 0 6)
  | .pcPlusImm => fun k => lift (pub.pcImm k) (slice x.x 0 6)
  | .pc | .entry | .next => fun k => lift (pub.pc k) (slice x.x 0 6)
  | .variant => fun k => mleAt (slice x.x 10 6) fun q => Tables.ofBool (pub.variant k q)
  | .shiftKind => fun k => mleAt (slice x.x 12 3) fun q => Tables.ofBool (pub.shiftKind k q)
  | .accessKind => fun k => mleAt (slice x.x 11 4) fun q => Tables.ofBool (pub.accessKind k q)
  | .keyKind => fun k => mleAt (slice x.x 14 3) fun q => Tables.ofBool (pub.keyKind k q)
  | .branch => fun k => Tables.ofBool (pub.branch k)
  | .rs1Ra => fun k => mleAt (registerPoint x.aRam) fun u => Tables.ofBool (pub.rs1Ra k u)
  | .rs2Ra => fun k => mleAt (registerPoint x.aRam) fun u => Tables.ofBool (pub.rs2Ra k u)
  | .rdWaRead | .rdWaWrite => fun k =>
      mleAt (registerPoint x.aRam) fun u => Tables.ofBool (pub.rdWa k u)
  | .store => fun k => Tables.ofBool (pub.store k)
  | .kappa => fun k => eqFinalOn pub (bits k)

/-- **The claimed value of a native term**, read on the public rows `pub`: `claimedValue` of the
RV64I stage with `pub` in place of the admitted RV64I rows.
`crates/binary-jolt-verifier/src/claims/bytecode_read.rs::BytecodeReadAddressSymbolic`
(`input_expression`, lines 561-674) -/
def nativeClaimedValue (pub : PublicRows admitted.logKRam admitted.logKBytecode)
    (x : BytecodeInput admitted) : BytecodeTerm → F128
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

/-- The configured variant lane `y` as a lane of the 256-lane sheet. -/
def configuredVariantLane (cfg : Configuration)
    (y : Fin (Protocol.Configured.variantCount cfg)) : Fin 256 :=
  Fin.castLE (le_trans (Protocol.Configured.variantCount_le cfg) (by decide)) y

/-- Lane `y` of the configured packed bytecode sheet as a table over the bytecode rows. -/
def configuredColumn (y : Fin 256) : Fin (2 ^ admitted.logKBytecode) → F128 :=
  fun k => Tables.ofBool (Protocol.Configured.packedSheet native.configuration
    admitted.lowestAddress.toBitVec native.pub k y)

/-- **The sum of the configured variant lanes** of packed row `k`, one at a valid row. -/
def configuredLaneSum (k : Fin (2 ^ admitted.logKBytecode)) : F128 :=
  ∑ y, configuredColumn native (configuredVariantLane native.configuration y) k

/-- **The sum of the configured variant columns at `a`**, the extension of `configuredLaneSum`.
`crates/binary-jolt-verifier/src/claims/bytecode_read.rs::BytecodeReadAddressSymbolic::output_value`
(lines 487-511) -/
def configuredColumnSum (a : Fin admitted.logKBytecode → F128) : F128 :=
  ∑ y, mleAt a (configuredColumn native (configuredVariantLane native.configuration y))

/-- **The cycle-weight group of each term**: the native group, and the router group for every
added term, whose row value joins the router fold.
`crates/binary-jolt-verifier/src/public/bytecode.rs::BytecodeWeights::row_parts` (lines 532-540) -/
def configuredGroup {A : Type} : BytecodeTerm ⊕ A → Option BytecodeGroup
  | .inl t => t.group
  | .inr _ => some .router

variable {A : Type} [Fintype A] (addedRow : A → Fin (2 ^ admitted.logKBytecode) → F128)

/-- **The row function of each term**: `nativeTermRow` on the configured rows for a native term,
the public row value `addedRow a` for an added term. -/
def configuredRow (x : ConfiguredBytecodeInput admitted A) :
    BytecodeTerm ⊕ A → Fin (2 ^ admitted.logKBytecode) → F128
  | .inl t => nativeTermRow native.pub x.base t
  | .inr a => addedRow a

/-- **The witness table of each term**: the weighted bytecode table of its group, and the
configured lane sum for the membership term. -/
def configuredTable (x : ConfiguredBytecodeInput admitted A) (bits : BitTable admitted)
    (s : BytecodeTerm ⊕ A) : Fin (2 ^ admitted.logKBytecode) → F128 :=
  match configuredGroup s with
  | some e => bytecodeReadTable x.base bits e
  | none => configuredLaneSum native

/-- **The true value of term `s`**, `∑_k ρ_s(k) A_s(k)`. -/
def configuredTrueValue (x : ConfiguredBytecodeInput admitted A) (bits : BitTable admitted)
    (s : BytecodeTerm ⊕ A) : F128 :=
  ∑ k, configuredRow native addedRow x s k * configuredTable native x bits s k

/-- **The claimed value of term `s`**: `nativeClaimedValue` on the configured rows for a native
term, the claim `x.added a` for an added term. -/
def configuredClaimedValue (x : ConfiguredBytecodeInput admitted A) : BytecodeTerm ⊕ A → F128
  | .inl t => nativeClaimedValue native.pub x.base t
  | .inr a => x.added a

/-- **The input claims hold** for the witness `bits`: every term's claimed value is its true
value. For the `Advice` term under RV64IM this says that `Advice(r₃)` is the `ADVICE` lane of the
fetched rows at `r₃`, and, with no reserved M rank, that this lane is zero at `r₃`. -/
def ConfiguredInputHolds (x : ConfiguredBytecodeInput admitted A) (bits : BitTable admitted) :
    Prop :=
  ∀ s, configuredClaimedValue native x s = configuredTrueValue native addedRow x bits s

/-- **The combined input claim** `c_in = ∑_s γ_s c_s`.
`crates/binary-jolt-verifier/src/claims/bytecode_read.rs::BytecodeReadAddressSymbolic`
(`input_expression`, lines 561-674) -/
def configuredInputClaim (x : ConfiguredBytecodeInput admitted A)
    (γ : BytecodeTerm ⊕ A → F128) : F128 :=
  ∑ s, γ s * configuredClaimedValue native x s

/-- **The polynomial of the batch** in the `b` address variables, `g = ∑_s γ_s ρ̃_s Ã_s`. -/
def configuredBytecodeSummand (x : ConfiguredBytecodeInput admitted A)
    (γ : BytecodeTerm ⊕ A → F128) (bits : BitTable admitted) :
    MvPolynomial (Fin admitted.logKBytecode) F128 :=
  ∑ s, C (γ s) * onePartProd [configuredRow native addedRow x s, configuredTable native x bits s]

/-- **The claim after the draw**: the combined claim is the sum of `g` over the rows. -/
def ConfiguredSumHolds
    (x : WithValue (ConfiguredBytecodeInput admitted A) (BytecodeTerm ⊕ A → F128))
    (bits : BitTable admitted) : Prop :=
  configuredInputClaim native x.claims x.value =
    Hosted.cubeSum (configuredBytecodeSummand native addedRow x.claims x.value bits)

/-- **The fold `h_e` of group `e`** at the address point `a`: `∑_{s ∈ e} γ_s ρ̃_s(a)`.
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::finish` (lines 467-501) -/
def configuredFold (x : ConfiguredBytecodeInput admitted A) (γ : BytecodeTerm ⊕ A → F128)
    (a : Fin admitted.logKBytecode → F128) (e : BytecodeGroup) : F128 :=
  ∑ s, if configuredGroup s = some e then
    γ s * mleAt a (configuredRow native addedRow x s) else 0

/-- **The true address claim** `z_bc = ∑_e h_e R̃_e(a)` at the address point `a`. -/
def configuredTrueAddressClaim (x : ConfiguredBytecodeInput admitted A)
    (γ : BytecodeTerm ⊕ A → F128) (a : Fin admitted.logKBytecode → F128)
    (bits : BitTable admitted) : F128 :=
  ∑ e, configuredFold native addedRow x γ a e * mleAt a (bytecodeReadTable x.base bits e)

variable (admitted A) in
/-- **The output of the configured `memory.bytecode`**: the input record, the coefficients, the
address point `a_bc` and the address claim `z_bc`.
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::Output` (lines 50-59) -/
structure ConfiguredBytecodeOutput where
  /-- The input record. -/
  input : ConfiguredBytecodeInput admitted A
  /-- The 17 native coefficients and one coefficient per added term. -/
  γ : BytecodeTerm ⊕ A → F128
  /-- The address point `a_bc`, the round challenges. -/
  aBc : Fin admitted.logKBytecode → F128
  /-- The address claim `z_bc`. -/
  zBc : F128

/-- **The true output claim**: `z_bc` is the true address claim at `a_bc`. -/
def ConfiguredBytecodePost (y : ConfiguredBytecodeOutput admitted A) (bits : BitTable admitted) :
    Prop :=
  y.zBc = configuredTrueAddressClaim native addedRow y.input y.γ y.aBc bits

/-! ## The stage -/

variable {O : OracleBundle} (bitsOf : O.Data → BitTable admitted)

/-- **The native batch of the configured `memory.bytecode`**: one member over the `b` address
rounds of degree two. Its term at the sent `z_bc` is
`z_bc + γ_κ eq(f, a) ∑_y col_y(a)` over the configured variant lanes.
`crates/binary-jolt-verifier/src/stages/memory/bytecode/mod.rs::MemoryBytecodeBatchSumchecks`
(lines 20-24), the term
`crates/binary-jolt-verifier/src/claims/bytecode_read.rs::BytecodeReadAddressSymbolic::output_value`
(lines 487-511) -/
def configuredBytecodeBatch :
    Batch O (WithValue (ConfiguredBytecodeInput admitted A) (BytecodeTerm ⊕ A → F128))
      (ConfiguredBytecodeOutput admitted A) where
  Member := Unit
  rounds := admitted.logKBytecode
  window _ := .full
  degree _ := 2
  degree_pos _ := by omega
  deferred := none
  Points := Fin admitted.logKBytecode → F128
  SentOut := F128
  points _ r := r
  claim x _ := configuredInputClaim native x.claims x.value
  term x a z _ := z + x.value (.inl .kappa) * eqFinalOn native.pub a * configuredColumnSum native a
  makeOutput x a _ z _ := ⟨x.claims, x.value, a, z⟩
  summand x d _ := configuredBytecodeSummand native addedRow x.claims x.value (bitsOf d)
  honestSent x a d := configuredTrueAddressClaim native addedRow x.claims x.value a (bitsOf d)
  Pre x d := ConfiguredSumHolds native addedRow x (bitsOf d)
  Post y d := ConfiguredBytecodePost native addedRow y (bitsOf d)

/-- **The bytecode mirror claim as a side family of the configured batch**, the side family of
the RV64I stage: it reads only the bytecode address chunks of the trace. -/
def configuredBytecodeMirror : (configuredBytecodeBatch native addedRow bitsOf).Side
    {c // c ∈ bytecodeMirrorChunks admitted} where
  poly x d := bytecodeMirrorPoly admitted x.claims.base.r₃ (bitsOf d)
  degree_le _ _ := degreeOf_bytecodeMirrorPoly_le admitted _ _
  post y d := BytecodeMirrorPending admitted y.input.base.r₃ y.aBc (bitsOf d)
  post_iff x d r _ _ _ :=
    (bytecodeMirrorPoly_eval_eq_zero_iff admitted x.claims.base.r₃ (bitsOf d) r).symm

variable [DecidableEq A]

/-- **The draw of the coefficients** `γ : BytecodeTerm ⊕ A → F`, 17 native and one per added
term, from the input claims, read through `proj`, and claims `Q` that the draw does not touch
(the mirror claim, and the claims of hosted members). From false input claims the draw makes the
claim after the draw true with probability at most `1 / |F|`: the claim is affine in `γ`.
`crates/binary-jolt-verifier/src/stages/memory/bytecode/bytecode_read.rs::draw_challenges`
(lines 355-380) -/
def configuredBytecodeDraw {I : Type} (proj : I → ConfiguredBytecodeInput admitted A)
    (Q : I → O.Data → Prop) : Stage O I (WithValue I (BytecodeTerm ⊕ A → F128)) :=
  drawStage (BytecodeTerm ⊕ A → F128)
    (fun x d => ConfiguredInputHolds native addedRow (proj x) (bitsOf d) ∧ Q x d)
    (fun y d => ConfiguredSumHolds native addedRow ⟨proj y.claims, y.value⟩ (bitsOf d) ∧
      Q y.claims d)
    (Fintype.card F128 : ℝ≥0∞)⁻¹

/-- **The address reduction with no hosted member**: the draw of the coefficients, then the
native batch with its mirror side. From `ConfiguredInputHolds` and `BytecodeMirrorRestricted` to
the true address claim and `BytecodeMirrorPending`. -/
def configuredAddressStage :
    Stage O (ConfiguredBytecodeInput admitted A) (ConfiguredBytecodeOutput admitted A) :=
  (configuredBytecodeDraw native addedRow bitsOf id
      fun x d => BytecodeMirrorRestricted admitted x.base.r₃ (bitsOf d)).seq
    ((configuredBytecodeBatch native addedRow bitsOf).stageWithSide
      (configuredBytecodeMirror native addedRow bitsOf)) id

/-- **The configured `memory.bytecode` with no hosted member**, from input claims `In` that
`next` embeds: the halt check on the configured rows, then the address reduction. -/
def configuredBytecodeStage {In : Type} (next : In → ConfiguredBytecodeInput admitted A) :
    Stage O In (ConfiguredBytecodeOutput admitted A) :=
  (configuredHaltCheckStage native next fun x d =>
      ConfiguredInputHolds native addedRow x (bitsOf d) ∧
        BytecodeMirrorRestricted admitted x.base.r₃ (bitsOf d)).seq
    (configuredAddressStage native addedRow bitsOf) id

/-- **The address reduction with a hosted group `G`**: the draw of the coefficients, which
passes the group's input claims on, then the native batch extended by `G` (`hostExtend`), with
the native block at the native offset `max b n_h − b`, and the mirror side of the native batch.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs:192-197` builds the senders that
`memory_bytecode::verify::verify` hosts. -/
def configuredHostedAddressStage {In₁ Out₁ : Type} (G : HostedGroup O In₁ Out₁) :
    Stage O (ConfiguredBytecodeInput admitted A × In₁)
      (ConfiguredBytecodeOutput admitted A × Out₁) :=
  (configuredBytecodeDraw native addedRow bitsOf Prod.fst
      fun x d => BytecodeMirrorRestricted admitted x.1.base.r₃ (bitsOf d) ∧ G.Pre x.2 d).seq
    ((hostExtend (configuredBytecodeBatch native addedRow bitsOf) G).stageWithSide
      (hostExtendSide (configuredBytecodeMirror native addedRow bitsOf)))
    fun y => (⟨y.claims.1, y.value⟩, y.claims.2)

/-- **The configured `memory.bytecode` with a hosted group `G`**: the halt check on the
configured rows, then the hosted address reduction. -/
def configuredHostedBytecodeStage {In₁ Out₁ : Type} (G : HostedGroup O In₁ Out₁) :
    Stage O (ConfiguredBytecodeInput admitted A × In₁)
      (ConfiguredBytecodeOutput admitted A × Out₁) :=
  (configuredHaltCheckStage native id fun x d =>
      ConfiguredInputHolds native addedRow x.1 (bitsOf d) ∧
        BytecodeMirrorRestricted admitted x.1.base.r₃ (bitsOf d) ∧ G.Pre x.2 d).seq
    (configuredHostedAddressStage native addedRow bitsOf G) id

/-! ## RV64IM -/

/-- **The added term of RV64IM**: the `Advice` consumer, whose row value is one exactly on the
`ADVICE` rows.
`crates/binary-jolt-verifier/src/claims/bytecode_read.rs::BytecodeConsumer::row_value`
(lines 135-139) -/
def rv64imAdvice : Unit → Fin (2 ^ admitted.logKBytecode) → F128 :=
  fun _ => adviceRowTable native

/-- **The RV64IM stage with no reserved M rank**: the configured stage with the `Advice` term, from
the RV64I input claims, which the halt check embeds with a zero `Advice` claim. Under RV64IM the
only producer of `Advice` is the M table, and `router.cycles` sends `Advice` exactly when M has
reserved ranks (`OccupiedLinks::of_families` and `OccupiedLinks::advice`,
`crates/binary-jolt-verifier/src/proof/router_cycle.rs:85-109`). Without them Rust's input claim
has no `Advice` summand (`BytecodeConsumer::producer`,
`crates/binary-jolt-verifier/src/claims/bytecode_read.rs:92-97`), while the coefficient is still
drawn (`draw_challenges`,
`crates/binary-jolt-verifier/src/stages/memory/bytecode/bytecode_read.rs:393-401`). A reservation
with zero live records keeps its record pointer (`RecordPlacement::pointer`,
`crates/binary-jolt-arith/src/integer/placement.rs:368-371`), so it sends `Advice` and this stage
does not describe it. -/
def configuredBytecodeEmpty :
    Stage O (BytecodeInput admitted) (ConfiguredBytecodeOutput admitted Unit) :=
  configuredBytecodeStage native (rv64imAdvice native) bitsOf fun x => ⟨x, fun _ => 0⟩

end BinaryJoltQed.Piop.Stages
