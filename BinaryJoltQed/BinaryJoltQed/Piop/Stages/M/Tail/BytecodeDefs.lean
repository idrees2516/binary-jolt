import BinaryJoltQed.Piop.Stages.Configured.Bytecode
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

Every definition here is the configuration-generic stage of `Configured/Bytecode.lean` at the
view of the native configuration (`NativeConfiguration.view`), on the RV64I input claims.

The batch may host members of other parts of the protocol, such as the record reduction of the
integer multiplication rows (`crates/binary-jolt-verifier/src/verifier/memory/stream.rs:195-200`,
the senders of `memory_bytecode::verify::verify`). `configuredHostedAddressStage` extends the
batch by a hosted group (`hostExtend`), with the native block at the native offset
`max b n_h − b`; with no hosted member the stage is `configuredBytecodeStage`.

## Main definitions

* `NativeConfiguration.view`, `BytecodeInput.points`: the view and the points of the input.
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
open BinaryJoltQed.Protocol
open BinaryJoltQed.Protocol.Tables (BytecodeGroup PublicRows)
open BinaryJoltQed.Piop.Memory.Bytecode (NativeConfiguration adviceRowTable)
open BinaryJoltQed.Bytecode (Configuration)
open BinaryJoltQed.Verifier (Admitted)
open BinaryJoltQed.Verifier.Transcript (F128)
open scoped ENNReal

variable {admitted : Admitted} (native : NativeConfiguration admitted)

/-- **The view of a native configuration**: the admitted layout, the configured rows with their
packed-row identities and PC range, the program's lowest address and the statement's panic bit.
-/
abbrev _root_.BinaryJoltQed.Piop.Memory.Bytecode.NativeConfiguration.view : BytecodeView :=
  ⟨admitted.layout, native.configuration, admitted.lowestAddress.toBitVec,
    admitted.statement.panic, native.pub, native.encoded, native.pcRange⟩

/-- **The points of the RV64I input claims**, with the register point of `a_ram`. -/
def BytecodeInput.points (x : BytecodeInput admitted) : BytecodeView.Points admitted.layout :=
  ⟨x.x, registerPoint x.aRam, x.r₃, x.r₄, x.r₅, x.claims⟩

/-! ## The halt check -/

/-- **The halt check on the configured rows**: the checked final row exists, sets the configured
selector of `haltVariant panic` (`SUCCESS` at selector 45 under RV64IM), has zero low 32
immediate bits, and its two source register indicators have equal XORs.
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::check_public_halt`
(lines 332-356) -/
def nativeHaltCheck : Bool :=
  native.view.haltCheck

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
  native.view.haltCheckStage next P

/-! ## The claims -/

variable (admitted) in
/-- **The input claims of the configured `memory.bytecode`**: the RV64I input claims and the
claimed values of the added router terms. -/
structure ConfiguredBytecodeInput (A : Type) where
  /-- The points and the 15 fetched claims of the RV64I stage. -/
  base : BytecodeInput admitted
  /-- The claimed value of each added term, zero when its producer is absent. -/
  added : A → F128

/-- The input claims as the input of the configured stage. -/
def ConfiguredBytecodeInput.toView {A : Type} (x : ConfiguredBytecodeInput admitted A) :
    BytecodeView.Input admitted.layout A :=
  ⟨x.base.points, x.added⟩

/-- `eq(f, u)` for the final row `f` of `pub`, zero when the final PC has no row. -/
def eqFinalOn (pub : PublicRows admitted.logKRam admitted.logKBytecode)
    (u : Fin admitted.logKBytecode → F128) : F128 :=
  BytecodeView.eqFinal pub u

/-- **The row function `ρ_t` of a native term**, read on the public rows `pub`: `termRow` of the
RV64I stage with `pub` in place of the admitted RV64I rows. -/
def nativeTermRow (pub : PublicRows admitted.logKRam admitted.logKBytecode)
    (x : BytecodeInput admitted) : BytecodeTerm → Fin (2 ^ admitted.logKBytecode) → F128 :=
  BytecodeView.nativeRow pub x.points

/-- **The claimed value of a native term**, read on the public rows `pub`: `claimedValue` of the
RV64I stage with `pub` in place of the admitted RV64I rows. -/
def nativeClaimedValue (pub : PublicRows admitted.logKRam admitted.logKBytecode)
    (x : BytecodeInput admitted) : BytecodeTerm → F128 :=
  BytecodeView.nativeClaimed pub x.points

/-- The configured variant lane `y` as a lane of the 256-lane sheet. -/
def configuredVariantLane (cfg : Configuration)
    (y : Fin (Protocol.Configured.variantCount cfg)) : Fin 256 :=
  Fin.castLE (le_trans (Protocol.Configured.variantCount_le cfg) (by decide)) y

/-- Lane `y` of the configured packed bytecode sheet as a table over the bytecode rows. -/
def configuredColumn (y : Fin 256) : Fin (2 ^ admitted.logKBytecode) → F128 :=
  native.view.column y

/-- **The sum of the configured variant lanes** of packed row `k`, one at a valid row. -/
def configuredLaneSum (k : Fin (2 ^ admitted.logKBytecode)) : F128 :=
  native.view.laneSum k

/-- **The sum of the configured variant columns at `a`**, the extension of `configuredLaneSum`. -/
def configuredColumnSum (a : Fin admitted.logKBytecode → F128) : F128 :=
  native.view.columnSum a

/-- **The cycle-weight group of each term**: the native group, and the router group for every
added term, whose row value joins the router fold. -/
def configuredGroup {A : Type} : BytecodeTerm ⊕ A → Option BytecodeGroup :=
  BytecodeView.group

variable {A : Type} [Fintype A] (addedRow : A → Fin (2 ^ admitted.logKBytecode) → F128)

/-- **The row function of each term**: `nativeTermRow` on the configured rows for a native term,
the public row value `addedRow a` for an added term. -/
def configuredRow (x : ConfiguredBytecodeInput admitted A) :
    BytecodeTerm ⊕ A → Fin (2 ^ admitted.logKBytecode) → F128 :=
  native.view.row addedRow x.base.points

/-- **The witness table of each term**: the weighted bytecode table of its group, and the
configured lane sum for the membership term. -/
def configuredTable (x : ConfiguredBytecodeInput admitted A) (bits : BitTable admitted)
    (s : BytecodeTerm ⊕ A) : Fin (2 ^ admitted.logKBytecode) → F128 :=
  native.view.table x.base.points bits s

/-- **The true value of term `s`**, `∑_k ρ_s(k) A_s(k)`. -/
def configuredTrueValue (x : ConfiguredBytecodeInput admitted A) (bits : BitTable admitted)
    (s : BytecodeTerm ⊕ A) : F128 :=
  native.view.trueValue addedRow x.base.points bits s

/-- **The claimed value of term `s`**: `nativeClaimedValue` on the configured rows for a native
term, the claim `x.added a` for an added term. -/
def configuredClaimedValue (x : ConfiguredBytecodeInput admitted A) : BytecodeTerm ⊕ A → F128 :=
  native.view.claimed x.toView

/-- **The input claims hold** for the witness `bits`: every term's claimed value is its true
value. For the `Advice` term under RV64IM this says that `Advice(r₃)` is the `ADVICE` lane of the
fetched rows at `r₃`, and, with no reserved M rank, that this lane is zero at `r₃`. -/
def ConfiguredInputHolds (x : ConfiguredBytecodeInput admitted A) (bits : BitTable admitted) :
    Prop :=
  native.view.InputHolds addedRow x.toView bits

/-- **The combined input claim** `c_in = ∑_s γ_s c_s`. -/
def configuredInputClaim (x : ConfiguredBytecodeInput admitted A)
    (γ : BytecodeTerm ⊕ A → F128) : F128 :=
  native.view.inputClaim x.toView γ

/-- **The polynomial of the batch** in the `b` address variables, `g = ∑_s γ_s ρ̃_s Ã_s`. -/
def configuredBytecodeSummand (x : ConfiguredBytecodeInput admitted A)
    (γ : BytecodeTerm ⊕ A → F128) (bits : BitTable admitted) :
    MvPolynomial (Fin admitted.logKBytecode) F128 :=
  native.view.summand addedRow x.base.points γ bits

/-- **The claim after the draw**: the combined claim is the sum of `g` over the rows. -/
def ConfiguredSumHolds
    (x : WithValue (ConfiguredBytecodeInput admitted A) (BytecodeTerm ⊕ A → F128))
    (bits : BitTable admitted) : Prop :=
  native.view.SumHolds addedRow x.claims.toView x.value bits

/-- **The fold `h_e` of group `e`** at the address point `a`: `∑_{s ∈ e} γ_s ρ̃_s(a)`. -/
def configuredFold (x : ConfiguredBytecodeInput admitted A) (γ : BytecodeTerm ⊕ A → F128)
    (a : Fin admitted.logKBytecode → F128) (e : BytecodeGroup) : F128 :=
  native.view.fold addedRow x.base.points γ a e

/-- **The true address claim** `z_bc = ∑_e h_e R̃_e(a)` at the address point `a`. -/
def configuredTrueAddressClaim (x : ConfiguredBytecodeInput admitted A)
    (γ : BytecodeTerm ⊕ A → F128) (a : Fin admitted.logKBytecode → F128)
    (bits : BitTable admitted) : F128 :=
  native.view.trueAddressClaim addedRow x.base.points γ a bits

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

/-- The output of the configured stage as this output. -/
def ConfiguredBytecodeOutput.ofView
    (y : BytecodeView.Output admitted.layout A (ConfiguredBytecodeInput admitted A)) :
    ConfiguredBytecodeOutput admitted A :=
  ⟨y.input, y.γ, y.aBc, y.zBc⟩

/-- This output as the output of the configured stage. -/
def ConfiguredBytecodeOutput.toView (y : ConfiguredBytecodeOutput admitted A) :
    BytecodeView.Output admitted.layout A (ConfiguredBytecodeInput admitted A) :=
  ⟨y.input, y.γ, y.aBc, y.zBc⟩

/-- **The true output claim**: `z_bc` is the true address claim at `a_bc`. -/
def ConfiguredBytecodePost (y : ConfiguredBytecodeOutput admitted A) (bits : BitTable admitted) :
    Prop :=
  y.zBc = configuredTrueAddressClaim native addedRow y.input y.γ y.aBc bits

/-! ## The stage -/

variable {O : OracleBundle} (bitsOf : O.Data → BitTable admitted)

/-- **The native batch of the configured `memory.bytecode`**: one member over the `b` address
rounds of degree two. Its term at the sent `z_bc` is
`z_bc + γ_κ eq(f, a) ∑_y col_y(a)` over the configured variant lanes. -/
def configuredBytecodeBatch :
    Batch O (WithValue (ConfiguredBytecodeInput admitted A) (BytecodeTerm ⊕ A → F128))
      (ConfiguredBytecodeOutput admitted A) :=
  native.view.batch addedRow ConfiguredBytecodeInput.toView bitsOf id
    ConfiguredBytecodeOutput.ofView ConfiguredBytecodeOutput.toView

/-- **The bytecode mirror claim as a side family of the configured batch**, the side family of
the RV64I stage: it reads only the bytecode address chunks of the trace. -/
def configuredBytecodeMirror : (configuredBytecodeBatch native addedRow bitsOf).Side
    {c // c ∈ bytecodeMirrorChunks admitted} :=
  native.view.mirror addedRow ConfiguredBytecodeInput.toView bitsOf id
    ConfiguredBytecodeOutput.ofView ConfiguredBytecodeOutput.toView fun _ => rfl

/-- **The draw of the coefficients** `γ : BytecodeTerm ⊕ A → F`, 17 native and one per added
term, from the input claims, read through `proj`, and claims `Q` that the draw does not touch
(the mirror claim, and the claims of hosted members).
`crates/binary-jolt-verifier/src/stages/memory/bytecode/bytecode_read.rs::draw_challenges`
(lines 355-380) -/
def configuredBytecodeDraw {I : Type} (proj : I → ConfiguredBytecodeInput admitted A)
    (Q : I → O.Data → Prop) : Stage O I (WithValue I (BytecodeTerm ⊕ A → F128)) :=
  native.view.draw addedRow ConfiguredBytecodeInput.toView bitsOf proj Q

/-- **The address reduction with no hosted member**: the draw of the coefficients, then the
native batch with its mirror side. -/
def configuredAddressStage :
    Stage O (ConfiguredBytecodeInput admitted A) (ConfiguredBytecodeOutput admitted A) :=
  native.view.addressStage addedRow ConfiguredBytecodeInput.toView bitsOf
    ConfiguredBytecodeOutput.ofView ConfiguredBytecodeOutput.toView fun _ => rfl

/-- **The configured `memory.bytecode` with no hosted member**, from input claims `In` that
`next` embeds: the halt check on the configured rows, then the address reduction. -/
def configuredBytecodeStage {In : Type} (next : In → ConfiguredBytecodeInput admitted A) :
    Stage O In (ConfiguredBytecodeOutput admitted A) :=
  native.view.stage addedRow ConfiguredBytecodeInput.toView bitsOf
    ConfiguredBytecodeOutput.ofView ConfiguredBytecodeOutput.toView (fun _ => rfl) next

/-- **The address reduction with a hosted group `G`**: the draw of the coefficients, then the
native batch extended by `G` (`hostExtend`), with the native block at the native offset
`max b n_h − b`, and the mirror side of the native batch.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs:195-200` builds the senders that
`memory_bytecode::verify::verify` hosts. -/
def configuredHostedAddressStage {In₁ Out₁ : Type} (G : HostedGroup O In₁ Out₁) :
    Stage O (ConfiguredBytecodeInput admitted A × In₁)
      (ConfiguredBytecodeOutput admitted A × Out₁) :=
  native.view.hostedAddressStage addedRow ConfiguredBytecodeInput.toView bitsOf
    ConfiguredBytecodeOutput.ofView ConfiguredBytecodeOutput.toView (fun _ => rfl) G

/-- **The configured `memory.bytecode` with a hosted group `G`**: the halt check on the
configured rows, then the hosted address reduction. -/
def configuredHostedBytecodeStage {In₁ Out₁ : Type} (G : HostedGroup O In₁ Out₁) :
    Stage O (ConfiguredBytecodeInput admitted A × In₁)
      (ConfiguredBytecodeOutput admitted A × Out₁) :=
  native.view.hostedStage addedRow ConfiguredBytecodeInput.toView bitsOf
    ConfiguredBytecodeOutput.ofView ConfiguredBytecodeOutput.toView (fun _ => rfl) G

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
