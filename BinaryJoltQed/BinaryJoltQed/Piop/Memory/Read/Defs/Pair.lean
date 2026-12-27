import BinaryJoltQed.Piop.Memory.Read.Defs.Protocol
import BinaryJoltQed.Piop.Memory.Read.Defs.PairHistory
import BinaryJoltQed.Piop.Memory.Read.Defs.PortLanguages
import BinaryJoltQed.Piop.Hosted.Defs.Rounds

/-!
# The memory read batch with register pair reads

A register pair read takes a 128-bit operand from a register and its partner. The partner is the
register whose index differs in the lowest bit. The cycle router then claims three high reads at
$(p, r_3)$: $\mathrm{Rs1Hi}$, $\mathrm{Rs2Hi}$ and $\mathrm{RdHiPre}$. Each is the value of the
partner of the native register, on the cycles whose pair tag is set.

With pair reads the memory read batch changes in five ways.
* The register state counts the high halves of earlier pair writes (`pairRegisterState`). The
  native registers term, the three register reads and `registersVal` all read this state.
* The `RegisterRead` draw has six coefficients: $\gamma$ for the native reads, then
  $\gamma'$ for the high reads.
* The registers member gains the reflected term
  $\mathrm{eq}(r_3, j)\,(\sum_s \gamma'_s \mathrm{Sel}_s(\bar k, j))\,\mathrm{RegistersVal}(k, p, j)
  \,\mathrm{Tag}(j)$, where $\bar k$ is the partner of $k$. It has four factors.
* The rounds over the high address and cycle variables have degree four. The $a - 5$ low address
  rounds keep degree three, because the registers member does not use those variables.
* The prover sends four more values after `registersVal`: the tag and the three reflected selectors.

The flag `pair : Bool` selects the batch. With `false` every definition here is the configured
batch of `configuredProtocol`, by definition. With `true` it is the pair batch.

## Main definitions

* `PairReads`, `partnerRegister`, `reflectPoint`, `highReadTable`, `PairReadValues`,
  `pairTrueValues`: the tag, the partner register and the four extra values.
* `PairCoefficients`, `PairOutputDraw`, `PairPhasesOutcome`, `PairComparisonOutcome`: the draws.
* `pairDegreeSchedule`, `pairReadProtocolSpec`, `pairRoundError`: the messages, the round degrees
  and the error of each challenge.
* `fourProductSumSummand`, `pairMembers`, `pairTargets`, `pairRegisterClaim`: the members.
* `pairPortProtocol`, `pairInputLanguage`, `pairOutputLanguage`: the pair batch.
* `readProtocolSpec`, `readRoundError`, `readProtocol`, `readInputLanguage`,
  `readOutputLanguage`: the batch selected by the flag.
* `PairReadComplete`, `PairReadRoundByRoundSound`, `PairReadKnowledgeSound`: the statements.

## Main statements

* `readProtocolSpec_false`, `readRoundError_false`, `readProtocol_false`,
  `readInputLanguage_false`, `readOutputLanguage_false`: the flag `false` gives the configured
  batch.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Memory.Read

open scoped ENNReal Interactive.Choreo.ProtocolNotation
open CPoly Interactive Interaction PFunctor FreeM Sumcheck Matrix
open BinaryJoltQed.Protocol BinaryJoltQed.Verifier BinaryJoltQed.Verifier.Transcript
open BinaryJoltQed.Protocol.EvalContext (mleAt)

-- The polynomial arithmetic uses the equality test of `Read.Defs.Summand`, so the summands match.
attribute [local instance] fieldComparison lawfulFieldComparison

/-! ### The tag, the partner register and the extra values -/

/-- **The pair tag of each cycle.** It is one on a cycle whose instruction reads register pairs,
and zero otherwise. The tag table is a parameter because the GF(2^128) link is not modeled yet.
`crates/binary-jolt-verifier/src/claims/registers_read_checking.rs::RegistersReadCheckingSymbolic` -/
structure PairReads (config : ReadConfig) (oracle : OracleBundle) where
  /-- The tag of each cycle, read from the oracle data. -/
  tag : oracle.Data → Fin (2 ^ config.logT) → F128
  /-- The high increment of each cycle, read from the oracle data. Earlier pair writes store it
  in the partner register, so it enters the register state (`pairRegisterState`). -/
  high : oracle.Data → HighIncrements config.logT

/-- **The reflected register point**: the point with its lowest coordinate $x$ replaced by
$1 + x$. On a Boolean point it names the partner register.
`crates/binary-jolt-verifier/src/points.rs::reflect_register` -/
def reflectPoint (point : Fin 5 → F128) : Fin 5 → F128 :=
  fun index => if index.val = 0 then 1 + point index else point index

/-- **The high read of a register selector**:
$\mathrm{Tag}(j) \sum_k \mathrm{Sel}(\bar k, j)\,\mathrm{RegistersVal}(k, i, j)$ at bit $i$ and
cycle $j$. On a tagged cycle it is bit $i$ of the partner of the selected register. -/
def highReadTable {cycles : ℕ} (tag : Fin cycles → F128) (selector : Fin 32 → Fin cycles → F128)
    (state : Fin 32 → Fin 64 → Fin cycles → F128) (bit : Fin 64) (cycle : Fin cycles) : F128 :=
  tag cycle * ∑ register, selector (partnerRegister register) cycle * state register bit cycle

/-- **The true high reads at $(p, r_3)$**: $\mathrm{Rs1Hi}$, $\mathrm{Rs2Hi}$ and
$\mathrm{RdHiPre}$, the high reads of the three register selectors (`highReadTable`).
`crates/binary-jolt-verifier/src/claims/registers_read_checking.rs::RegistersReadCheckingSymbolic` -/
def trueHighReads (config : ReadConfig) (bits : ReadBits config)
    (tag : Fin (2 ^ config.logT) → F128) (high : HighIncrements config.logT) (p : Fin 6 → F128)
    (r₃ : Fin config.logT → F128) : Fin 3 → F128 :=
  let table := readFieldTable bits
  let state := pairRegisterState config bits high
  ![twoPartValue p r₃ (highReadTable tag (Tables.rs1Ra config.widths table config.pub) state),
    twoPartValue p r₃ (highReadTable tag (Tables.rs2Ra config.widths table config.pub) state),
    twoPartValue p r₃ (highReadTable tag (Tables.rdWa config.widths table config.pub) state)]

/-- **The four extra values of the pair batch**, in wire order after `registersVal`.
`crates/binary-jolt-verifier/src/stages/memory/read/verify.rs::verify_stream` -/
structure PairReadValues where
  /-- The tag at the cycle point $r_4$. -/
  tag : F128
  /-- `Rs1Ra` at the reflected register point and $r_4$. -/
  rs1Reflected : F128
  /-- `Rs2Ra` at the reflected register point and $r_4$. -/
  rs2Reflected : F128
  /-- `RdWa` at the reflected register point and $r_4$. -/
  rdReflected : F128

/-- The true extra values at the round point $(a_{\rm ram}, r_4)$. These are the honest prover's
messages.
`crates/binary-jolt-verifier/src/stages/memory/read/registers_read_checking.rs::derive_opening_points` -/
def pairTrueValues (config : ReadConfig) (bits : ReadBits config)
    (tag : Fin (2 ^ config.logT) → F128) (aRam : Fin config.logKRam → F128)
    (r₄ : Fin config.logT → F128) : PairReadValues :=
  let table := readFieldTable bits
  let reflected := reflectPoint (registerPoint aRam)
  ⟨mleAt r₄ tag, twoPartValue reflected r₄ (Tables.rs1Ra config.widths table config.pub),
    twoPartValue reflected r₄ (Tables.rs2Ra config.widths table config.pub),
    twoPartValue reflected r₄ (Tables.rdWa config.widths table config.pub)⟩

/-! ### The draws -/

/-- The six register coefficients $(\gamma, \gamma')$, drawn as one challenge in Rust's order:
rs1, rs2, rd, then rs1 high, rs2 high, rd high.
`crates/binary-jolt-verifier/src/grinding.rs::register_read_coefficients` -/
abbrev PairCoefficients : Type := (Fin 3 → F128) × (Fin 3 → F128)

/-- The first draw of the pair batch: $\tau$ with the six coefficients when no family compares,
and $\tau$ alone otherwise, as in `OutputDraw`. -/
def PairOutputDraw (addressBits : ℕ) : List ComparisonShape → Type
  | [] => (Fin addressBits → F128) × PairCoefficients
  | _ :: _ => Fin addressBits → F128

/-- The results of the comparison phases with the six coefficients at the end. -/
def PairPhasesOutcome : List ComparisonShape → Type
  | [] => PairCoefficients
  | shape :: rest => (ComparisonDraw shape × F128) × PairPhasesOutcome rest

/-- The results of the comparison phases of a plan: nothing without a comparison. -/
def PairComparisonOutcome : List ComparisonShape → Type
  | [] => Unit
  | shape :: rest => PairPhasesOutcome (shape :: rest)

/-- The comparison results with the native coefficients $\gamma$ only, as `PhasesOutcome`. -/
def pairPhasesNative : (shapes : List ComparisonShape) → PairPhasesOutcome shapes →
    PhasesOutcome shapes
  | [], coefficients => coefficients.1
  | _ :: rest, (phase, outcome) => (phase, pairPhasesNative rest outcome)

/-- The comparison results with the native coefficients only, as `ComparisonOutcome`. -/
def pairComparisonNative : (shapes : List ComparisonShape) → PairComparisonOutcome shapes →
    ComparisonOutcome shapes
  | [], _ => ()
  | shape :: rest, outcome => pairPhasesNative (shape :: rest) outcome

/-- The six coefficients at the end of the comparison phases. -/
def pairPhasesCoefficients : (shapes : List ComparisonShape) → PairPhasesOutcome shapes →
    PairCoefficients
  | [], coefficients => coefficients
  | _ :: rest, (_, outcome) => pairPhasesCoefficients rest outcome

/-- The output-check point $\tau$ of the first draw. -/
def pairOutputPoint {addressBits : ℕ} :
    (shapes : List ComparisonShape) → PairOutputDraw addressBits shapes → Fin addressBits → F128
  | [], draw => draw.1
  | _ :: _, draw => draw

/-- The six register coefficients, from the first draw or from the comparison phases. -/
def pairRegisterCoefficients {addressBits : ℕ} :
    (shapes : List ComparisonShape) → PairOutputDraw addressBits shapes →
      PairComparisonOutcome shapes → PairCoefficients
  | [], draw, _ => draw.2
  | shape :: rest, _, outcome => pairPhasesCoefficients (shape :: rest) outcome

/-! ### Messages, round degrees and errors -/

/-- The comparison phases, then the `RegisterRead` phase with six coefficients. -/
def pairPhasesProtocolSpec : List ComparisonShape → OracleProtocolSpec
  | [] => OracleProtocolSpec.challenge PairCoefficients OracleProtocolSpec.done
  | shape :: rest => OracleProtocolSpec.challenge (ComparisonDraw shape) <|
    OracleProtocolSpec.message F128 fun _ =>
      FreeM.append (pairPhasesProtocolSpec rest) fun _ => OracleProtocolSpec.done

/-- The moves between $\tau$ and the protection draw: none without a comparison. -/
def pairComparisonsProtocolSpec : List ComparisonShape → OracleProtocolSpec
  | [] => OracleProtocolSpec.done
  | shape :: rest => pairPhasesProtocolSpec (shape :: rest)

/-- **The degree of each round of the pair batch.** The $a - 5$ low address rounds have degree
three. The five register address rounds and the $t$ cycle rounds have degree four. Rust takes the
largest degree among the members active in a round. The registers member, of degree four, is
active only in its last $5 + t$ rounds.
`crates/binary-jolt-verifier/src/claims/registers_read_checking.rs::RegistersReadCheckingSymbolic`,
`crates/binary-jolt-verifier/src/stages/hosted.rs::HostSchedule::merge_widths` -/
def pairDegreeSchedule (addressBits cycleBits : ℕ) : Fin (addressBits + cycleBits) → ℕ :=
  fun round => if round.val < addressBits - 5 then 3 else 4

/-- The rounds of the pair batch: $a + t$ Sum-check rounds with the degrees of
`pairDegreeSchedule`. Each round sends the coefficients of its degree except the linear one. -/
abbrev pairRoundsProtocolSpec (addressBits cycleBits : ℕ) : OracleProtocolSpec :=
  Hosted.scheduledSumcheckProtocolSpec 4
    (Hosted.degreeLeftOf (pairDegreeSchedule addressBits cycleBits)) (addressBits + cycleBits)

/-- The values of the pair batch in wire order: `rs1_ra`, `rs2_ra`, `rd_wa`, `registers_val`,
then the tag and the three reflected selectors, then `ram_ra`, `ram_val`, `ram_final` and the
port endpoint values.
`crates/binary-jolt-verifier/src/stages/memory/read/verify.rs::verify_stream` -/
abbrev pairReadValuesProtocolSpec (plan : PortPlan) : OracleProtocolSpec :=
  OracleProtocolSpec.message F128 fun _ => OracleProtocolSpec.message F128 fun _ =>
    OracleProtocolSpec.message F128 fun _ => OracleProtocolSpec.message F128 fun _ =>
      OracleProtocolSpec.message F128 fun _ => OracleProtocolSpec.message F128 fun _ =>
        OracleProtocolSpec.message F128 fun _ => OracleProtocolSpec.message F128 fun _ =>
          OracleProtocolSpec.message F128 fun _ => OracleProtocolSpec.message F128 fun _ =>
            OracleProtocolSpec.message F128 fun _ =>
              FreeM.append (messagesProtocolSpec (endpointCount plan)) fun _ =>
                OracleProtocolSpec.done

/-- The moves after the protection draw: $\beta$, the scheduled rounds and the values. -/
abbrev pairAfterProtectionProtocolSpec (plan : PortPlan) (addressBits cycleBits : ℕ) :
    OracleProtocolSpec :=
  OracleProtocolSpec.challenge (Fin 3 → F128) <|
    FreeM.append (pairRoundsProtocolSpec addressBits cycleBits) fun _ =>
      pairReadValuesProtocolSpec plan

/-- The moves after the comparison phases: the protection draw, then the rest. -/
abbrev pairAfterComparisonsProtocolSpec (plan : PortPlan) (addressBits cycleBits : ℕ) :
    OracleProtocolSpec :=
  OracleProtocolSpec.challenge (ProtectionDraw addressBits plan) <|
    pairAfterProtectionProtocolSpec plan addressBits cycleBits

/-- **The messages and challenges of the pair batch** for the port plan `plan`, in order:
1. the verifier draws $\tau$, with the six coefficients when no family compares;
2. the comparison phases and the `RegisterRead` phase with six coefficients;
3. the protection draw, as in `configuredProtocolSpec`;
4. the verifier draws $\beta$;
5. $a + t$ Sum-check rounds with the degrees of `pairDegreeSchedule`;
6. the prover sends the eleven values and the port endpoint values.
`crates/binary-jolt-verifier/src/stages/memory/read/verify.rs::verify_stream` -/
abbrev pairReadProtocolSpec (plan : PortPlan) (addressBits cycleBits : ℕ) : OracleProtocolSpec :=
  OracleProtocolSpec.challenge (PairOutputDraw addressBits (portComparisons plan)) <|
    FreeM.append (pairComparisonsProtocolSpec (portComparisons plan)) fun _ =>
      pairAfterComparisonsProtocolSpec plan addressBits cycleBits

/-- The error of each comparison challenge, as in `phasesError`: $1/q$ for the six coefficients,
which Rust draws as one linear group. -/
def pairPhasesError : (shapes : List ComparisonShape) →
    ChallengeNode oracleRoles (pairPhasesProtocolSpec shapes) → ℝ≥0∞
  | [] => fun _ => (Fintype.card F128 : ℝ≥0∞)⁻¹
  | shape :: rest =>
    combineDraw (m := fun _ => ℝ≥0∞) oracleRoles
      (OracleProtocolSpec.challenge (ComparisonDraw shape) OracleProtocolSpec.done)
      (fun _ => OracleProtocolSpec.message F128 fun _ =>
        FreeM.append (pairPhasesProtocolSpec rest) fun _ => OracleProtocolSpec.done)
      (fun _ => ((shape.pointBits + 1 : ℕ) : ℝ≥0∞) / (Fintype.card F128 : ℝ≥0∞)) fun _ =>
    combineDraw (m := fun _ => ℝ≥0∞) oracleRoles
      (OracleProtocolSpec.message F128 fun _ => OracleProtocolSpec.done)
      (fun _ => FreeM.append (pairPhasesProtocolSpec rest) fun _ => OracleProtocolSpec.done)
      (fun _ => 0) fun _ =>
    combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (pairPhasesProtocolSpec rest)
      (fun _ => OracleProtocolSpec.done) (pairPhasesError rest) fun _ _ => 0

/-- The error of each challenge of `pairComparisonsProtocolSpec`: none without a comparison. -/
def pairComparisonsError : (shapes : List ComparisonShape) →
    ChallengeNode oracleRoles (pairComparisonsProtocolSpec shapes) → ℝ≥0∞
  | [] => fun _ => 0
  | shape :: rest => pairPhasesError (shape :: rest)

/-- **The round-by-round error of each challenge of the pair batch**: $a/q$ for the first draw,
`pairComparisonsError`, `protectionError`, $1/q$ for $\beta$, and $3/q$ or $4/q$ for each round
by its degree (`Hosted.scheduledRbrError`). Rust charges the six coefficients as one linear group,
so they cost what the three native coefficients cost.
`crates/binary-jolt-verifier/src/grinding.rs::insert_read_phases` -/
def pairRoundError (plan : PortPlan) (addressBits cycleBits : ℕ) :
    ChallengeNode oracleRoles (pairReadProtocolSpec plan addressBits cycleBits) → ℝ≥0∞ :=
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles
    (OracleProtocolSpec.challenge (PairOutputDraw addressBits (portComparisons plan))
      OracleProtocolSpec.done)
    (fun _ => FreeM.append (pairComparisonsProtocolSpec (portComparisons plan)) fun _ =>
      pairAfterComparisonsProtocolSpec plan addressBits cycleBits)
    (fun _ => (addressBits : ℝ≥0∞) / (Fintype.card F128 : ℝ≥0∞)) fun _ =>
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (pairComparisonsProtocolSpec (portComparisons plan))
    (fun _ => pairAfterComparisonsProtocolSpec plan addressBits cycleBits)
    (pairComparisonsError (portComparisons plan)) fun _ =>
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles
    (OracleProtocolSpec.challenge (ProtectionDraw addressBits plan) OracleProtocolSpec.done)
    (fun _ => pairAfterProtectionProtocolSpec plan addressBits cycleBits)
    (fun _ => protectionError addressBits plan) fun _ =>
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles
    (OracleProtocolSpec.challenge (Fin 3 → F128) OracleProtocolSpec.done)
    (fun _ => FreeM.append (pairRoundsProtocolSpec addressBits cycleBits) fun _ =>
      pairReadValuesProtocolSpec plan)
    (fun _ => (Fintype.card F128 : ℝ≥0∞)⁻¹) fun _ =>
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (pairRoundsProtocolSpec addressBits cycleBits)
    (fun _ => pairReadValuesProtocolSpec plan)
    (Hosted.scheduledRbrError 4 (Hosted.degreeLeftOf (pairDegreeSchedule addressBits cycleBits))
      (addressBits + cycleBits)) fun _ _ => 0

/-- Uniform sampling of the comparison draws and of the six coefficients. -/
@[reducible] def pairPhasesUniformChallenges :
    (shapes : List ComparisonShape) → Choreo.HasUniformChallenges (pairPhasesProtocolSpec shapes)
  | [] => @Choreo.HasUniformChallenges.challenge PairCoefficients inferInstance _
    Choreo.HasUniformChallenges.done
  | shape :: rest =>
    @Choreo.HasUniformChallenges.challenge (ComparisonDraw shape) inferInstance _ <|
    @Choreo.HasUniformChallenges.message F128 _ fun _ =>
      @Choreo.HasUniformChallenges.append _ _ (pairPhasesUniformChallenges rest) fun _ =>
        Choreo.HasUniformChallenges.done

/-- Uniform sampling of the challenges of the comparison phases. -/
@[reducible] def pairComparisonsUniformChallenges :
    (shapes : List ComparisonShape) →
      Choreo.HasUniformChallenges (pairComparisonsProtocolSpec shapes)
  | [] => Choreo.HasUniformChallenges.done
  | shape :: rest => pairPhasesUniformChallenges (shape :: rest)

/-- Uniform sampling of the first draw. -/
@[reducible] def pairOutputDrawSampleable (addressBits : ℕ) :
    (shapes : List ComparisonShape) → SampleableType (PairOutputDraw addressBits shapes)
  | [] => (inferInstance : SampleableType ((Fin addressBits → F128) × PairCoefficients))
  | _ :: _ => (inferInstance : SampleableType (Fin addressBits → F128))

/-- The values after the rounds contain no challenge. -/
@[reducible] def pairValuesUniformChallenges (plan : PortPlan) :
    Choreo.HasUniformChallenges (pairReadValuesProtocolSpec plan) :=
  @Choreo.HasUniformChallenges.message F128 _ fun _ =>
  @Choreo.HasUniformChallenges.message F128 _ fun _ =>
  @Choreo.HasUniformChallenges.message F128 _ fun _ =>
  @Choreo.HasUniformChallenges.message F128 _ fun _ =>
  @Choreo.HasUniformChallenges.message F128 _ fun _ =>
  @Choreo.HasUniformChallenges.message F128 _ fun _ =>
  @Choreo.HasUniformChallenges.message F128 _ fun _ =>
  @Choreo.HasUniformChallenges.message F128 _ fun _ =>
  @Choreo.HasUniformChallenges.message F128 _ fun _ =>
  @Choreo.HasUniformChallenges.message F128 _ fun _ =>
  @Choreo.HasUniformChallenges.message F128 _ fun _ =>
    @Choreo.HasUniformChallenges.append _ _ (messagesUniformChallenges (endpointCount plan))
      fun _ => Choreo.HasUniformChallenges.done

/-- Uniform sampling of every challenge of the pair batch. -/
@[reducible] def pairUniformChallenges (plan : PortPlan) (addressBits cycleBits : ℕ) :
    Choreo.HasUniformChallenges (pairReadProtocolSpec plan addressBits cycleBits) :=
  @Choreo.HasUniformChallenges.challenge _
    (pairOutputDrawSampleable addressBits (portComparisons plan)) _ <|
    @Choreo.HasUniformChallenges.append _ _
      (pairComparisonsUniformChallenges (portComparisons plan)) fun _ =>
      @Choreo.HasUniformChallenges.challenge _ (protectionDrawSampleable addressBits plan) _ <|
        @Choreo.HasUniformChallenges.challenge _ inferInstance _ <|
          @Choreo.HasUniformChallenges.append _ _ inferInstance fun _ =>
            pairValuesUniformChallenges plan

/-! ### The members -/

/-- The product of the multilinear extensions of four tables, with the first coordinates fixed
to the challenges in `fixed`. -/
def fourProductPolynomial {count remaining : ℕ} (fixed : FixedChallenges count remaining)
    (factors : Fin 4 → (Fin count → Fin 2) → F128) : CMvPolynomial remaining F128 :=
  restrictedTable fixed (factors 0) * restrictedTable fixed (factors 1) *
    restrictedTable fixed (factors 2) * restrictedTable fixed (factors 3)

/-- Each free variable has degree at most four in the product, one from each factor. -/
private theorem fourProductPolynomial_degreeOf_le {count remaining : ℕ}
    (fixed : FixedChallenges count remaining) (factors : Fin 4 → (Fin count → Fin 2) → F128)
    (index : Fin remaining) : (fourProductPolynomial fixed factors).degreeOf index ≤ 4 :=
  (degreeOf_mul_le index _ _).trans <| Nat.add_le_add
    ((degreeOf_mul_le index _ _).trans <| Nat.add_le_add
      ((degreeOf_mul_le index _ _).trans <| Nat.add_le_add
        (Spartan.degreeOf_restrictTable_le _ _ _ fixed.property index)
        (Spartan.degreeOf_restrictTable_le _ _ _ fixed.property index))
      (Spartan.degreeOf_restrictTable_le _ _ _ fixed.property index))
    (Spartan.degreeOf_restrictTable_le _ _ _ fixed.property index)

/-- Substituting the next challenge appends it to the fixed coordinates of every factor. -/
private theorem partialEvalFirst_fourProductPolynomial {count remaining : ℕ}
    (fixed : FixedChallenges count (remaining + 1))
    (factors : Fin 4 → (Fin count → Fin 2) → F128) (challenge : F128) :
    CMvPolynomial.partialEvalFirst challenge (fourProductPolynomial fixed factors) =
      fourProductPolynomial (remaining := remaining)
        ⟨fixed.val ++ [challenge], Spartan.length_append_singleton_add _ _ fixed.property⟩
        factors := by
  simp only [fourProductPolynomial, restrictedTable, CMvPolynomial.partialEvalFirst_mul,
    Spartan.partialEvalFirst_restrictTable]

/-- The sum of the products of `terms + 1` quadruples of tables. -/
def fourProductSumPolynomial {count remaining : ℕ} (fixed : FixedChallenges count remaining) :
    (terms : ℕ) → (Fin (terms + 1) → Fin 4 → (Fin count → Fin 2) → F128) →
      CMvPolynomial remaining F128
  | 0, factors => fourProductPolynomial fixed (factors 0)
  | terms + 1, factors => fourProductPolynomial fixed (factors 0) +
    fourProductSumPolynomial fixed terms fun term => factors term.succ

/-- Each free variable has degree at most four in a sum of products of four tables. -/
private theorem fourProductSumPolynomial_degreeOf_le {count remaining : ℕ}
    (fixed : FixedChallenges count remaining) :
    (terms : ℕ) → (factors : Fin (terms + 1) → Fin 4 → (Fin count → Fin 2) → F128) →
      (index : Fin remaining) → (fourProductSumPolynomial fixed terms factors).degreeOf index ≤ 4
  | 0, factors, index => fourProductPolynomial_degreeOf_le fixed (factors 0) index
  | terms + 1, factors, index => (degreeOf_add_le index _ _).trans <| max_le
    (fourProductPolynomial_degreeOf_le fixed (factors 0) index)
    (fourProductSumPolynomial_degreeOf_le fixed terms (fun term => factors term.succ) index)

/-- Substituting the next challenge into a sum of products appends it to every factor. -/
private theorem partialEvalFirst_fourProductSumPolynomial {count remaining : ℕ}
    (fixed : FixedChallenges count (remaining + 1)) (challenge : F128) :
    (terms : ℕ) → (factors : Fin (terms + 1) → Fin 4 → (Fin count → Fin 2) → F128) →
      CMvPolynomial.partialEvalFirst challenge (fourProductSumPolynomial fixed terms factors) =
        fourProductSumPolynomial (remaining := remaining)
          ⟨fixed.val ++ [challenge], Spartan.length_append_singleton_add _ _ fixed.property⟩
          terms factors
  | 0, factors => partialEvalFirst_fourProductPolynomial fixed (factors 0) challenge
  | terms + 1, factors => by
    simp only [fourProductSumPolynomial, CMvPolynomial.partialEvalFirst_add,
      partialEvalFirst_fourProductPolynomial,
      partialEvalFirst_fourProductSumPolynomial fixed challenge terms]

/-- **A sum of products of four tables as a Sum-check summand of degree four**, with `terms + 1`
products read from the oracle data by `factors`. Statements and oracle maps are those of
`productSumSummand`. -/
def fourProductSumSummand (count : ℕ) (oracle : OracleBundle) (terms : ℕ)
    (factors : oracle.Data → Fin (terms + 1) → Fin 4 → (Fin count → Fin 2) → F128) :
    Summand F128 4 where
  Stmt := FixedChallenges count
  Oracle _ := oracle
  poly fixed data := ⟨fourProductSumPolynomial fixed terms (factors data),
    fourProductSumPolynomial_degreeOf_le fixed terms (factors data)⟩
  fixStmt challenge fixed := ⟨fixed.val ++ [challenge],
    Spartan.length_append_singleton_add _ _ fixed.property⟩
  fixOracle _ := OracleMap.id _
  poly_fix challenge fixed data :=
    (partialEvalFirst_fourProductSumPolynomial fixed challenge terms (factors data)).symm

/-- Three factor tables with the constant table one as the fourth factor. -/
def padFactors {α : Type} (factors : Fin 3 → α → F128) : Fin 4 → α → F128 :=
  ![factors 0, factors 1, factors 2, fun _ => 1]

/-- **The reflected term of the registers member**: the four factor tables
$\mathrm{eq}(r_3, j)$ times the placement indicator, $\sum_s \gamma'_s \mathrm{Sel}_s(\bar k, j)$,
the register state at the bit point $p$, and the tag.
`crates/binary-jolt-verifier/src/claims/registers_read_checking.rs::RegistersReadCheckingSymbolic` -/
def pairRegisterFactors (config : ReadConfig) (bits : ReadBits config)
    (tag : Fin (2 ^ config.logT) → F128) (high : HighIncrements config.logT) (p : Fin 6 → F128)
    (r₃ : Fin config.logT → F128) (γHigh : Fin 3 → F128) : Fin 4 → BooleanPoint config → F128 :=
  let table := readFieldTable bits
  let partner := fun point => partnerRegister (registerIndex point)
  ![fun point => lowAddressZero point * Protocol.eq r₃ (Protocol.bits (cycleIndex point)),
    fun point =>
      γHigh 0 * Tables.rs1Ra config.widths table config.pub (partner point) (cycleIndex point) +
      γHigh 1 * Tables.rs2Ra config.widths table config.pub (partner point) (cycleIndex point) +
      γHigh 2 * Tables.rdWa config.widths table config.pub (partner point) (cycleIndex point),
    fun point => mleAt p fun bit =>
      pairRegisterState config bits high (registerIndex point) bit (cycleIndex point),
    fun point => tag (cycleIndex point)]

/-- **The three members of the pair batch**, each a sum of `endpointCount plan + 2` products of
four tables. Term zero is the member's native term over the register state with pair writes
(`portStateMemberFactors` over `pairRegisterState`), with a constant fourth factor. Term one is
the reflected term for the registers member and zero for the others. The remaining terms are the
port terms of the RAM read member (`portRamTerms`), as in `portMembers`.
`crates/binary-jolt-verifier/src/claims/registers_read_checking.rs::RegistersReadCheckingSymbolic` -/
def pairMembers (config : ReadConfig) (oracle : OracleBundle)
    (bitsOf : oracle.Data → ReadBits config) {plan : PortPlan}
    (hooks : PortHooks config oracle plan) (reads : PairReads config oracle) (p : Fin 6 → F128)
    (r₃ : Fin config.logT → F128) (τ : Fin config.logKRam → F128) (γ : PairCoefficients)
    (draws : PortDraws config.logKRam plan) : Fin 3 → Summand F128 4 :=
  fun member => fourProductSumSummand (config.logKRam + config.logT) oracle
    (endpointCount plan + 1) fun data =>
      Fin.cons (padFactors (portStateMemberFactors config hooks (bitsOf data) data
          (pairRegisterState config (bitsOf data) (reads.high data)) p r₃ τ γ.1
          (protectionCoefficient plan draws.2) member))
        (Fin.cons (if member = 0 then pairRegisterFactors config (bitsOf data) (reads.tag data)
              (reads.high data) p r₃ γ.2 else fun _ _ => 0)
          fun term => padFactors (if member = 1 then
              portRamTerms config hooks (bitsOf data) data p r₃
                (protectionCoefficient plan draws.2) draws term
            else fun _ _ => 0))

/-- The members' claimed sums for the pair batch: those of `portTargets`, with
$\gamma'_1 \mathrm{Rs1Hi} + \gamma'_2 \mathrm{Rs2Hi} + \gamma'_3 \mathrm{RdHiPre}$ added to the
registers claim.
`crates/binary-jolt-verifier/src/claims/registers_read_checking.rs::RegistersReadCheckingSymbolic` -/
def pairTargets {plan : PortPlan} {addressBits : ℕ} (γ : PairCoefficients)
    (rs1Value rs2Value rdPreValue ramReadValue : F128) (high : Fin 3 → F128)
    (draws : PortDraws addressBits plan) (memoryTarget : Fin (memoryReads plan) → F128) :
    Fin 3 → F128 :=
  let native := portTargets γ.1 rs1Value rs2Value rdPreValue ramReadValue draws memoryTarget
  ![native 0 + γ.2 ⬝ᵥ high, native 1, native 2]

/-- **The reflected part of the registers member's final claim**:
$s_R\,\mathrm{eq}(r_3, r_4)\,(\gamma'_1 \mathrm{rs1Reflected} + \gamma'_2 \mathrm{rs2Reflected}
+ \gamma'_3 \mathrm{rdReflected})\,\mathrm{registersVal}\cdot\mathrm{tag}$, with the placement
weight $s_R$.
`crates/binary-jolt-verifier/src/claims/registers_read_checking.rs::RegistersReadCheckingSymbolic` -/
def pairRegisterClaim {config : ReadConfig} (r₃ : Fin config.logT → F128) (γHigh : Fin 3 → F128)
    (aRam : Fin config.logKRam → F128) (r₄ : Fin config.logT → F128) (registersVal : F128)
    (values : PairReadValues) : F128 :=
  registerPlacementWeight aRam * Protocol.eq r₃ r₄ *
    (γHigh 0 * values.rs1Reflected + γHigh 1 * values.rs2Reflected +
      γHigh 2 * values.rdReflected) * registersVal * values.tag

/-! ### The pair batch -/

/-- The comparison phases with six coefficients at the end, as `comparisonPhasesProtocol`.
Rust has no comparison phase, and epoch 1 has no comparing family. The cited function places
only the six register coefficients and the protection phase.
`crates/binary-jolt-verifier/src/grinding.rs::insert_read_phases` -/
def pairPhasesProtocol (oracle : OracleBundle)
    (target : ℕ → (shape : ComparisonShape) → ComparisonDraw shape → (Fin 6 → F128) →
      oracle.Data → F128) (p : Fin 6 → F128) :
    (offset : ℕ) → (shapes : List ComparisonShape) →
      Choreo.OracleScript Unit oracle (PairPhasesOutcome shapes) oracle
        (pairPhasesProtocolSpec shapes) Unit Unit
  | _, [] =>
    protocol
      input _, oracles data
      verifier sends challenge γ : PairCoefficients
      output (γ : PairPhasesOutcome []), oracles data
  | offset, shape :: rest =>
    protocol
      input _, oracles data
      verifier sends challenge draw : ComparisonDraw shape
      prover sends z : F128 := target offset shape draw p data
      run outcome, oracles next : oracle ← fun _ =>
        pairPhasesProtocol oracle target p (offset + 1) rest ()
      output (((draw, z), outcome) : PairPhasesOutcome (shape :: rest)), oracles next

/-- The comparison phases of a plan with six coefficients: nothing without a comparison. -/
def pairComparisonsProtocol (oracle : OracleBundle)
    (target : ℕ → (shape : ComparisonShape) → ComparisonDraw shape → (Fin 6 → F128) →
      oracle.Data → F128) (p : Fin 6 → F128) :
    (shapes : List ComparisonShape) →
      Choreo.OracleScript Unit oracle (PairComparisonOutcome shapes) oracle
        (pairComparisonsProtocolSpec shapes) Unit Unit
  | [] =>
    protocol
      input _, oracles data
      output (() : PairComparisonOutcome []), oracles data
  | shape :: rest => pairPhasesProtocol oracle target p 0 (shape :: rest)

/-- The input statement of the pair batch: the configured input and the three high reads
$\mathrm{Rs1Hi}$, $\mathrm{Rs2Hi}$, $\mathrm{RdHiPre}$ at $(p, r_3)$.
`crates/binary-jolt-verifier/src/stages/memory/read/verify.rs::from_upstream` -/
abbrev PairReadInput (config : ReadConfig) (plan : PortPlan) : Type :=
  ConfiguredInput config plan × (Fin 3 → F128)

/-- The output statement of the pair batch: the native output, the port part and the four extra
values. For the empty plan the port part holds the draws and no endpoint value, and the output
language ignores it. -/
abbrev PairReadOutput (config : ReadConfig) (plan : PortPlan) : Type :=
  ReadOutput config × PortOutput config plan × PairReadValues

/-- **The memory read batch with register pair reads** for the port plan `plan`. The steps are
those of `portProtocol`, with four changes:
1. the `RegisterRead` draw has six coefficients $(\gamma, \gamma')$;
2. the registers claim adds $\gamma'$ times the three high reads (`pairTargets`), and the
   registers member gains the reflected term (`pairMembers`);
3. Sum-check runs $a + t$ rounds with the degrees of `pairDegreeSchedule`;
4. the prover sends the four extra values after `registersVal`, and the check adds
   $\beta_R$ times `pairRegisterClaim`.
For the empty plan the port terms, values and claims are empty or zero.
`crates/binary-jolt-verifier/src/stages/memory/read/verify.rs::verify_stream` -/
def pairPortProtocol (config : ReadConfig) (oracle : OracleBundle)
    (bitsOf : oracle.Data → ReadBits config) (plan : PortPlan)
    (hooks : PortHooks config oracle plan) (reads : PairReads config oracle) :
    Choreo.OracleScript (PairReadInput config plan) oracle (PairReadOutput config plan) oracle
      (pairReadProtocolSpec plan config.logKRam config.logT) Unit Unit :=
  protocol
    input claims, oracles _data
    verifier sends challenge τ : PairOutputDraw config.logKRam (portComparisons plan)
    run outcome, oracles afterComparisons : oracle ← fun _ =>
      pairComparisonsProtocol oracle hooks.target (claims.1.native plan).p
        (portComparisons plan) ()
    verifier sends challenge protection : ProtectionDraw config.logKRam plan
    verifier sends challenge β : Fin 3 → F128
    run (s, (_, (fixed : RoundPoints config))), oracles tables : MemberTables oracle ← fun _ =>
      Hosted.scheduledSumcheck
        (Summand.sumOf (pairMembers config oracle bitsOf hooks reads (claims.1.native plan).p
          (claims.1.native plan).r₃ (pairOutputPoint (portComparisons plan) τ)
          (pairRegisterCoefficients (portComparisons plan) τ outcome)
          (pairComparisonNative (portComparisons plan) outcome, protection)))
        (Hosted.degreeLeftOf (pairDegreeSchedule config.logKRam config.logT))
        (config.logKRam + config.logT) Unit
        (β ⬝ᵥ pairTargets (pairRegisterCoefficients (portComparisons plan) τ outcome)
            (claims.1.native plan).rs1Value (claims.1.native plan).rs2Value
            (claims.1.native plan).rdPreValue (claims.1.native plan).ramReadValue claims.2
            (pairComparisonNative (portComparisons plan) outcome, protection)
            (claims.1.memory plan),
          (β, fun _ => initialStatement config))
      using OracleMap.tuple fun _ => afterComparisons
    prover sends rs1Ra : F128 :=
      (portTrueValues config hooks (bitsOf (tables 0)) (tables 0) (claims.1.native plan).p
      (protectionCoefficient plan protection) (pointAddress (fixed 0)) (pointCycle (fixed 0))).rs1Ra
    prover sends rs2Ra : F128 :=
      (portTrueValues config hooks (bitsOf (tables 0)) (tables 0) (claims.1.native plan).p
      (protectionCoefficient plan protection) (pointAddress (fixed 0)) (pointCycle (fixed 0))).rs2Ra
    prover sends rdWa : F128 :=
      (portTrueValues config hooks (bitsOf (tables 0)) (tables 0) (claims.1.native plan).p
      (protectionCoefficient plan protection) (pointAddress (fixed 0)) (pointCycle (fixed 0))).rdWa
    prover sends registersVal : F128 :=
      stateRegistersValue (pairRegisterState config (bitsOf (tables 0)) (reads.high (tables 0)))
        (claims.1.native plan).p (pointAddress (fixed 0)) (pointCycle (fixed 0))
    prover sends tag : F128 :=
      (pairTrueValues config (bitsOf (tables 0)) (reads.tag (tables 0)) (pointAddress (fixed 0))
        (pointCycle (fixed 0))).tag
    prover sends rs1Reflected : F128 :=
      (pairTrueValues config (bitsOf (tables 0)) (reads.tag (tables 0)) (pointAddress (fixed 0))
        (pointCycle (fixed 0))).rs1Reflected
    prover sends rs2Reflected : F128 :=
      (pairTrueValues config (bitsOf (tables 0)) (reads.tag (tables 0)) (pointAddress (fixed 0))
        (pointCycle (fixed 0))).rs2Reflected
    prover sends rdReflected : F128 :=
      (pairTrueValues config (bitsOf (tables 0)) (reads.tag (tables 0)) (pointAddress (fixed 0))
        (pointCycle (fixed 0))).rdReflected
    prover sends ramRa : F128 :=
      (portTrueValues config hooks (bitsOf (tables 0)) (tables 0) (claims.1.native plan).p
      (protectionCoefficient plan protection) (pointAddress (fixed 0)) (pointCycle (fixed 0))).ramRa
    prover sends ramVal : F128 :=
      (portTrueValues config hooks (bitsOf (tables 0)) (tables 0) (claims.1.native plan).p
      (protectionCoefficient plan protection) (pointAddress (fixed 0))
      (pointCycle (fixed 0))).ramVal
    prover sends ramFinal : F128 :=
      (portTrueValues config hooks (bitsOf (tables 0)) (tables 0) (claims.1.native plan).p
      (protectionCoefficient plan protection) (pointAddress (fixed 0))
      (pointCycle (fixed 0))).ramFinal
    run endpoints, oracles final : oracle ← fun _ =>
      sendValues oracle (endpointCount plan) (fun current =>
        portEndpoints config hooks current (claims.1.native plan).p
          (pairComparisonNative (portComparisons plan) outcome, protection)
          (pointAddress (fixed 0)) (pointCycle (fixed 0))) ()
      using (OracleMap.component _ 0).comp tables
    verifier checks "memory read" : s =
      terminalClaim config (claims.1.native plan).p (claims.1.native plan).r₃
          (pairOutputPoint (portComparisons plan) τ)
          (pairRegisterCoefficients (portComparisons plan) τ outcome).1 β
          (pointAddress (fixed 0)) (pointCycle (fixed 0))
          ⟨rs1Ra, rs2Ra, rdWa, registersVal, ramRa, ramVal, ramFinal⟩ +
        β 1 * portRamClaim config (claims.1.native plan).r₃
          (pairComparisonNative (portComparisons plan) outcome, protection)
          (pointAddress (fixed 0)) (pointCycle (fixed 0)) ramVal endpoints +
        β 0 * pairRegisterClaim (claims.1.native plan).r₃
          (pairRegisterCoefficients (portComparisons plan) τ outcome).2
          (pointAddress (fixed 0)) (pointCycle (fixed 0)) registersVal
          ⟨tag, rs1Reflected, rs2Reflected, rdReflected⟩
    output ((⟨(claims.1.native plan).p, pointAddress (fixed 0), pointCycle (fixed 0),
        protectionCoefficient plan protection,
        ⟨rs1Ra, rs2Ra, rdWa, registersVal, ramRa, ramVal, ramFinal⟩⟩,
        ⟨(pairComparisonNative (portComparisons plan) outcome, protection), endpoints⟩,
        ⟨tag, rs1Reflected, rs2Reflected, rdReflected⟩) : PairReadOutput config plan),
      oracles final

/-- The configured output statement made from the native output and the port part. The empty
plan keeps only the native output. -/
def configuredOutputOf {config : ReadConfig} :
    (plan : PortPlan) → ReadOutput config → PortOutput config plan → ConfiguredOutput config plan
  | [], output, _ => output
  | _ :: _, output, port => (output, port)

/-- The read claims with the three register reads replaced by `reads`, in the order rs1, rs2,
rd. -/
def ReadInput.withRegisterReads {config : ReadConfig} (claims : ReadInput config)
    (reads : Fin 3 → F128) : ReadInput config :=
  { claims with rs1Value := reads 0, rs2Value := reads 1, rdPreValue := reads 2 }

/-- The output claims with the opened register value replaced by `value`. -/
def ReadOutput.withRegistersVal {config : ReadConfig} (statement : ReadOutput config)
    (value : F128) : ReadOutput config :=
  { statement with values := { statement.values with registersVal := value } }

/-- **The true input claims of the pair batch.** The configured input claims hold for every read
except the three register reads (`ConfiguredInputHolds`, with those reads set to their native
values). The three register reads are the reads over the register state with pair writes
(`stateRegisterReads` over `pairRegisterState`). The three high reads are the true values at
$(p, r_3)$ (`trueHighReads`). -/
def pairInputLanguage (config : ReadConfig) (oracle : OracleBundle)
    (bitsOf : oracle.Data → ReadBits config) (plan : PortPlan)
    (hooks : PortHooks config oracle plan) (reads : PairReads config oracle) :
    Set (PairReadInput config plan × oracle.Data) :=
  {claim | ConfiguredInputHolds config bitsOf hooks
      ((claim.1.1.native plan).withRegisterReads (stateRegisterReads config (bitsOf claim.2)
        (Tables.regVal config.widths (readFieldTable (bitsOf claim.2)) config.pub)
        (claim.1.1.native plan).p (claim.1.1.native plan).r₃))
      (claim.1.1.memory plan) claim.2 ∧
    ![(claim.1.1.native plan).rs1Value, (claim.1.1.native plan).rs2Value,
        (claim.1.1.native plan).rdPreValue] =
      stateRegisterReads config (bitsOf claim.2) (pairRegisterState config (bitsOf claim.2)
        (reads.high claim.2)) (claim.1.1.native plan).p (claim.1.1.native plan).r₃ ∧
    claim.1.2 = trueHighReads config (bitsOf claim.2) (reads.tag claim.2) (reads.high claim.2)
      (claim.1.1.native plan).p (claim.1.1.native plan).r₃}

/-- **The true output claims of the pair batch.** The configured output claims hold for every
value except `registersVal` (`configuredOutputLanguage`, with that value set to its native
value). The value `registersVal` is the opening over the register state with pair writes
(`stateRegistersValue` over `pairRegisterState`). The four extra values are the true values at
the round point (`pairTrueValues`). -/
def pairOutputLanguage (config : ReadConfig) (oracle : OracleBundle)
    (bitsOf : oracle.Data → ReadBits config) (plan : PortPlan)
    (hooks : PortHooks config oracle plan) (reads : PairReads config oracle) :
    Set (PairReadOutput config plan × oracle.Data) :=
  {claim | (configuredOutputOf plan (claim.1.1.withRegistersVal (stateRegistersValue
        (Tables.regVal config.widths (readFieldTable (bitsOf claim.2)) config.pub) claim.1.1.p
        claim.1.1.aRam claim.1.1.r₄)) claim.1.2.1, claim.2) ∈
      configuredOutputLanguage config oracle bitsOf plan hooks ∧
    claim.1.1.values.registersVal = stateRegistersValue
      (pairRegisterState config (bitsOf claim.2) (reads.high claim.2)) claim.1.1.p claim.1.1.aRam
      claim.1.1.r₄ ∧
    claim.1.2.2 = pairTrueValues config (bitsOf claim.2) (reads.tag claim.2) claim.1.1.aRam
      claim.1.1.r₄}

/-! ### The batch selected by the flag -/

/-- The messages and challenges of the memory read batch selected by the flag. -/
abbrev readProtocolSpec : Bool → PortPlan → ℕ → ℕ → OracleProtocolSpec
  | false, plan, addressBits, cycleBits => configuredProtocolSpec plan addressBits cycleBits
  | true, plan, addressBits, cycleBits => pairReadProtocolSpec plan addressBits cycleBits

/-- The error of each challenge of the memory read batch selected by the flag. -/
def readRoundError : (pair : Bool) → (plan : PortPlan) → (addressBits cycleBits : ℕ) →
    ChallengeNode oracleRoles (readProtocolSpec pair plan addressBits cycleBits) → ℝ≥0∞
  | false, plan, addressBits, cycleBits => configuredRoundError plan addressBits cycleBits
  | true, plan, addressBits, cycleBits => pairRoundError plan addressBits cycleBits

/-- Uniform sampling of every challenge of the memory read batch selected by the flag. -/
@[reducible] instance readUniformChallenges : (pair : Bool) → (plan : PortPlan) →
    (addressBits cycleBits : ℕ) →
      Choreo.HasUniformChallenges (readProtocolSpec pair plan addressBits cycleBits)
  | false, plan, addressBits, cycleBits => configuredUniformChallenges plan addressBits cycleBits
  | true, plan, addressBits, cycleBits => pairUniformChallenges plan addressBits cycleBits

/-- The input statement selected by the flag. -/
abbrev ReadInputOf (config : ReadConfig) (plan : PortPlan) : Bool → Type
  | false => ConfiguredInput config plan
  | true => PairReadInput config plan

/-- The output statement selected by the flag. -/
abbrev ReadOutputOf (config : ReadConfig) (plan : PortPlan) : Bool → Type
  | false => ConfiguredOutput config plan
  | true => PairReadOutput config plan

/-- **The memory read batch selected by the flag `pair`.** Without pair reads it is
`configuredProtocol`. With them it is `pairPortProtocol`, with the tag of `reads`, which the
configured batch ignores.
`crates/binary-jolt-verifier/src/stages/memory/read/registers_read_checking.rs::with_pair_reads` -/
def readProtocol : (pair : Bool) → (config : ReadConfig) → (oracle : OracleBundle) →
    (bitsOf : oracle.Data → ReadBits config) → (plan : PortPlan) →
    PortHooks config oracle plan → PairReads config oracle →
    Choreo.OracleScript (ReadInputOf config plan pair) oracle (ReadOutputOf config plan pair)
      oracle (readProtocolSpec pair plan config.logKRam config.logT) Unit Unit
  | false, config, oracle, bitsOf, plan, hooks, _ =>
    configuredProtocol config oracle bitsOf plan hooks
  | true, config, oracle, bitsOf, plan, hooks, reads =>
    pairPortProtocol config oracle bitsOf plan hooks reads

/-- The true input claims selected by the flag. -/
def readInputLanguage : (pair : Bool) → (config : ReadConfig) → (oracle : OracleBundle) →
    (bitsOf : oracle.Data → ReadBits config) → (plan : PortPlan) →
    PortHooks config oracle plan → PairReads config oracle →
    Set (ReadInputOf config plan pair × oracle.Data)
  | false, config, oracle, bitsOf, plan, hooks, _ =>
    configuredInputLanguage config oracle bitsOf plan hooks
  | true, config, oracle, bitsOf, plan, hooks, reads =>
    pairInputLanguage config oracle bitsOf plan hooks reads

/-- The true output claims selected by the flag. -/
def readOutputLanguage : (pair : Bool) → (config : ReadConfig) → (oracle : OracleBundle) →
    (bitsOf : oracle.Data → ReadBits config) → (plan : PortPlan) →
    PortHooks config oracle plan → PairReads config oracle →
    Set (ReadOutputOf config plan pair × oracle.Data)
  | false, config, oracle, bitsOf, plan, hooks, _ =>
    configuredOutputLanguage config oracle bitsOf plan hooks
  | true, config, oracle, bitsOf, plan, hooks, reads =>
    pairOutputLanguage config oracle bitsOf plan hooks reads

/-! ### The flag `false` gives the configured batch -/

/-- Without pair reads the messages and challenges are those of the configured batch. -/
theorem readProtocolSpec_false (plan : PortPlan) (addressBits cycleBits : ℕ) :
    readProtocolSpec false plan addressBits cycleBits =
      configuredProtocolSpec plan addressBits cycleBits :=
  rfl

/-- Without pair reads the errors are those of the configured batch. -/
theorem readRoundError_false (plan : PortPlan) (addressBits cycleBits : ℕ) :
    readRoundError false plan addressBits cycleBits =
      configuredRoundError plan addressBits cycleBits :=
  rfl

/-- Without pair reads the batch is `configuredProtocol`, for every tag table. -/
theorem readProtocol_false (config : ReadConfig) (oracle : OracleBundle)
    (bitsOf : oracle.Data → ReadBits config) (plan : PortPlan)
    (hooks : PortHooks config oracle plan) (reads : PairReads config oracle) :
    readProtocol false config oracle bitsOf plan hooks reads =
      configuredProtocol config oracle bitsOf plan hooks :=
  rfl

/-- Without pair reads the input language is the configured one. -/
theorem readInputLanguage_false (config : ReadConfig) (oracle : OracleBundle)
    (bitsOf : oracle.Data → ReadBits config) (plan : PortPlan)
    (hooks : PortHooks config oracle plan) (reads : PairReads config oracle) :
    readInputLanguage false config oracle bitsOf plan hooks reads =
      configuredInputLanguage config oracle bitsOf plan hooks :=
  rfl

/-- Without pair reads the output language is the configured one. -/
theorem readOutputLanguage_false (config : ReadConfig) (oracle : OracleBundle)
    (bitsOf : oracle.Data → ReadBits config) (plan : PortPlan)
    (hooks : PortHooks config oracle plan) (reads : PairReads config oracle) :
    readOutputLanguage false config oracle bitsOf plan hooks reads =
      configuredOutputLanguage config oracle bitsOf plan hooks :=
  rfl

/-! ### Statements -/

/-- **Completeness of the memory read batch, with or without pair reads.** For every flag, port
plan, port data and tag table, the honest prover passes from true input claims to true output
claims with error zero. `PlanOccupied` is the premise of `ConfiguredComplete`: every listed family
does something.
`crates/binary-jolt-verifier/src/stages/memory/read/verify.rs::verify_stream` -/
def PairReadComplete : Prop :=
  ∀ (pair : Bool) (config : ReadConfig) (oracle : OracleBundle)
    (bitsOf : oracle.Data → ReadBits config) (plan : PortPlan)
    (hooks : PortHooks config oracle plan) (reads : PairReads config oracle)
    (challenges : StatefulOracle unifSpec
      (challengeSpec oracleRoles (readProtocolSpec pair plan config.logKRam config.logT))),
    PlanOccupied plan →
    (Choreo.oracleReduction (readProtocol pair config oracle bitsOf plan hooks reads)).completeness
      challenges
      {claim | claim.1 ∈ readInputLanguage pair config oracle bitsOf plan hooks reads}
      {claim | claim.1 ∈ readOutputLanguage pair config oracle bitsOf plan hooks reads} 0

/-- **Round-by-round soundness of the memory read batch, with or without pair reads**, from
`readInputLanguage` to `readOutputLanguage`, with uniform challenges and the errors of
`readRoundError`. With pair reads each round costs its degree over $q$: three in the low address
rounds and four elsewhere. `PlanOccupied` is the premise of `ConfiguredRoundByRoundSound`.
`crates/binary-jolt-verifier/src/stages/memory/read/verify.rs::verify_stream` -/
def PairReadRoundByRoundSound : Prop :=
  ∀ (pair : Bool) (config : ReadConfig) (oracle : OracleBundle)
    (bitsOf : oracle.Data → ReadBits config) (plan : PortPlan)
    (hooks : PortHooks config oracle plan) (reads : PairReads config oracle),
    PlanOccupied plan →
    (Choreo.oracleVerifier (readProtocol pair config oracle bitsOf plan hooks reads)).rbrSoundness
      (readInputLanguage pair config oracle bitsOf plan hooks reads)
      (readOutputLanguage pair config oracle bitsOf plan hooks reads)
      (readRoundError pair plan config.logKRam config.logT)

/-- **Round-by-round knowledge soundness of the memory read batch, with or without pair reads**,
with the errors of `PairReadRoundByRoundSound` and an empty auxiliary witness. -/
def PairReadKnowledgeSound : Prop :=
  ∀ (pair : Bool) (config : ReadConfig) (oracle : OracleBundle)
    (bitsOf : oracle.Data → ReadBits config) (plan : PortPlan)
    (hooks : PortHooks config oracle plan) (reads : PairReads config oracle),
    PlanOccupied plan →
    (Choreo.oracleVerifier
        (readProtocol pair config oracle bitsOf plan hooks reads)).rbrKnowledgeSoundness
      (fun input (_ : Unit) => input ∈ readInputLanguage pair config oracle bitsOf plan hooks reads)
      (fun _ _ output (_ : Unit) =>
        output ∈ readOutputLanguage pair config oracle bitsOf plan hooks reads)
      (readRoundError pair plan config.logKRam config.logT)

end BinaryJoltQed.Piop.Memory.Read
