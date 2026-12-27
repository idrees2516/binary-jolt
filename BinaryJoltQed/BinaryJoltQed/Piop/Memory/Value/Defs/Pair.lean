import BinaryJoltQed.Piop.Memory.Value.Defs.Protocol
import BinaryJoltQed.Piop.Memory.Value.Defs.Languages
import BinaryJoltQed.Piop.Memory.Read.Defs.PairHistory
import Batteries.Tactic.OpenPrivate

/-!
# The value evaluation with register pair writes

A register pair write stores a 128-bit value in a register and its partner. The partner is the
register whose index differs in the lowest bit. The low half updates the destination register, as
in the native batch. The high half updates the partner with the high increment $\mathrm{IncHi}$.

With pair writes the register member of the value evaluation gains one term:
$\sum_j \mathrm{lt}(j, r_4)\,\mathrm{RdWa}(\bar a_{\rm reg}, j)\,\mathrm{IncHi}(p, j)$, where
$\bar a_{\rm reg}$ is the register point with its lowest coordinate flipped. The prover sends two
more values after `inc`: `RdWa` at $(\bar a_{\rm reg}, r_5)$ and `IncHi` at $(p, r_5)$. The degree
of each round stays four.

The flag `pair : Bool` selects the batch. With `false` every definition here is the native batch
of `Value.protocol`, by definition. With `true` it is the pair batch.

## Main definitions

* `HighIncrementTable`, `reflectedRegisterPoint`, `reflectedWriteTable`, `highIncrementTable`:
  the high increment and the reflected write address.
* `pairMemberSummand`, `pairValueSummand`: the members and the batched summand with the pair term.
* `PairValues`, `pairValuesAt`, `pairTerminalValue`: the two extra values and the final claim.
* `pairValueEvaluationProtocolSpec`, `pairValueRoundError`, `pairProtocol`: the pair batch.
* `valueProtocolSpec`, `valueRoundError`, `ValueOutputOf`, `valueProtocol`,
  `valueInputLanguage`, `valueOutputLanguage`: the batch selected by the flag.
* `PairValueComplete`, `PairValueRoundByRoundSound`, `PairValueKnowledgeSound`: the security
  statements for both values of the flag.

## Main statements

* `valueProtocolSpec_false`, `valueRoundError_false`, `valueProtocol_false`,
  `valueInputLanguage_false`, `valueOutputLanguage_false`: the flag `false` gives the native batch.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Memory.Value

open scoped ENNReal Interactive.Choreo.ProtocolNotation
open CPoly Interactive Interaction OracleComp PFunctor FreeM Sumcheck CoreDefinitions
open BinaryJoltQed.Protocol BinaryJoltQed.Verifier BinaryJoltQed.Verifier.Transcript

open private restricted_three memberResidual_degreeOf_le partialEvalFirst_memberResidual
  from BinaryJoltQed.Piop.Memory.Value.Defs.Summand

-- The polynomial arithmetic uses the equality test of `Value.Defs.Summand`, so the summands match.
attribute [local instance] fieldComparison lawfulFieldComparison

/-! ### The high increment and the reflected write address -/

/-- **The high increment table.** It gives, for oracle data, a bit and a cycle, the bit of the
high increment of that cycle (`Read.HighIncrements`, the table the read batch uses). The pair
writes of the GF(2^128) link store this increment in the partner register. The table is a
parameter because the link's tables are not modeled yet.
`crates/binary-jolt-verifier/src/stages/memory/value/val_evaluation.rs::RegistersValEvaluation::derive_opening_points` -/
abbrev HighIncrementTable (config : ValueConfig) : Type :=
  config.Oracle.Data → Read.HighIncrements config.logT

/-- **The reflected register point** $\bar a_{\rm reg}$: the register point $a_{\rm reg}$ with
its lowest coordinate $x$ replaced by $1 + x$. On a Boolean point it names the partner register,
whose index differs in the lowest bit.
`crates/binary-jolt-verifier/src/points.rs::reflect_register` -/
def reflectedRegisterPoint (config : ValueConfig) (aRam : Fin config.logKRam → F128) :
    Fin 5 → F128 :=
  fun index => if index.val = 0 then 1 + registerPoint config aRam index
    else registerPoint config aRam index

/-- $\mathrm{RdWa}(\bar a_{\rm reg}, j)$ at each cycle $j$: the destination-register indicator of
the fetched row at the reflected register point.
`crates/binary-jolt-verifier/src/stages/memory/value/val_evaluation.rs::RegistersValEvaluation::derive_opening_points` -/
def reflectedWriteTable (config : ValueConfig) (witness : config.Oracle.Data)
    (aRam : Fin config.logKRam → F128) (cycle : Fin (2 ^ config.logT)) : F128 :=
  EvalContext.mleAt (reflectedRegisterPoint config aRam) fun register =>
    Tables.rdWa config.widths (config.trace witness) config.pub register cycle

/-- $\mathrm{IncHi}(p, j)$ at each cycle $j$: the high increment bits at the bit point $p$. -/
def highIncrementTable (config : ValueConfig) (high : HighIncrementTable config)
    (witness : config.Oracle.Data) (p : Fin 6 → F128) (cycle : Fin (2 ^ config.logT)) : F128 :=
  EvalContext.mleAt p fun bit => high witness bit cycle

/-- **The register identity with pair writes**:
$\mathrm{RegistersVal} = \sum_j \mathrm{lt}(j, r_4)\,(\mathrm{RdWa}(a_{\rm reg}, j)
(1 + \mathrm{Store}(j))\,\mathrm{Inc}(p, j) + \mathrm{RdWa}(\bar a_{\rm reg}, j)\,
\mathrm{IncHi}(p, j))$. The second term is the high half that a pair write stores in the partner.
`crates/binary-jolt-verifier/src/claims/val_evaluation.rs::RegistersValEvaluationSymbolic` -/
def PairRegisterIdentity (config : ValueConfig) (high : HighIncrementTable config)
    (input : ValueInput config) (witness : config.Oracle.Data) : Prop :=
  input.registersVal = ∑ cycle, beforeTable input.r₄ cycle *
    (writeAddressTable config witness input.aRam cycle * (1 + storeTable config witness cycle) *
        incrementTable config witness input.p cycle +
      reflectedWriteTable config witness input.aRam cycle *
        highIncrementTable config high witness input.p cycle)

/-! ### The summand with the pair term -/

/-- The pair term with its first cycle coordinates fixed to the challenges in `fixed`:
$\tilde\ell\,\tilde W'\,\tilde H$, with $\ell$ = `beforeTable`, $W'$ = `reflectedWriteTable` and
$H$ = `highIncrementTable`.
`crates/binary-jolt-verifier/src/claims/val_evaluation.rs::RegistersValEvaluationSymbolic` -/
def pairResidual (config : ValueConfig) (high : HighIncrementTable config)
    (witness : config.Oracle.Data) (data : MemberData config) {remaining : ℕ}
    (fixed : FixedCycles config remaining) : CMvPolynomial remaining F128 :=
  restrictedCycle fixed (beforeTable data.input.r₄) *
    restrictedCycle fixed (reflectedWriteTable config witness data.input.aRam) *
    restrictedCycle fixed (highIncrementTable config high witness data.input.p)

/-- Member `0` is the register member with the pair term added, and member `1` the RAM member. -/
def pairMemberResidual (config : ValueConfig) (high : HighIncrementTable config) (member : Fin 2)
    (witness : config.Oracle.Data) (data : MemberData config) {remaining : ℕ}
    (fixed : FixedCycles config remaining) : CMvPolynomial remaining F128 :=
  if member = 0 then
    memberResidual config member witness data fixed + pairResidual config high witness data fixed
  else memberResidual config member witness data fixed

/-- Each free cycle variable of a pair member has degree at most four. -/
private theorem pairMemberResidual_degreeOf_le (config : ValueConfig)
    (high : HighIncrementTable config) (member : Fin 2) (witness : config.Oracle.Data)
    (data : MemberData config) {remaining : ℕ} (fixed : FixedCycles config remaining)
    (index : Fin remaining) :
    (pairMemberResidual config high member witness data fixed).degreeOf index ≤ 4 := by
  unfold pairMemberResidual
  split
  · exact (degreeOf_add_le index _ _).trans (max_le
      (memberResidual_degreeOf_le fixed index member witness data)
      ((restricted_three fixed index _ _ _).trans (by norm_num)))
  · exact memberResidual_degreeOf_le fixed index member witness data

/-- Substituting the next challenge into a pair member appends the challenge to the fixed cycles. -/
private theorem partialEvalFirst_pairMemberResidual (config : ValueConfig)
    (high : HighIncrementTable config) (member : Fin 2) (witness : config.Oracle.Data)
    (data : MemberData config) {remaining : ℕ} (fixed : FixedCycles config (remaining + 1))
    (challenge : F128) :
    CMvPolynomial.partialEvalFirst challenge
        (pairMemberResidual config high member witness data fixed) =
      pairMemberResidual config high member witness data (remaining := remaining)
        ⟨fixed.val ++ [challenge], Spartan.length_append_singleton_add _ _ fixed.property⟩ := by
  unfold pairMemberResidual
  split
  · simp only [CMvPolynomial.partialEvalFirst_add, partialEvalFirst_memberResidual, pairResidual,
      restrictedCycle, CMvPolynomial.partialEvalFirst_mul, Spartan.partialEvalFirst_restrictTable]
  · exact partialEvalFirst_memberResidual config member witness data fixed challenge

/-- **Member `member` of the pair value evaluation as a Sum-check summand of degree four.** It is
`memberSummand` with the pair term added to the register member. Statements, fixing and oracles
are those of `memberSummand`.
`crates/binary-jolt-verifier/src/claims/val_evaluation.rs::RegistersValEvaluationSymbolic` -/
def pairMemberSummand (config : ValueConfig) (high : HighIncrementTable config) (member : Fin 2) :
    Summand F128 4 where
  Stmt remaining := MemberStatement config remaining
  Oracle _ := config.Oracle
  poly statement witness :=
    ⟨pairMemberResidual config high member witness statement.1 statement.2,
      pairMemberResidual_degreeOf_le config high member witness statement.1 statement.2⟩
  fixStmt challenge statement := (statement.1, ⟨statement.2.val ++ [challenge],
    Spartan.length_append_singleton_add _ _ statement.2.property⟩)
  fixOracle _ := OracleMap.id _
  poly_fix challenge statement witness :=
    (partialEvalFirst_pairMemberResidual config high member witness statement.1 statement.2
      challenge).symm

/-- **The batched summand of the pair value evaluation**: `Summand.sumOf pairMemberSummand`, with
both members reading one shared copy of the oracle data, as in `valueSummand`.
`crates/binary-jolt-verifier/src/stages/memory/value/verify.rs::Prepared::native_terminal` -/
def pairValueSummand (config : ValueConfig) (high : HighIncrementTable config) :
    Summand F128 4 where
  Stmt remaining := (Summand.sumOf (pairMemberSummand config high)).Stmt remaining
  Oracle _ := config.Oracle
  poly statement witness :=
    (Summand.sumOf (pairMemberSummand config high)).poly statement fun _ => witness
  fixStmt := (Summand.sumOf (pairMemberSummand config high)).fixStmt
  fixOracle _ := OracleMap.id _
  poly_fix challenge statement witness :=
    (Summand.sumOf (pairMemberSummand config high)).poly_fix challenge statement fun _ => witness

/-! ### The extra values and the final claim -/

/-- **The two extra values of the pair batch**, in wire order: `RdWa` at
$(\bar a_{\rm reg}, r_5)$ and `IncHi` at $(p, r_5)$.
`crates/binary-jolt-verifier/src/stages/memory/value/verify.rs::ValueClaims::cells` -/
structure PairValues where
  /-- The value of `RdWa` at the reflected register point. -/
  rdReflected : F128
  /-- The value of the high increment `IncHi` at $(p, r_5)$. -/
  incHi : F128

/-- The true extra values at the cycle point $r_5$. These are the honest prover's messages.
`crates/binary-jolt-verifier/src/stages/memory/value/val_evaluation.rs::RegistersValEvaluation::derive_opening_points` -/
def pairValuesAt (config : ValueConfig) (high : HighIncrementTable config)
    (aRam : Fin config.logKRam → F128) (p : Fin 6 → F128) (r₅ : Fin config.logT → F128)
    (witness : config.Oracle.Data) : PairValues :=
  ⟨EvalContext.mleAt r₅ (reflectedWriteTable config witness aRam),
    EvalContext.mleAt r₅ (highIncrementTable config high witness p)⟩

/-- **The final claim of the pair batch**: `terminalValue` plus
$\beta_R\,\mathrm{lt}(r_5, r_4)\,\mathrm{rdReflected}\cdot\mathrm{incHi}$, the pair term at $r_5$.
`crates/binary-jolt-verifier/src/claims/val_evaluation.rs::RegistersValEvaluationSymbolic` -/
def pairTerminalValue (config : ValueConfig) (input : ValueInput config) (γ β : Fin 2 → F128)
    (r₅ : Fin config.logT → F128) (values : Verifier.Stages.Memory.Value.Values)
    (pairValues : PairValues) (portValues : Fin config.portCount → F128) : F128 :=
  terminalValue config input γ β r₅ values portValues +
    β 0 * (lt r₅ input.r₄ * pairValues.rdReflected * pairValues.incHi)

/-! ### The pair batch -/

/-- The prover's messages after the last round of the pair batch, in wire order: `rd_wa`,
`store`, `inc`, then `rd_reflected` and `inc_hi`, then `ram_ra` and the port write values.
`crates/binary-jolt-verifier/src/stages/memory/value/verify.rs::Prepared::parts` -/
abbrev pairValuesProtocolSpec (portCount : ℕ) : OracleProtocolSpec :=
  OracleProtocolSpec.message F128 fun _ => OracleProtocolSpec.message F128 fun _ =>
    OracleProtocolSpec.message F128 fun _ => OracleProtocolSpec.message F128 fun _ =>
      OracleProtocolSpec.message F128 fun _ => OracleProtocolSpec.message F128 fun _ =>
        OracleProtocolSpec.message (Fin portCount → F128) fun _ => OracleProtocolSpec.done

/-- **The messages and challenges of the pair batch.** They are those of
`valueEvaluationProtocolSpec`, with the two extra values after `inc`. The draws and the rounds
are unchanged.
`crates/binary-jolt-verifier/src/stages/memory/value/verify.rs::verify_stream` -/
abbrev pairValueEvaluationProtocolSpec (logCycles portCount : ℕ) : OracleProtocolSpec :=
  FreeM.append coefficientPairProtocolSpec fun _ =>
    FreeM.append coefficientPairProtocolSpec fun _ =>
      FreeM.append (quarticCodec.sumcheckProtocolSpec logCycles) fun _ =>
        pairValuesProtocolSpec portCount

/-- The round-by-round error of each challenge of the pair batch: $1/q$ for each coefficient
pair and $4/q$ for each round challenge, as in `valueEvaluationRoundError`. -/
def pairValueRoundError (logCycles portCount : ℕ) :
    ChallengeNode oracleRoles (pairValueEvaluationProtocolSpec logCycles portCount) → ℝ≥0∞ :=
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles coefficientPairProtocolSpec
    (fun _ => FreeM.append coefficientPairProtocolSpec fun _ =>
      FreeM.append (quarticCodec.sumcheckProtocolSpec logCycles) fun _ =>
        pairValuesProtocolSpec portCount)
    (fun _ => (Fintype.card F128 : ℝ≥0∞)⁻¹) fun _ =>
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles coefficientPairProtocolSpec
    (fun _ => FreeM.append (quarticCodec.sumcheckProtocolSpec logCycles) fun _ =>
      pairValuesProtocolSpec portCount)
    (fun _ => (Fintype.card F128 : ℝ≥0∞)⁻¹) fun _ =>
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles
    (quarticCodec.sumcheckProtocolSpec logCycles) (fun _ => pairValuesProtocolSpec portCount)
    (quarticCodec.sumcheckRbrError logCycles) fun _ _ => 0

/-- The values after the last round contain no challenge. -/
@[reducible] def pairValuesUniformChallenges (portCount : ℕ) :
    Choreo.HasUniformChallenges (pairValuesProtocolSpec portCount) :=
  @Choreo.HasUniformChallenges.message F128 _ fun _ =>
    @Choreo.HasUniformChallenges.message F128 _ fun _ =>
      @Choreo.HasUniformChallenges.message F128 _ fun _ =>
        @Choreo.HasUniformChallenges.message F128 _ fun _ =>
          @Choreo.HasUniformChallenges.message F128 _ fun _ =>
            @Choreo.HasUniformChallenges.message F128 _ fun _ =>
              @Choreo.HasUniformChallenges.message (Fin portCount → F128) _ fun _ =>
                Choreo.HasUniformChallenges.done

/-- Uniform sampling of every challenge of the pair batch, as in
`valueEvaluationUniformChallenges`. -/
@[reducible] def pairValueUniformChallenges (logCycles portCount : ℕ) :
    Choreo.HasUniformChallenges (pairValueEvaluationProtocolSpec logCycles portCount) :=
  @Choreo.HasUniformChallenges.append _ _ inferInstance fun _ =>
    @Choreo.HasUniformChallenges.append _ _ inferInstance fun _ =>
      @Choreo.HasUniformChallenges.append _ _ inferInstance fun _ =>
        pairValuesUniformChallenges portCount

/-- **The value evaluation with register pair writes.** The steps are those of `Value.protocol`
with two changes. The register member carries the pair term (`pairValueSummand`). The prover
sends the two extra values after `inc` (`pairValuesAt`), and the check uses `pairTerminalValue`.
The output adds the two extra values to the native output.
`crates/binary-jolt-verifier/src/stages/memory/value/verify.rs::verify_stream` -/
def pairProtocol (config : ValueConfig) (high : HighIncrementTable config) :
    Choreo.OracleScript (ValueInput config) config.Oracle (ValueOutput config × PairValues)
      config.Oracle (pairValueEvaluationProtocolSpec config.logT config.portCount) Unit Unit :=
  protocol
    input claims
    run (ramTarget, γ, _) ← fun _ =>
      Batching.combineClaims (B := config.Oracle) (independentGenerator (Fin 2) F128) Unit
        (ramClaims config claims)
    run (target, β, statements) ← fun _ =>
      Batching.combineClaims (B := config.Oracle) (independentGenerator (Fin 2) F128) Unit
        (memberClaims config claims γ ramTarget)
    run (e, (_, final)), oracles witness ← fun _ =>
      (pairValueSummand config high).sumcheckWith ![0, 1] quarticCodec config.logT Unit
        (target, (β, statements))
    prover sends rdWa : F128 :=
      (nativeValuesAt config claims.aRam claims.p (final 0).2.point witness).rdWa
    prover sends store : F128 :=
      (nativeValuesAt config claims.aRam claims.p (final 0).2.point witness).store
    prover sends inc : F128 :=
      (nativeValuesAt config claims.aRam claims.p (final 0).2.point witness).inc
    prover sends rdReflected : F128 :=
      (pairValuesAt config high claims.aRam claims.p (final 0).2.point witness).rdReflected
    prover sends incHi : F128 :=
      (pairValuesAt config high claims.aRam claims.p (final 0).2.point witness).incHi
    prover sends ramRa : F128 :=
      (nativeValuesAt config claims.aRam claims.p (final 0).2.point witness).ramRa
    prover sends wa : Fin config.portCount → F128 :=
      portValuesAt config claims.aRam claims.p (final 0).2.point witness
    verifier checks "memory value" :
      e = pairTerminalValue config claims γ β (final 0).2.point ⟨rdWa, store, inc, ramRa⟩
        ⟨rdReflected, incHi⟩ wa
    output (⟨claims.aRam, claims.p, (final 0).2.point, ⟨rdWa, store, inc, ramRa⟩, wa⟩,
        ⟨rdReflected, incHi⟩), oracles witness

/-- **The true input claims of the pair batch**: the pair register identity and the two RAM
identities hold on the attached oracle data. -/
def pairInputLanguage (config : ValueConfig) (high : HighIncrementTable config) :
    Set (ValueInput config × config.Oracle.Data) :=
  {claim | PairRegisterIdentity config high claim.1 claim.2 ∧
    RamValueIdentity config claim.1 claim.2 ∧ RamFinalIdentity config claim.1 claim.2}

/-- **The true output claims of the pair batch**: the native output is true (`outputLanguage`)
and the two extra values are the true openings at $r_5$ (`pairValuesAt`). -/
def pairOutputLanguage (config : ValueConfig) (high : HighIncrementTable config) :
    Set ((ValueOutput config × PairValues) × config.Oracle.Data) :=
  {claim | (claim.1.1, claim.2) ∈ outputLanguage config ∧
    claim.1.2 = pairValuesAt config high claim.1.1.aRam claim.1.1.p claim.1.1.r₅ claim.2}

/-! ### The batch selected by the flag -/

/-- The messages and challenges of the value evaluation: `valueEvaluationProtocolSpec` without
pair writes and `pairValueEvaluationProtocolSpec` with them. -/
abbrev valueProtocolSpec : Bool → ℕ → ℕ → OracleProtocolSpec
  | false, logCycles, portCount => valueEvaluationProtocolSpec logCycles portCount
  | true, logCycles, portCount => pairValueEvaluationProtocolSpec logCycles portCount

/-- The error of each challenge of the value evaluation selected by the flag. -/
def valueRoundError : (pair : Bool) → (logCycles portCount : ℕ) →
    ChallengeNode oracleRoles (valueProtocolSpec pair logCycles portCount) → ℝ≥0∞
  | false, logCycles, portCount => valueEvaluationRoundError logCycles portCount
  | true, logCycles, portCount => pairValueRoundError logCycles portCount

/-- Uniform sampling of every challenge of the value evaluation selected by the flag. -/
@[reducible] instance valueUniformChallenges : (pair : Bool) → (logCycles portCount : ℕ) →
    Choreo.HasUniformChallenges (valueProtocolSpec pair logCycles portCount)
  | false, logCycles, portCount => valueEvaluationUniformChallenges logCycles portCount
  | true, logCycles, portCount => pairValueUniformChallenges logCycles portCount

/-- The output of the value evaluation: `ValueOutput` without pair writes, and with them the
native output and the two extra values. -/
abbrev ValueOutputOf (config : ValueConfig) : Bool → Type
  | false => ValueOutput config
  | true => ValueOutput config × PairValues

/-- **The value evaluation selected by the flag `pair`.** Without pair writes it is
`Value.protocol`. With them it is `pairProtocol`, with the high increment table `high`, which the
native batch ignores.
`crates/binary-jolt-verifier/src/stages/memory/value/val_evaluation.rs::with_pair_writes` -/
def valueProtocol : (pair : Bool) → (config : ValueConfig) → HighIncrementTable config →
    Choreo.OracleScript (ValueInput config) config.Oracle (ValueOutputOf config pair)
      config.Oracle (valueProtocolSpec pair config.logT config.portCount) Unit Unit
  | false, config, _ => Value.protocol config
  | true, config, high => pairProtocol config high

/-- The true input claims of the value evaluation selected by the flag. -/
def valueInputLanguage : (pair : Bool) → (config : ValueConfig) → HighIncrementTable config →
    Set (ValueInput config × config.Oracle.Data)
  | false, config, _ => inputLanguage config
  | true, config, high => pairInputLanguage config high

/-- The true output claims of the value evaluation selected by the flag. -/
def valueOutputLanguage : (pair : Bool) → (config : ValueConfig) → HighIncrementTable config →
    Set (ValueOutputOf config pair × config.Oracle.Data)
  | false, config, _ => outputLanguage config
  | true, config, high => pairOutputLanguage config high

/-! ### The flag `false` gives the native batch -/

/-- Without pair writes the messages and challenges are those of the native batch. -/
theorem valueProtocolSpec_false (logCycles portCount : ℕ) :
    valueProtocolSpec false logCycles portCount = valueEvaluationProtocolSpec logCycles portCount :=
  rfl

/-- Without pair writes the errors are those of the native batch. -/
theorem valueRoundError_false (logCycles portCount : ℕ) :
    valueRoundError false logCycles portCount = valueEvaluationRoundError logCycles portCount :=
  rfl

/-- Without pair writes the batch is `Value.protocol`, for every high increment table. -/
theorem valueProtocol_false (config : ValueConfig) (high : HighIncrementTable config) :
    valueProtocol false config high = Value.protocol config :=
  rfl

/-- Without pair writes the input language is the native one. -/
theorem valueInputLanguage_false (config : ValueConfig) (high : HighIncrementTable config) :
    valueInputLanguage false config high = inputLanguage config :=
  rfl

/-- Without pair writes the output language is the native one. -/
theorem valueOutputLanguage_false (config : ValueConfig) (high : HighIncrementTable config) :
    valueOutputLanguage false config high = outputLanguage config :=
  rfl

/-! ### Statements -/

/-- **Completeness of the value evaluation, with or without pair writes.** For every flag,
configuration and high increment table, the honest prover passes from true input claims to true
output claims with error zero. Read `valueInputLanguage` and `valueOutputLanguage` for the claims.
No premise is needed: the high increment is any table, and the honest prover opens it.
`crates/binary-jolt-verifier/src/stages/memory/value/verify.rs::verify_stream` -/
def PairValueComplete : Prop :=
  ∀ (pair : Bool) (config : ValueConfig) (high : HighIncrementTable config)
    (oracle : StatefulOracle unifSpec
      (challengeSpec oracleRoles (valueProtocolSpec pair config.logT config.portCount))),
    (Choreo.oracleReduction (valueProtocol pair config high)).completeness oracle
      {claim | claim.1 ∈ valueInputLanguage pair config high}
      {claim | claim.1 ∈ valueOutputLanguage pair config high} 0

/-- **Round-by-round soundness of the value evaluation, with or without pair writes.** The
verifier with uniform challenges is round-by-round sound from `valueInputLanguage` to
`valueOutputLanguage`. The error of each challenge is `valueRoundError`: $1/q$ for each
coefficient pair and $4/q$ for each round. The pair term keeps the round degree at four.
`crates/binary-jolt-verifier/src/stages/memory/value/verify.rs::verify_stream` -/
def PairValueRoundByRoundSound : Prop :=
  ∀ (pair : Bool) (config : ValueConfig) (high : HighIncrementTable config),
    (Choreo.oracleVerifier (valueProtocol pair config high)).rbrSoundness
      (valueInputLanguage pair config high) (valueOutputLanguage pair config high)
      (valueRoundError pair config.logT config.portCount)

/-- **Round-by-round knowledge soundness of the value evaluation, with or without pair writes**,
with the errors of `PairValueRoundByRoundSound` and an empty auxiliary witness. The oracle data is
attached to every claim, so nothing is left to extract. -/
def PairValueKnowledgeSound : Prop :=
  ∀ (pair : Bool) (config : ValueConfig) (high : HighIncrementTable config),
    (Choreo.oracleVerifier (valueProtocol pair config high)).rbrKnowledgeSoundness
      (fun input (_ : Unit) => input ∈ valueInputLanguage pair config high)
      (fun _ _ output (_ : Unit) => output ∈ valueOutputLanguage pair config high)
      (valueRoundError pair config.logT config.portCount)

end BinaryJoltQed.Piop.Memory.Value
