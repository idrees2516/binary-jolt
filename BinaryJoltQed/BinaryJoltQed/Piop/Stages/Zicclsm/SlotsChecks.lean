import BinaryJoltQed.Piop.Stages.Zicclsm.RouterSlots

/-!
# The verifier's checks of `router.slots` for `RV64I_Zicclsm`

`router.slots` of the mask-2 verifier has two forms (`zicclsmSlotsForm`), and this file states
what the verifier checks in each, as formulas in transcript order. Both forms first draw the lane
pair `c = (c_A, c_B)`, and both end with the terminal check `v' = c_0 ∑_ρ W_ρ(x) f_ρ` on the
five sent folds `f_ρ` at the slot point `x`. The side family adds no check.

* With no straddle family the verifier draws `c_0` and runs the 17 rounds of degree two from
  `c_0 (c_A az + c_B bz + cz + θ⁴ eq(ρ₁, 1))`, as in RV64I (`eval_routerSlots`).
* With a straddle family it draws `(c_0, α)` and runs six head rounds from
  `c_0 (c_A az + c_B bz + cz + θ⁴ eq(ρ₁, 1)) + α v_G`, where `v_G` is the gathers' summed claim. It
  reads the exit message `(c_native, c_mem)` with no check and runs the eleven tail rounds from
  `c_native`. The residual `v_head − c_native` goes to the output claims unchecked.

## Main definitions

* `slotsOrdinaryTranscript`, `slotsPrefixTranscript`: transcripts of the two forms.

## Main statements

* `eval_routerSlotsOrdinary`: the checks with no straddle family.
* `eval_prefixRouterSlotsSide`: the checks with a straddle family.
* `eval_routerSlotsZicclsm`: the checks of the mask-2 stage `routerSlotsZicclsmStage`, both forms
  in one statement, at the mask-2 route weight.

## References

* the lane pair: `crates/binary-jolt-verifier/src/bitz/bridge/slots/stream.rs:212`;
* the rounds: `crates/binary-jolt-verifier/src/stages/engine.rs:723-737`; the folds read at lines
  740-743 and the weighted terminal built and checked at lines 785-796;
* the exit between head and tail: `crates/binary-jolt-verifier/src/sumcheck/stream.rs:96-123`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive
open BinaryJoltQed.Protocol
open BinaryJoltQed.Verifier.Transcript (F128)

variable {O : OracleBundle} {logT : ℕ} {Γ ι : Type} (N : SlotsNative O logT)
  (side : SlotsPrefixInput logT Γ → O.Data → ι → MvPolynomial (Fin 17) F128)
  (degree_le : ∀ y d i j, (side y d i).degreeOf j ≤ 2)

/-! ## With no straddle family -/

/-- **A transcript of `router.slots` with no straddle family**, in transcript order: the lane
pair `c`, the member coefficient `β`, the rounds and the sent folds. -/
def slotsOrdinaryTranscript (c : Fin 2 → F128) (β : Unit → F128)
    (rounds : OracleTranscript (zicclsmSlotsBatch (Γ := Γ) N).roundsSpec)
    (folds : RouterSlotsFolds) :
    OracleTranscript (routerSlotsOrdinaryStage N side degree_le).spec :=
  (slotsPrefixDraw N fun y d => ∀ i, side y d i = 0).seqTranscript (input := id)
    ((zicclsmSlotsBatch N).stageWithSide (zicclsmSlotsSide N side degree_le)) ⟨c, ⟨⟩⟩
    ((zicclsmSlotsBatch N).transcript β rounds folds)

/-- **The verifier's checks of `router.slots` with no straddle family**, in transcript order. On
the lane pair `c`, the coefficient `β`, the rounds and the sent folds `f_ρ`, the verifier makes
the round checks of the rounds decoded from `β (c_A az + c_B bz + cz + θ⁴ eq(ρ₁, 1))`, which give
the slot point `x`, then the terminal check `v' = β ∑_ρ W_ρ(x) f_ρ` at the mask-2 route weight
`W`. It outputs the input claims, `x` and the folds.
`crates/binary-jolt-verifier/src/stages/engine.rs::verify` (lines 723-743 and 785-796) -/
theorem eval_routerSlotsOrdinary (y : SlotsPrefixInput logT Γ) (d : O.Data) (c : Fin 2 → F128)
    (β : Unit → F128) (rounds : OracleTranscript (zicclsmSlotsBatch (Γ := Γ) N).roundsSpec)
    (folds : RouterSlotsFolds) :
    ((routerSlotsOrdinaryStage N side degree_le).script y).eval d
        (slotsOrdinaryTranscript N side degree_le c β rounds folds) =
      let B := zicclsmSlotsBatch (Γ := Γ) N
      let claim := β () * (c 0 * y.values.az + c 1 * y.values.bz + y.values.cz +
        Encoding.theta ^ 4 * eq y.ρ₁ (bits (1 : Fin (2 ^ 6))))
      let tr := B.decode claim rounds
      let x := B.point tr
      (B.roundChecks claim tr ++
          [⟨"terminal", decide (B.finalValue claim tr =
            β () * ∑ ρ, N.weight y.ρ₁ c x ρ * folds.get ρ)⟩],
        ⟨y, x, folds⟩, d) := by
  have window (m) : (zicclsmSlotsBatch (Γ := Γ) N).window m = MemberWindow.full := rfl
  have sum (f : (zicclsmSlotsBatch (Γ := Γ) N).Member → F128) : ∑ m, f m = f () :=
    Fintype.sum_unique (ι := Unit) f
  refine (eval_drawStage_seq (zicclsmSlotsBatch (Γ := Γ) N) id y d c β rounds folds).trans ?_
  simp only [BatchSpec.Terminal, BatchSpec.residual, BatchSpec.combinedClaim, BatchSpec.expected,
    window, MemberWindow.idleScale_full, sum, mul_one,
    show (zicclsmSlotsBatch (Γ := Γ) N).deferred = none from rfl, reduceCtorEq, ite_false,
    ne_eq, not_true_eq_false, false_or, Option.map_none]
  rfl

/-! ## With a straddle family -/

/-- A draw followed by any stage evaluates as that stage on the drawn value: the draw sends
nothing and checks nothing. -/
private theorem eval_drawStage_then {In Mid Out C : Type} [SampleableType C]
    {Pre : In → O.Data → Prop} {Post : WithValue In C → O.Data → Prop} {ε : ENNReal}
    (s : Stage O Mid Out) (input : WithValue In C → Mid) (x : In) (d : O.Data) (c : C)
    (tr : OracleTranscript s.spec) :
    (((drawStage C Pre Post ε).seq s input).script x).eval d
        ((drawStage C Pre Post ε).seqTranscript s ⟨c, ⟨⟩⟩ tr) =
      (s.script (input ⟨x, c⟩)).eval d tr := by
  erw [Stage.eval_seq]
  erw [show ((drawStage C Pre Post ε).script x).eval d ⟨c, ⟨⟩⟩ = ([], ⟨x, c⟩, d) from rfl]
  exact Prod.ext (List.nil_append _) rfl

variable (G : SlotsGathers O Γ)

/-- **A transcript of `router.slots` with a straddle family**, in transcript order: the lane pair
`c`, the coefficients `(β, α)`, the head rounds, the exit message `(c_native, e)`, the tail
rounds and the sent folds. -/
def slotsPrefixTranscript (c coeffs : Fin 2 → F128)
    (head : OracleTranscript (slotsPrefixBatch N G).headSpec) (ex : F128 × G.Extra)
    (tail : OracleTranscript (slotsPrefixBatch N G).tailSpec) (folds : RouterSlotsFolds) :
    OracleTranscript (prefixRouterSlotsSideStage N G side degree_le).spec :=
  (slotsPrefixDraw N fun y d => G.Holds y.gathers d ∧ ∀ i, side y d i = 0).seqTranscript
    (input := id) ((slotsPrefixBatch N G).stageWithSide (slotsPrefixSide N G side degree_le))
    ⟨c, ⟨⟩⟩ ((slotsPrefixBatch N G).transcript coeffs head ex tail folds)

/-- **The verifier's checks of `router.slots` with a straddle family**, in transcript order. On
the lane pair `c`, the coefficients `(β, α)`, the head rounds, the exit message
`(c_native, e)`, the tail rounds and the sent folds `f_ρ`, the verifier makes the round checks of
the head rounds decoded from `β (c_A az + c_B bz + cz + θ⁴ eq(ρ₁, 1)) + α v_G`, which give the
head point `r_h` and the head value `v_head`; then those of the tail rounds decoded from
`c_native`, which give `r_t` and `v'`; then the terminal check `v' = β ∑_ρ W_ρ(x) f_ρ` at the
slot point `x = (r_h, r_t)`. The exit message adds no check. It outputs the input claims, `x`,
the folds, `α`, the exit fields `e` and the residual `v_head − c_native`.
`crates/binary-jolt-verifier/src/sumcheck/stream.rs:96-123` -/
theorem eval_prefixRouterSlotsSide (y : SlotsPrefixInput logT Γ) (d : O.Data)
    (c coeffs : Fin 2 → F128) (head : OracleTranscript (slotsPrefixBatch N G).headSpec)
    (ex : F128 × G.Extra) (tail : OracleTranscript (slotsPrefixBatch N G).tailSpec)
    (folds : RouterSlotsFolds) :
    ((prefixRouterSlotsSideStage N G side degree_le).script y).eval d
        (slotsPrefixTranscript N side degree_le G c coeffs head ex tail folds) =
      let B := slotsPrefixBatch N G
      let claim := coeffs 0 * (c 0 * y.values.az + c 1 * y.values.bz + y.values.cz +
        Encoding.theta ^ 4 * eq y.ρ₁ (bits (1 : Fin (2 ^ 6)))) + coeffs 1 * G.claim y.gathers
      let hr := decodeRounds (Finset.univ.sup B.headDeg) (degreeLeft B.headDeg) B.exit claim head
      let rh := Sumcheck.sumcheckChallenges F128 (Finset.univ.sup B.headDeg) B.exit hr
      let vHead := Sumcheck.sumcheckTarget F128 (Finset.univ.sup B.headDeg) B.exit claim hr
      let tr := decodeRounds (Finset.univ.sup B.tailDeg) (degreeLeft B.tailDeg) B.tail ex.1 tail
      let rt := Sumcheck.sumcheckChallenges F128 (Finset.univ.sup B.tailDeg) B.tail tr
      let v' := Sumcheck.sumcheckTarget F128 (Finset.univ.sup B.tailDeg) B.tail ex.1 tr
      (roundChecks (Finset.univ.sup B.headDeg) B.exit claim hr ++
          (roundChecks (Finset.univ.sup B.tailDeg) B.tail ex.1 tr ++
            [⟨"terminal", decide (v' =
              coeffs 0 * ∑ ρ, N.weight y.ρ₁ c (Fin.append rh rt) ρ * folds.get ρ)⟩]),
        ⟨y, Fin.append rh rt, folds, coeffs 1, ex.2, vHead - ex.1⟩, d) := by
  refine (eval_drawStage_then ((slotsPrefixBatch N G).stageWithSide
    (slotsPrefixSide N G side degree_le)) id y d c
    ((slotsPrefixBatch N G).transcript coeffs head ex tail folds)).trans ?_
  exact PrefixBatch.eval_prefixBatch (slotsPrefixBatch N G) ⟨y, c⟩ d coeffs head ex tail folds

/-! ## The mask-2 stage in both forms -/

variable (adm : ZicclsmAdmitted) (view : TableView adm.layout O)
  (bitsOf : O.Data → adm.layout.BitTable) (Z : ZicclsmSlotGathers O Γ)
  (zside : SlotsPrefixInput adm.layout.logT Γ → O.Data → ι → MvPolynomial (Fin 17) F128)
  (zdegree_le : ∀ y d i j, (zside y d i).degreeOf j ≤ 2)

/-- **The verifier's checks of `router.slots` for `RV64I_Zicclsm`, in both forms**, at the
mask-2 route weight `W = zicclsmSlotWeight adm`. The stage `routerSlotsZicclsmStage adm view bitsOf
Z side _` is `zicclsmSlotsForm adm.occupancy.any …` by definition, so its checks are the first
part of this statement when no straddle family is declared (`adm.occupancy.any = false`) and the
second when one is. Both start with the lane pair `c = (c_A, c_B)` and end with the terminal check
`v' = β_0 ∑_ρ W_ρ(x) f_ρ` on the sent folds `f_ρ` at the slot point `x`.

* No family: on `c`, the coefficient `β`, the rounds and the folds, the verifier makes the round
  checks of the 17 rounds decoded from `β (c_A az + c_B bz + cz + θ⁴ eq(ρ₁, 1))`, which give `x`
  and `v'`, then the terminal check. It outputs the input claims, `x` and the folds.
* A family: on `c`, the coefficients `(β, α)`, the head rounds, the exit message
  `(c_native, c_mem)`, the tail rounds and the folds, the verifier makes the round checks of the
  six head rounds decoded from `β (c_A az + c_B bz + cz + θ⁴ eq(ρ₁, 1)) + α v_G`, with `v_G` the
  gathers' summed claim, which give `r_h` and `v_head`; then those of the eleven tail rounds
  decoded from `c_native`, which give `r_t` and `v'`; then the terminal check at
  `x = (r_h, r_t)`. The exit message adds no check. It outputs the input claims, `x`, the folds,
  `α`, `c_mem` and the residual `v_head − c_native`.

The side family adds no check in either form. -/
theorem eval_routerSlotsZicclsm (y : SlotsPrefixInput adm.layout.logT Γ) (d : O.Data) :
    (∀ (c : Fin 2 → F128) (β : Unit → F128)
        (rounds : OracleTranscript
          (zicclsmSlotsBatch (Γ := Γ) (zicclsmSlotsNative adm view bitsOf)).roundsSpec)
        (folds : RouterSlotsFolds),
      ((zicclsmSlotsForm false (zicclsmSlotsNative adm view bitsOf) Z zside zdegree_le).script
          y).eval d
          (slotsOrdinaryTranscript (zicclsmSlotsNative adm view bitsOf) zside zdegree_le c β
            rounds folds) =
        let B := zicclsmSlotsBatch (Γ := Γ) (zicclsmSlotsNative adm view bitsOf)
        let claim := β () * (c 0 * y.values.az + c 1 * y.values.bz + y.values.cz +
          Encoding.theta ^ 4 * eq y.ρ₁ (bits (1 : Fin (2 ^ 6))))
        let tr := B.decode claim rounds
        let x := B.point tr
        (B.roundChecks claim tr ++
            [⟨"terminal", decide (B.finalValue claim tr =
              β () * ∑ ρ, zicclsmSlotWeight adm y.ρ₁ c x ρ * folds.get ρ)⟩],
          ⟨y, x, folds⟩, d)) ∧
    (∀ (c coeffs : Fin 2 → F128)
        (head : OracleTranscript
          (slotsPrefixBatch (zicclsmSlotsNative adm view bitsOf) Z.toSlotsGathers).headSpec)
        (ex : F128 × F128)
        (tail : OracleTranscript
          (slotsPrefixBatch (zicclsmSlotsNative adm view bitsOf) Z.toSlotsGathers).tailSpec)
        (folds : RouterSlotsFolds),
      ((zicclsmSlotsForm true (zicclsmSlotsNative adm view bitsOf) Z zside zdegree_le).script
          y).eval d
          (slotsPrefixTranscript (zicclsmSlotsNative adm view bitsOf) zside zdegree_le
            Z.toSlotsGathers c coeffs head ex tail folds) =
        let B := slotsPrefixBatch (zicclsmSlotsNative adm view bitsOf) Z.toSlotsGathers
        let claim := coeffs 0 * (c 0 * y.values.az + c 1 * y.values.bz + y.values.cz +
          Encoding.theta ^ 4 * eq y.ρ₁ (bits (1 : Fin (2 ^ 6)))) + coeffs 1 * Z.claim y.gathers
        let hr := decodeRounds (Finset.univ.sup B.headDeg) (degreeLeft B.headDeg) B.exit claim
          head
        let rh := Sumcheck.sumcheckChallenges F128 (Finset.univ.sup B.headDeg) B.exit hr
        let vHead := Sumcheck.sumcheckTarget F128 (Finset.univ.sup B.headDeg) B.exit claim hr
        let tr := decodeRounds (Finset.univ.sup B.tailDeg) (degreeLeft B.tailDeg) B.tail ex.1
          tail
        let rt := Sumcheck.sumcheckChallenges F128 (Finset.univ.sup B.tailDeg) B.tail tr
        let v' := Sumcheck.sumcheckTarget F128 (Finset.univ.sup B.tailDeg) B.tail ex.1 tr
        (roundChecks (Finset.univ.sup B.headDeg) B.exit claim hr ++
            (roundChecks (Finset.univ.sup B.tailDeg) B.tail ex.1 tr ++
              [⟨"terminal", decide (v' = coeffs 0 *
                ∑ ρ, zicclsmSlotWeight adm y.ρ₁ c (Fin.append rh rt) ρ * folds.get ρ)⟩]),
          ⟨y, Fin.append rh rt, folds, coeffs 1, ex.2, vHead - ex.1⟩, d)) :=
  ⟨eval_routerSlotsOrdinary (zicclsmSlotsNative adm view bitsOf) zside zdegree_le y d,
    eval_prefixRouterSlotsSide (zicclsmSlotsNative adm view bitsOf) zside zdegree_le
      Z.toSlotsGathers y d⟩

end BinaryJoltQed.Piop.Stages
