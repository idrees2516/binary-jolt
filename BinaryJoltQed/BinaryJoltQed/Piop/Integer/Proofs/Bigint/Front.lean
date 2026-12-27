import BinaryJoltQed.Piop.Integer.Defs.Bigint.Front
import BinaryJoltQed.Piop.Integer.Proofs.Security
import BinaryJoltQed.Piop.Integer.Proofs.Version
import BinaryJoltQed.Piop.Integer.Records.Proofs.Layout.Forms
import BinaryJoltQed.Piop.Bigint.Proofs.Class
import BinaryJoltQed.Spec.Full.Epoch1.ListFacts

/-!
# The front's arithmetic check over catalogue classes: reductions, soundness, completeness

The check of `Piop/Integer/Defs/Bigint/Front.lean` runs on the integer equations of a class
layout. This file proves three things about it.

* At the default version it is today's M check: an M layout gives the same integer system.
* Its dimensions are the version's: $E$, $D$, the joint draw and the $\lambda$ count.
* It is sound: round by round, it reduces the integer equations of the layout to a true bit
  query, with the error `bitzFrontRoundError`. The premise is the residual bound, and a fixed
  prime must be at least $2^D$.
* The integer equations are every used slot's class equations on its decoded bits
  (`integerEquationsHold_iff`). This needs every slot's class among the blocks (`SlotsInBlocks`)
  and every block's forms to decode (`FormsDecode`).
* It is complete: bits on which every used slot's class equations hold reach a true bit query,
  except with the sampler's abort probability `primeAbortProbability`.
* Rust's Xbigint records, encoded or padding, satisfy their class equations on their view values.
  `Piop/Integer/Proofs/Bigint/RecordBits.lean` shows that a slot's projected bits decode to those
  view values when they are the record's logical bits. That the honest bit vector carries each
  record at its slot's positions is the premise `hbits` there.
  `Piop/Integer/Proofs/Bigint/RecordVector.lean` proves it for layouts that place bits apart.

## Main statements

* `Records.MLayout.toClassLayout_toIntegerSystem`: the M instance is today's integer system.
* `ClassLayout.equationCount_eq_frontEquations`, `ClassLayout.logBound_eq_frontDefectBits`,
  `ClassLayout.jointCharge_eq_jointDrawDegree`, `ClassLayout.jointDrawCount_eq`,
  `ClassLayout.lambdaCount_eq`: the dimensions.
* `ClassLayout.integerEquationsHold_iff`: the integer language is every slot's class equations.
* `ClassLayout.slotForm_eval_decodedViews`: a placed form is its class form on decoded views.
* `ClassLayout.classFront_round_by_round_sound`, `ClassLayout.classFront_complete`.
* `classFrontError_default`: the M value of the error.
* `CatalogueClass.formsDecode_m`: every M class reads its forms on decoded bits.
* `bigint_equationsHoldOn_encode`, `bigint_equationsHoldOn_dummy`: Rust's Xbigint records
  satisfy their class equations.
-/

namespace BinaryJoltQed.Piop.Integer

open scoped BigOperators ENNReal
open Interactive
open Records (MOpcode MLayout RankOneEquation)
open Ext.Bigint (Call)

/-! ### Facts about the classes -/

namespace CatalogueClass

/-- Every M class's forms read its equations on decoded bits. -/
theorem formsDecode_m (op : MOpcode) : (CatalogueClass.m op).FormsDecode :=
  fun equation eqn side bits he => Records.class_form_eval op equation side bits eqn he

/-- Past a class's last equation, its constants vanish. -/
theorem formConstant_of_none {cls : CatalogueClass} {equation : ℕ}
    (h : cls.equations[equation]? = none) (side : FormSide) :
    cls.formConstant equation side = 0 := by
  cases cls <;>
    simp_all [formConstant, equations, Records.IntegerClass.formConstant, Bigint.formConstant]

/-- Past a class's last equation, its bit coefficients vanish. -/
theorem bitCoefficient_of_none {cls : CatalogueClass} {equation : ℕ}
    (h : cls.equations[equation]? = none) (side : FormSide) (bit : ℕ) :
    cls.bitCoefficient equation side bit = 0 := by
  cases cls <;>
    simp_all [bitCoefficient, equations, Records.IntegerClass.bitCoefficient,
      Bigint.bitCoefficient]

end CatalogueClass

/-- **A record from Rust's Xbigint encoder satisfies its class's equations.**
`crates/binary-jolt-arith/src/integer/bigint.rs::BigintClass::encode` -/
theorem bigint_equationsHoldOn_encode (call : Call) {a b : ℕ} {r : Bigint.RecordValues}
    (h : Bigint.encode call a b = some r) :
    (CatalogueClass.bigint call).EquationsHoldOn (Bigint.viewValues call r) :=
  Bigint.encode_equationsHold call h

/-- **The padding record of an Xbigint class satisfies its class's equations.**
`crates/binary-jolt-arith/src/integer/bigint.rs::BigintClass::dummy` -/
theorem bigint_equationsHoldOn_dummy (call : Call) :
    (CatalogueClass.bigint call).EquationsHoldOn
      (Bigint.viewValues call (Bigint.dummyRecord call)) :=
  Bigint.dummyRecord_equationsHold call

/-! ### The M instance -/

/-- Two families of forms that agree as functions of the equation index give equal fields. -/
private theorem heq_of_count {k k' : ℕ} (h : k = k') {β : Type} (f : ℕ → β) :
    HEq (fun e : Fin k => f e.val) (fun e : Fin k' => f e.val) := by
  subst h; rfl

namespace Records.MLayout

variable (layout : MLayout)

/-- The M instance has the M layout's number of equation slots. -/
theorem toClassLayout_equationCount :
    layout.toClassLayout.equationCount = layout.equationCount := by
  simp [ClassLayout.equationCount, MLayout.equationCount, MLayout.toClassLayout,
    Function.comp_def, CatalogueClass.equations]

/-- The M instance has the M layout's integer bound. -/
theorem toClassLayout_logBound : layout.toClassLayout.logBound = layout.logBound := by
  simp [ClassLayout.logBound, MLayout.logBound, MLayout.toClassLayout, Function.comp_def,
    CatalogueClass.defectBits]

/-- The M instance places the same forms as the M layout. -/
theorem toClassLayout_slotForm (equation : ℕ) (side : FormSide) (slot : ℕ) :
    layout.toClassLayout.slotForm equation side slot = layout.slotForm equation side slot := by
  simp only [ClassLayout.slotForm, MLayout.slotForm, MLayout.toClassLayout]
  rcases layout.slotRecord slot with _ | ⟨op, index⟩ <;> rfl

/-- The M layout's residual bound is the M instance's. -/
theorem toClassLayout_residualBounded (hBound : layout.ResidualBounded) :
    layout.toClassLayout.ResidualBounded := by
  intro bits equation slot
  have h := hBound bits
    ⟨equation.val, (toClassLayout_equationCount layout) ▸ equation.isLt⟩ slot
  simp only [toClassLayout_slotForm, toClassLayout_logBound]
  exact h

/-- **At the default version the check is today's M check.** An M layout and its class layout
give the same integer system. So every M theorem about `MLayout.toIntegerSystem` holds for the
M instance unchanged. -/
theorem toClassLayout_toIntegerSystem (hBound : layout.ResidualBounded)
    (hClass : layout.toClassLayout.ResidualBounded) :
    layout.toClassLayout.toIntegerSystem hClass = layout.toIntegerSystem hBound := by
  have hE := toClassLayout_equationCount layout
  have hForm : HEq
      (fun (e : Fin layout.toClassLayout.equationCount) (side : FormSide)
        (slot : Fin (2 ^ layout.logSlots)) => layout.toClassLayout.slotForm e side slot)
      (fun (e : Fin layout.equationCount) (side : FormSide)
        (slot : Fin (2 ^ layout.logSlots)) => layout.slotForm e side slot) := by
    have : (fun (e : Fin layout.toClassLayout.equationCount) (side : FormSide)
        (slot : Fin (2 ^ layout.logSlots)) => layout.toClassLayout.slotForm e side slot) =
        fun (e : Fin layout.toClassLayout.equationCount) (side : FormSide)
          (slot : Fin (2 ^ layout.logSlots)) => layout.slotForm e.val side slot.val := by
      funext e side slot
      exact toClassLayout_slotForm layout _ _ _
    rw [this]
    exact heq_of_count hE fun e side (slot : Fin (2 ^ layout.logSlots)) =>
      layout.slotForm e side slot.val
  unfold ClassLayout.toIntegerSystem MLayout.toIntegerSystem
  congr 1
  all_goals
    first
    | exact toClassLayout_logBound layout
    | exact proof_irrel_heq _ _

end Records.MLayout

/-! ### The dimensions -/

namespace CatalogueClass

/-- An Xbigint class has two equations. -/
theorem length_equations_bigint (call : Call) : (CatalogueClass.bigint call).equations.length = 2 :=
  rfl

/-- The defect bound of a `MULMOD` class is 513 bits. -/
theorem defectBits_mulmod (m : Ext.Bigint.Modulus) :
    (CatalogueClass.bigint (.mulmod m)).defectBits = 513 := rfl

/-- The defect bound of an `INVMOD` class is 512 bits. -/
theorem defectBits_invmod (m : Ext.Bigint.Modulus) :
    (CatalogueClass.bigint (.invmod m)).defectBits = 512 := rfl

end CatalogueClass

namespace ClassLayout

variable (layout : ClassLayout)

/-- With every block an M block, reading only M blocks changes nothing. -/
private theorem map_ite_isM {blocks : List CatalogueClass}
    (h : ∀ cls ∈ blocks, cls.isM = true) (f : CatalogueClass → ℕ) :
    blocks.map (fun cls => if cls.isM then f cls else 0) = blocks.map f :=
  List.map_congr_left fun cls mem => by simp [h cls mem]

/-- The most equations of all blocks: the M blocks', or two with an Xbigint block. -/
private theorem foldr_equations (blocks : List CatalogueClass) :
    (blocks.map fun cls => cls.equations.length).foldr max 0 =
      max ((blocks.map fun cls => if cls.isM then cls.equations.length else 0).foldr max 0)
        (if (blocks.any CatalogueClass.isMulmod || blocks.any CatalogueClass.isInvmod) = true
          then 2 else 0) := by
  induction blocks with
  | nil => rfl
  | cons cls rest ih =>
    simp only [List.map_cons, List.foldr_cons, List.any_cons, ih]
    rcases cls with op | call
    · simp only [CatalogueClass.isM, CatalogueClass.isMulmod, CatalogueClass.isInvmod,
        Bool.false_or, ite_true]
      simp only [max_def]
      split_ifs <;> omega
    · rcases call with m | m <;>
        simp only [CatalogueClass.isM, CatalogueClass.isMulmod, CatalogueClass.isInvmod,
          CatalogueClass.length_equations_bigint, Bool.true_or, Bool.false_or, Bool.or_true,
          ite_true, ite_false, Bool.false_eq_true] <;>
        simp only [max_def] <;> split_ifs <;> omega

/-- The largest defect bound of all blocks: the M blocks', 513 with `MULMOD`, 512 with `INVMOD`. -/
private theorem foldr_defects (blocks : List CatalogueClass) :
    (blocks.map CatalogueClass.defectBits).foldr max 0 =
      max ((blocks.map fun cls => if cls.isM then cls.defectBits else 0).foldr max 0)
        (max (if blocks.any CatalogueClass.isMulmod = true then 513 else 0)
          (if blocks.any CatalogueClass.isInvmod = true then 512 else 0)) := by
  induction blocks with
  | nil => rfl
  | cons cls rest ih =>
    simp only [List.map_cons, List.foldr_cons, List.any_cons, ih]
    rcases cls with op | call
    · simp only [CatalogueClass.isM, CatalogueClass.isMulmod, CatalogueClass.isInvmod,
        Bool.false_or, ite_true]
      simp only [max_def]
      split_ifs <;> omega
    · rcases call with m | m <;>
        simp only [CatalogueClass.isM, CatalogueClass.isMulmod, CatalogueClass.isInvmod,
          CatalogueClass.defectBits_mulmod, CatalogueClass.defectBits_invmod, Bool.true_or,
          Bool.false_or, ite_true, ite_false, Bool.false_eq_true] <;>
        simp only [max_def] <;> split_ifs <;> omega

/-- **The layout's $E$ is the version's.** The premise says the version admits the layout. -/
theorem equationCount_eq_frontEquations (version : BitzVersion) (admits : layout.Admits version) :
    layout.equationCount = version.frontEquations layout.frontClasses := by
  cases version with
  | default =>
    rw [BitzVersion.frontEquations_default]
    simp only [equationCount, frontClasses, map_ite_isM (admits rfl)]
  | xbigint =>
    simp only [equationCount, BitzVersion.frontEquations, BitzVersion.coversBigint,
      BitzVersion.includesXbigint, Bool.true_and, frontClasses, foldr_equations,
      bigintEquationCount]

/-- **The layout's $D$ is the version's.** The premise says the version admits the layout. -/
theorem logBound_eq_frontDefectBits (version : BitzVersion) (admits : layout.Admits version) :
    layout.logBound = version.frontDefectBits layout.frontClasses := by
  cases version with
  | default =>
    rw [BitzVersion.frontDefectBits_default]
    simp only [logBound, frontClasses, map_ite_isM (admits rfl)]
  | xbigint =>
    simp only [logBound, BitzVersion.frontDefectBits, BitzVersion.includesXbigint,
      Bool.true_and, frontClasses, foldr_defects, bigintDefectBits, ite_true, ite_false,
      Bool.false_eq_true]

/-- **The joint draw's charge is the version's joint-draw degree**: $m$ atoms, plus one when
$E > 1$. `bitzFrontRoundError` charges this many atoms at the joint draw.
`crates/binary-jolt-verifier/src/bitz/piop/layout.rs::IntegerLayout::outer_draw_loss` -/
theorem jointCharge_eq_jointDrawDegree (version : BitzVersion) (admits : layout.Admits version)
    (hBound : layout.ResidualBounded) :
    (layout.toIntegerSystem hBound).logRecords +
        (if 1 < (layout.toIntegerSystem hBound).equationCount then 1 else 0) =
      version.jointDrawDegree layout.frontClasses layout.logSlots := by
  simp only [toIntegerSystem, BitzVersion.jointDrawDegree, BitzVersion.drawsEta,
    ← equationCount_eq_frontEquations layout version admits, decide_eq_true_eq]
  by_cases h : 1 < layout.equationCount <;> simp [h]

/-- **The joint draw has the version's number of coordinates**, $m + E - 1$.
`crates/binary-jolt-verifier/src/bitz/piop/verify.rs::run` (`draws`; the clear
`challenge_vector` at `crates/binary-jolt-verifier/src/bitz/piop/sampler.rs:102`) -/
theorem jointDrawCount_eq (version : BitzVersion) (admits : layout.Admits version)
    (hBound : layout.ResidualBounded) :
    (layout.toIntegerSystem hBound).jointDrawCount =
      version.jointDrawCount layout.frontClasses layout.logSlots := by
  simp only [IntegerSystem.jointDrawCount, toIntegerSystem, BitzVersion.jointDrawCount,
    ← equationCount_eq_frontEquations layout version admits]

/-- **The check draws the version's number of coefficients $\lambda$**, $3E$.
`crates/binary-jolt-verifier/src/bitz/piop/verify.rs::run` (`claim_count`) -/
theorem lambdaCount_eq (version : BitzVersion) (admits : layout.Admits version)
    (hBound : layout.ResidualBounded) :
    3 * (layout.toIntegerSystem hBound).equationCount = version.lambdaCount layout.frontClasses := by
  simp only [toIntegerSystem, BitzVersion.lambdaCount,
    ← equationCount_eq_frontEquations layout version admits]

/-! ### What the integer language means -/

/-- A placed coefficient samples the projected bit, or zero outside the bit vector. -/
private theorem sample_bit (slot bit : ℕ) (bits : Fin (2 ^ layout.logBits) → Bool) (c : ℤ) :
    (∑ p : Fin (2 ^ layout.logBits),
      (if layout.bitPosition slot bit = some p.val then c else 0) * (if bits p then 1 else 0)) =
      c * (if layout.projectBit bits slot bit then 1 else 0) := by
  unfold projectBit
  cases h : layout.bitPosition slot bit with
  | none => simp
  | some n =>
    by_cases hn : n < 2 ^ layout.logBits
    · rw [Finset.sum_eq_single (⟨n, hn⟩ : Fin (2 ^ layout.logBits))]
      · simp [hn]
      · intro p _ ne
        have neq : n ≠ p.val := fun e => ne (Fin.ext e.symm)
        simp [neq]
      · simp
    · have ne (p : Fin (2 ^ layout.logBits)) : n ≠ p.val := by omega
      simp [hn, ne]

/-- **A placed form is its class form on the slot's decoded views.** Take a used slot whose class
reads its forms on decoded bits. The slot's form of an equation side, evaluated on the bits,
equals the class form evaluated on the views decoded from the slot's projected bits.

The premise `decodes` is what turns bit coefficients back into views.
`crates/binary-jolt-verifier/src/bitz/piop/layout.rs::IntegerLayout` -/
theorem slotForm_eval_decodedViews {slot equation : ℕ} {cls : CatalogueClass}
    (hs : layout.slotClass slot = some cls) (decodes : cls.FormsDecode) {eqn : RankOneEquation}
    (he : cls.equations[equation]? = some eqn) (bits : Fin (2 ^ layout.logBits) → Bool)
    (side : FormSide) :
    (layout.slotForm equation side slot).eval bits =
      (eqn.side side).eval (cls.decodedViews (layout.projectBit bits slot)) := by
  rw [← decodes equation eqn side _ he]
  simp only [slotForm, hs, AffineForm.eval, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun t _ => sample_bit layout _ _ _ _)

/-- A block's class has at most $E$ equations. -/
private theorem length_le_equationCount {cls : CatalogueClass} (mem : cls ∈ layout.blocks) :
    cls.equations.length ≤ layout.equationCount :=
  le_trans (ListFacts.le_foldr_max
    (List.mem_map_of_mem (f := fun cls : CatalogueClass => cls.equations.length) mem))
    (le_max_right _ _)

/-- An unused equation slot or an unused record slot has a zero residual. -/
private theorem residual_zero_of_none (hBound : layout.ResidualBounded)
    (bits : Fin (2 ^ layout.logBits) → Bool) (equation : Fin layout.equationCount)
    (slot : Fin (2 ^ layout.logSlots))
    (h : ∀ cls, layout.slotClass slot = some cls → cls.equations[equation.val]? = none) :
    (layout.toIntegerSystem hBound).residual bits equation slot = 0 := by
  simp only [IntegerSystem.residual, toIntegerSystem]
  cases hs : layout.slotClass slot.val with
  | none => simp [slotForm, hs, AffineForm.eval]
  | some cls =>
    have hn := h cls hs
    simp [slotForm, hs, AffineForm.eval, CatalogueClass.formConstant_of_none hn,
      CatalogueClass.bitCoefficient_of_none hn]

/-- **The integer language is every used slot's class equations.** The equations hold on the
bits exactly when each used slot's class equations hold on its decoded bits. The premises say
that each slot's class is a block's class, and that each block's class reads its forms. -/
theorem integerEquationsHold_iff (hBound : layout.ResidualBounded) (slots : layout.SlotsInBlocks)
    (decodes : ∀ cls ∈ layout.blocks, cls.FormsDecode) (bits : Fin (2 ^ layout.logBits) → Bool) :
    IntegerEquationsHold (layout.toIntegerSystem hBound) bits ↔
      ∀ (slot : Fin (2 ^ layout.logSlots)) (cls : CatalogueClass),
        layout.slotClass slot = some cls →
        cls.EquationsHoldOn (cls.decodedViews (layout.projectBit bits slot)) := by
  constructor
  · intro holds slot cls hs eqn mem
    obtain ⟨e, he⟩ := List.mem_iff_getElem?.mp mem
    have lt : e < layout.equationCount :=
      (List.getElem?_eq_some_iff.mp he).choose.trans_le
        (length_le_equationCount layout (slots slot cls hs))
    have h : (layout.slotForm e .left slot).eval bits * (layout.slotForm e .right slot).eval bits -
        (layout.slotForm e .output slot).eval bits = 0 := holds ⟨e, lt⟩ slot
    rw [sub_eq_zero] at h
    rw [slotForm_eval_decodedViews layout hs (decodes cls (slots slot cls hs)) he,
      slotForm_eval_decodedViews layout hs (decodes cls (slots slot cls hs)) he,
      slotForm_eval_decodedViews layout hs (decodes cls (slots slot cls hs)) he] at h
    exact h
  · intro checks e slot
    cases hs : layout.slotClass slot.val with
    | none => exact residual_zero_of_none layout hBound bits e slot fun cls h => by simp_all
    | some cls =>
      cases he : cls.equations[e.val]? with
      | none =>
        exact residual_zero_of_none layout hBound bits e slot fun cls' h' => by simp_all
      | some eqn =>
        show (layout.slotForm e .left slot).eval bits * (layout.slotForm e .right slot).eval bits -
          (layout.slotForm e .output slot).eval bits = 0
        rw [sub_eq_zero, slotForm_eval_decodedViews layout hs (decodes cls (slots slot cls hs)) he,
          slotForm_eval_decodedViews layout hs (decodes cls (slots slot cls hs)) he,
          slotForm_eval_decodedViews layout hs (decodes cls (slots slot cls hs)) he]
        exact checks slot cls hs eqn (List.mem_of_getElem? he)

/-! ### Soundness and completeness -/

/-- **Soundness of the check over catalogue classes.** If the equations of the class layout fail
over $\mathbb{Z}$, the verifier accepts a true bit query only if some challenge is bad. The
error of each challenge is `bitzFrontRoundError`. Its inputs are the version's dimensions:
`jointCharge_eq_jointDrawDegree`, `logBound_eq_frontDefectBits`, `lambdaCount_eq`. With
`integerEquationsHold_iff`, acceptance means every used slot's class equations hold.

The premise `admits` is Rust's version check. A fixed prime must exceed $2^D$ for the version's
defect bound $D$, as in `BitzFrontRoundByRoundSound`.
`crates/binary-jolt-verifier/src/bitz/front.rs::verify_arithmetic_stream`,
`crates/binary-jolt-verifier/src/bitz/piop/verify.rs::run` -/
theorem classFront_round_by_round_sound (version : BitzVersion) (admits : layout.Admits version)
    (hBound : layout.ResidualBounded) (source : PrimeSource)
    (hFixed : ∀ prime hPrime hLarge hFits, source = .fixed prime hPrime hLarge hFits →
      2 ^ version.frontDefectBits layout.frontClasses ≤ prime) :
    (Choreo.oracleVerifier (bitzFront (layout.toIntegerSystem hBound) source)).rbrSoundness
      (integerLanguage (layout.toIntegerSystem hBound))
      (bitQueryLanguage (layout.toIntegerSystem hBound))
      (bitzFrontRoundError source (layout.toIntegerSystem hBound)) := by
  apply bitzFront_round_by_round_sound
  intro prime hPrime hLarge hFits hSource
  show 2 ^ layout.logBound ≤ prime
  rw [logBound_eq_frontDefectBits layout version admits]
  exact hFixed prime hPrime hLarge hFits hSource

/-- **Completeness of the check over catalogue classes.** Take bits on which every used slot's
class equations hold on its decoded bits. The equations of the layout then hold, and the honest
run is accepted with a true bit query except with the sampler's abort probability. For an
Xbigint slot whose projected bits are an encoded or padding record's logical bits,
`ClassLayout.equationsHoldOn_projectBit_encode` and `ClassLayout.equationsHoldOn_projectBit_dummy`
give the premise `honest`. The other premises are those of `integerEquationsHold_iff`.
`crates/binary-jolt-verifier/src/bitz/front.rs::verify_arithmetic_stream` -/
theorem classFront_complete (hBound : layout.ResidualBounded) (slots : layout.SlotsInBlocks)
    (decodes : ∀ cls ∈ layout.blocks, cls.FormsDecode) (source : PrimeSource)
    (bits : Fin (2 ^ layout.logBits) → Bool)
    (honest : ∀ (slot : Fin (2 ^ layout.logSlots)) (cls : CatalogueClass),
      layout.slotClass slot = some cls →
      cls.EquationsHoldOn (cls.decodedViews (layout.projectBit bits slot))) :
    ((), bits) ∈ integerLanguage (layout.toIntegerSystem hBound) ∧
      (Choreo.oracleReduction (bitzFront (layout.toIntegerSystem hBound) source)).completeness
        (.ofStateless ⟨Choreo.uniformDraw
          (bitzFrontProtocolSpec source (layout.toIntegerSystem hBound))⟩)
        {input | input.1 ∈ integerLanguage (layout.toIntegerSystem hBound)}
        {output | output.1 ∈ bitQueryLanguage (layout.toIntegerSystem hBound)}
        (primeAbortProbability source) :=
  ⟨(integerEquationsHold_iff layout hBound slots decodes bits).mpr honest,
    bitzFront_complete _ source⟩

end ClassLayout

/-- **The error at the default version is today's**: the M instance's error reads the M layout's
own $E$ and $D$. -/
theorem classFrontError_default (layout : MLayout) (source : PrimeSource) :
    classFrontError .default layout.toClassLayout.frontClasses layout.logSlots layout.logBits
        source =
      primeShare source layout.logBound +
        ((layout.logSlots + (if 1 < layout.equationCount then 1 else 0) + 2 * layout.logSlots +
          1 + 2 * layout.logBits : ℕ) : ℝ≥0∞) * wideDrawAtom source.primeLow := by
  have admits : layout.toClassLayout.Admits .default := fun _ cls mem => by
    simp only [MLayout.toClassLayout, List.mem_map] at mem
    obtain ⟨_, _, rfl⟩ := mem
    rfl
  have hE := (layout.toClassLayout.equationCount_eq_frontEquations .default admits).symm
  have hD := (layout.toClassLayout.logBound_eq_frontDefectBits .default admits).symm
  rw [Records.MLayout.toClassLayout_equationCount] at hE
  rw [Records.MLayout.toClassLayout_logBound] at hD
  simp only [classFrontError, BitzVersion.jointDrawDegree, BitzVersion.drawsEta, hE, hD,
    decide_eq_true_eq]

end BinaryJoltQed.Piop.Integer
