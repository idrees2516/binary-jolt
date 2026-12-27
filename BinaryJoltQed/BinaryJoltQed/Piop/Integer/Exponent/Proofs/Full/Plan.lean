import BinaryJoltQed.Piop.Integer.Exponent.Proofs.Full.Joint
import BinaryJoltQed.Piop.Integer.Exponent.Proofs.Full.MLeaves
import BinaryJoltQed.Piop.Integer.Proofs.Bigint.XbigintClaims

/-!
# The whole front at Rust's Xbigint layout of a plan

The joint front takes three premises about the Xbigint layout: it covers its region, it does not
meet the M region, and the bits outside both are public padding. Its end claim takes a fourth:
each bound piece carries the compiled weights of its class. At Rust's layout of the plan
(`planXbigintLayout`), on the places of the live Xbigint record bits (`planXbigintRegion`), the
first and the fourth hold (`planXbigintLayout_covers`, `planXbigintLayout_binds`), and the
second holds when the M leaves sit at the plan's M slots. The third holds with the plan's padding
(`planPadding`) when the base's bits are the plan's vector of fitting live records and the M
region covers the plan's M slots (`SplitBase.padded_planPadding`). The M leaves of the plan
(`planMLeaves`) sit at its M slots and cover them.

Rust admits a plan with Xbigint classes and no M class: `plan_bigint_records` and
`IntegerLayout::from_bigint_plan` reject only a plan with no class at all
(`crates/binary-jolt-verifier/src/bitz/piop/layout.rs:436`), and `original_sizes` then compiles
the Xbigint classes alone. The M-only layout of such a plan is not admitted, so the M group of a
plan is that of its M leaves when some M capacity is positive and empty otherwise (`planMPart`).
This file states the front and its end claim at that group with the four premises removed. The
premise that the base's bits are the plan's vector (`SplitBase.AtPlan`) remains, since the base
is abstract; `PlanBase.lean` proves it for the base of a supplied record projection
(`planBase_atPlan`). The prime source conditions also remain: completeness needs the schedule to
admit the source (`schedule.AdmitsSource source`) and holds up to
`primeAbortProbability source`, and soundness with a fixed prime needs the prime at least
`2 ^ logBound`.

## Main definitions

* `JointMLeaves.AtPlanMSlots`: the M leaves sit at the plan's M slots.
* `planXbigintSources`: the sources of a plan with no M class.
* `planMPart`, `planMRegion`: the M classes of a plan and their region, empty with no M class.
* `planJointSources`: the joint sources at the plan's M classes and Xbigint layout.

## Main statements

* `JointMLeaves.disjoint_planXbigintRegion`: the M region and the Xbigint region are disjoint.
* `SplitBase.coversPlanMSlots_empty`: with no M capacity the empty region covers the M slots.
* `planXbigintFront_complete`, `planXbigintFront_round_by_round_sound`: the whole front at a
  plan with no M class.
* `planFullBitzFront_complete`: completeness of the whole front at any plan.
* `planFullBitzFront_round_by_round_sound`: its round-by-round soundness.
* `XbigintLayout.planClaims_of_endpoints`: true endpoints of the compiled pieces give the
  exponent claims of the plan's Xbigint front.
-/

namespace BinaryJoltQed.Piop.Integer

open Interactive

namespace JointMLeaves

variable {base : SplitBase} (m : JointMLeaves base) (capacities counts : CatalogueClass → ℕ)
  (widenMask : ℕ)

/-- **The M leaves sit at the plan's M slots**: every position that the M leaves place is, in the
joint logical vector, the place of a logical bit of a slot that the plan gives an M class.
The M leaves of a plan sit there (`planMLeaves_atPlanMSlots`). In Rust the M blocks
and the Xbigint blocks are blocks of one layout and share its logical vector.
`crates/binary-jolt-verifier/src/bitz/piop/layout.rs:426` (`IntegerLayout::from_bigint_plan`) -/
def AtPlanMSlots : Prop :=
  ∀ index ∈ m.region, ∃ slot < 2 ^ (planLayout capacities widenMask).logSlots, ∃ op bit,
    (planLayout capacities widenMask).slotClass slot = some (.m op) ∧
      (planLayout capacities widenMask).bitPosition slot bit = some index.val

variable {m capacities widenMask} in
/-- **The M region and the plan's Xbigint region are disjoint** when the M leaves sit at the
plan's M slots: a place of a live Xbigint record bit lies in a slot of an Xbigint span, and the
plan places bits of distinct slots apart. -/
theorem disjoint_planXbigintRegion (atPlan : m.AtPlanMSlots capacities widenMask) :
    Disjoint m.region (planXbigintRegion capacities counts widenMask base.system.logBits) := by
  refine Finset.disjoint_left.2 fun index hm hx => ?_
  obtain ⟨slot, hslot, op, bit, hclass, hpos⟩ := atPlan index hm
  obtain ⟨call, -, record, -, xbit, -, hx⟩ := (Finset.mem_filter.1 hx).2
  obtain ⟨flavour, -, span, hspan, hcls, -, hhi, hp⟩ := planXbigintPosition_eq_some hx
  obtain ⟨rfl, -⟩ := (planLayout_placesBitsApart capacities widenMask).apart hslot
    (slot_lt_of_span hspan hhi) hpos hp
  have holds : span.holds (span.slotBase + (record - span.firstRank)) = true :=
    decide_eq_true ⟨Nat.le_add_right _ _, by omega⟩
  have found : (planLayout capacities widenMask).slotClass
      (span.slotBase + (record - span.firstRank)) = some span.cls := by
    simp only [planLayout, classSpans_find_eq hspan holds, Option.map_some]
  rw [hclass, hcls] at found
  cases found

end JointMLeaves

/-- **A slot that a plan gives an M class has a positive capacity**: the slot lies in a span of
that class, whose ranks are below the class's capacity. -/
theorem capacity_ne_zero_of_slotClass {capacities : CatalogueClass → ℕ} {widenMask slot : ℕ}
    {op : Records.MOpcode} (hc : (planLayout capacities widenMask).slotClass slot = some (.m op)) :
    capacities (.m op) ≠ 0 := by
  obtain ⟨span, hfind, hcls⟩ := Option.map_eq_some_iff.1 hc
  have lt := rank_lt_of_mem_classSpans (List.mem_of_find?_eq_some hfind) (rank := span.firstRank)
    (Nat.lt_add_of_pos_right (Nat.two_pow_pos _))
  rw [hcls] at lt
  exact Nat.ne_zero_of_lt lt

/-- **A plan with no M capacity has no M slot**, so the empty region holds its M slots. -/
theorem SplitBase.coversPlanMSlots_empty (base : SplitBase) {capacities : CatalogueClass → ℕ}
    {widenMask : ℕ} (absent : ∀ op, capacities (.m op) = 0) :
    base.CoversPlanMSlots ∅ capacities widenMask :=
  fun _ _ op hc => absurd (absent op) (capacity_ne_zero_of_slotClass hc)

/-- **No class**: the group of a layout with no M class. -/
def SplitPart.empty (base : SplitBase) : SplitPart base where
  classCount := 0
  constant _ := 0
  honestSplit _ _ := Fin.elim0

/-- The empty group's region identity holds on the empty region. -/
theorem SplitPart.empty_regionEq (base : SplitBase) (entry : base.Entries)
    (values : (SplitPart.empty base).Values) :
    (SplitPart.empty base).RegionEq entry values ∅ := by
  intro _ _
  change ∑ index : Fin 0, _ = (∑ position ∈ (∅ : Finset base.Index), _) + 0
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  exact Finset.sum_empty

/-! ### A plan with no M class -/

section NoM

variable (base : SplitBase) (capacities counts : CatalogueClass → ℕ) (widenMask : ℕ)

/-- **The sources of a plan with no M class**: Rust's Xbigint layout of the plan on the places of
the live records' logical bits, with the plan's padding. With every M capacity zero, Rust's
layout has no M block and `original_sizes` compiles the Xbigint classes alone.
`crates/binary-jolt-verifier/src/bitz/leaves/compile/sizes.rs:16-84` (`original_sizes`) -/
noncomputable abbrev planXbigintSources : SplitSources :=
  (planXbigintLayout capacities counts widenMask base.system.logBits).toSplitSources
    (planXbigintRegion capacities counts widenMask base.system.logBits)
    (planPadding capacities widenMask base.system.logBits)

variable {base capacities counts widenMask} (h : base.AtPlan capacities counts widenMask)
  (absent : ∀ op, capacities (.m op) = 0)
include h absent

/-- **The split identity at a plan with no M class**: the Xbigint classes cover their region, and
with no M slot every other logical bit is the plan's padding. -/
theorem planXbigintSources_splitSumEq :
    (planXbigintSources base capacities counts widenMask).SplitSumEq := by
  have padded := SplitBase.padded_planPadding h (base.coversPlanMSlots_empty absent)
  rw [Finset.empty_union] at padded
  exact (planXbigintLayout capacities counts widenMask base.system.logBits).splitSumEq
    (planXbigintLayout_covers capacities counts widenMask base.system.logBits) padded

/-- **Completeness of the whole front at a plan with no M class**, with Rust's prime source. The
classes are the Xbigint classes that `original_sizes` compiles for the plan's capacities, read on
the live records `counts`. If the carried claims and the integer equations hold and the schedule
admits every prime of the source, the honest run succeeds with true pending claims except with
the sampler's abort probability. The premises are `h` (`SplitBase.AtPlan`, a premise here
since the base is abstract; `planBase_atPlan` proves it for the base of a supplied projection),
`absent` (every M capacity is zero), and the source admission `hadm`
(`schedule.AdmitsSource source`). Completeness holds up to `primeAbortProbability source`,
which is zero for a fixed prime; a sampled source can abort.
`crates/binary-jolt-verifier/src/bitz/front.rs::verify_arithmetic` -/
theorem planXbigintFront_complete (schedule : ExponentSchedule base.system.logBits)
    (context : FullFrontContext (planXbigintSources base capacities counts widenMask))
    (source : PrimeSource) (hadm : schedule.AdmitsSource source) :
    (Choreo.oracleReduction (fullBitzFront (planXbigintSources base capacities counts widenMask)
        schedule context source)).completeness
      (.ofStateless ⟨Choreo.uniformDraw (fullBitzFrontProtocolSpec source base.system schedule
        (planXbigintSources base capacities counts widenMask))⟩)
      {input | input.1 ∈ FullFrontContext.inputLanguage _ context}
      {output | output.1 ∈ FullFrontContext.outputLanguage _ schedule context}
      (primeAbortProbability source) :=
  splitFullBitzFront_complete _ (planXbigintSources_splitSumEq h absent) schedule context source
    hadm

/-- **Round-by-round soundness of the whole front at a plan with no M class**, with Rust's prime
source and the errors of `fullBitzFrontRoundError`. If a carried claim or an integer equation
fails, acceptance with true pending claims on the Xbigint classes requires a bad challenge. The
premises are `h` and `absent`, as in `planXbigintFront_complete`, and in place of `hadm` the
fixed-prime size condition `hlarge`: a fixed prime $q$ satisfies $2^D \le q$ for the system's
bound $D$ = `logBound`.
`crates/binary-jolt-verifier/src/bitz/front.rs::verify_arithmetic` -/
theorem planXbigintFront_round_by_round_sound (schedule : ExponentSchedule base.system.logBits)
    (context : FullFrontContext (planXbigintSources base capacities counts widenMask))
    (source : PrimeSource)
    (hlarge : ∀ prime hPrime hLarge hFits, source = .fixed prime hPrime hLarge hFits →
      2 ^ base.system.logBound ≤ prime) :
    (Choreo.oracleVerifier (fullBitzFront (planXbigintSources base capacities counts widenMask)
        schedule context source)).rbrSoundness
      (FullFrontContext.inputLanguage _ context)
      (FullFrontContext.outputLanguage _ schedule context)
      (fullBitzFrontRoundError source base.system schedule
        (planXbigintSources base capacities counts widenMask)) :=
  splitFullBitzFront_round_by_round_sound _ (planXbigintSources_splitSumEq h absent) schedule
    context source hlarge

end NoM

/-! ### Every plan -/

variable {base : SplitBase} {capacities counts : CatalogueClass → ℕ} {widenMask : ℕ}
  (h : base.AtPlan capacities counts widenMask) (fits : ∀ op, capacities (.m op) < 2 ^ 32)
  {logRows : ℕ} (view : base.bundle.Data ≃ ConfiguredBits logRows)

open Classical in
/-- **The M classes of a plan**: those of the plan's M leaves (`planMLeaves`) when some M
capacity is positive, and no class otherwise. -/
noncomputable def planMPart : SplitPart base :=
  if present : ∃ op, capacities (.m op) ≠ 0 then (planMLeaves h fits present view).part
  else SplitPart.empty base

open Classical in
/-- **The M region of a plan**: the region of the plan's M leaves when some M capacity is
positive, and empty otherwise. -/
noncomputable def planMRegion : Finset base.Index :=
  if present : ∃ op, capacities (.m op) ≠ 0 then (planMLeaves h fits present view).region else ∅

/-- **The joint sources of a plan**: the plan's M classes (`planMPart`) on their region, and
Rust's Xbigint layout of the plan on the places of the live records' logical bits, with the
plan's padding. With no M capacity the M group is empty and these are the Xbigint sources.
`crates/binary-jolt-verifier/src/bitz/leaves/compile/sizes.rs:16-84` (`original_sizes`) -/
noncomputable abbrev planJointSources : SplitSources :=
  (planXbigintLayout capacities counts widenMask base.system.logBits).jointSources
    (planMPart h fits view)
    (planMRegion h fits view ∪ planXbigintRegion capacities counts widenMask base.system.logBits)
    (planPadding capacities widenMask base.system.logBits)

/-- **The split identity of the joint sources of a plan**, with or without M classes. -/
theorem planJointSources_splitSumEq : (planJointSources h fits view).SplitSumEq := by
  refine (planXbigintLayout capacities counts widenMask base.system.logBits).joint_splitSumEq ?_
    ?_ (planXbigintLayout_covers capacities counts widenMask base.system.logBits)
    (SplitBase.padded_planPadding h ?_)
  · by_cases present : ∃ op, capacities (.m op) ≠ 0
    · rw [planMRegion, dite_eq_left present]
      exact JointMLeaves.disjoint_planXbigintRegion counts
        (planMLeaves_atPlanMSlots h fits present view)
    · rw [planMRegion, dite_eq_right present]
      exact Finset.disjoint_empty_left _
  · by_cases present : ∃ op, capacities (.m op) ≠ 0
    · rw [planMPart, planMRegion, dite_eq_left present, dite_eq_left present]
      exact (planMLeaves h fits present view).regionEq_bits
    · rw [planMPart, planMRegion, dite_eq_right present, dite_eq_right present]
      exact SplitPart.empty_regionEq base _ _
  · by_cases present : ∃ op, capacities (.m op) ≠ 0
    · rw [planMRegion, dite_eq_left present]
      exact planMLeaves_coversPlanMSlots h fits present view
    · rw [planMRegion, dite_eq_right present]
      exact base.coversPlanMSlots_empty fun op => not_not.1 fun hne => present ⟨op, hne⟩

/-- **Completeness of the whole front at Rust's layout of a plan**, with Rust's prime source,
with or without M classes. The M classes are those of the plan (`planMPart`), none when every M
capacity is zero. The Xbigint classes are those that `original_sizes` compiles for the plan's
capacities `capacities`, read on the live records `counts`, and their region is the places of
the live records' logical bits. If the carried claims and the integer equations of the joint
layout hold and the schedule admits every prime of the source, the honest run succeeds with true
pending claims except with the sampler's abort probability.

The premises are facts about the plan and the base:
* `h`: the base's bits are the plan's vector of fitting live records (`SplitBase.AtPlan`, a
  premise since the base is abstract; `planBase_atPlan` proves it for the base of a supplied
  record projection, and connecting that projection to the add-on's fields and to Rust's
  sources is not done);
* `fits`: every M capacity fits in 32 bits, so the plan's M-only layout is placed
  (`MLayout.Placed`; it need not be admitted) when some M capacity is positive;
* `view`: the base's committed data are the configured tables of the M-only layout's rows;
* `hadm`: the schedule admits every prime of the source (`schedule.AdmitsSource source`).

Completeness holds up to `primeAbortProbability source`, which is zero for a fixed prime; a
sampled source can abort.
`crates/binary-jolt-verifier/src/bitz/front.rs::verify_arithmetic`,
`crates/binary-jolt-verifier/src/bitz/leaves/compile/sizes.rs:16-84` (`original_sizes`) -/
theorem planFullBitzFront_complete (schedule : ExponentSchedule base.system.logBits)
    (context : FullFrontContext (planJointSources h fits view))
    (source : PrimeSource) (hadm : schedule.AdmitsSource source) :
    (Choreo.oracleReduction
        (fullBitzFront (planJointSources h fits view) schedule context source)).completeness
      (.ofStateless ⟨Choreo.uniformDraw
        (fullBitzFrontProtocolSpec source base.system schedule (planJointSources h fits view))⟩)
      {input | input.1 ∈ FullFrontContext.inputLanguage _ context}
      {output | output.1 ∈ FullFrontContext.outputLanguage _ schedule context}
      (primeAbortProbability source) :=
  splitFullBitzFront_complete _ (planJointSources_splitSumEq h fits view) schedule context source
    hadm

/-- **Round-by-round soundness of the whole front at Rust's layout of a plan**, with or without
M classes, with Rust's prime source and the errors of `fullBitzFrontRoundError` at the joint
sources. If a carried claim or an integer equation of the joint layout fails, acceptance with
true pending claims on the M and Xbigint classes requires a bad challenge.

The premises are `h`, a fact about the base, and `fits` and `view`, which define the M leaves of
the plan, as in `planFullBitzFront_complete`, and in place of `hadm` the fixed-prime size
condition `hlarge`: a fixed prime $q$ satisfies $2^D \le q$ for the system's bound $D$ =
`logBound`.
`crates/binary-jolt-verifier/src/bitz/front.rs::verify_arithmetic` -/
theorem planFullBitzFront_round_by_round_sound (schedule : ExponentSchedule base.system.logBits)
    (context : FullFrontContext (planJointSources h fits view))
    (source : PrimeSource)
    (hlarge : ∀ prime hPrime hLarge hFits, source = .fixed prime hPrime hLarge hFits →
      2 ^ base.system.logBound ≤ prime) :
    (Choreo.oracleVerifier
        (fullBitzFront (planJointSources h fits view) schedule context source)).rbrSoundness
      (FullFrontContext.inputLanguage _ context)
      (FullFrontContext.outputLanguage _ schedule context)
      (fullBitzFrontRoundError source base.system schedule (planJointSources h fits view)) :=
  splitFullBitzFront_round_by_round_sound _ (planJointSources_splitSumEq h fits view) schedule
    context source hlarge


namespace XbigintLayout

variable {base : SplitBase} (capacities counts : CatalogueClass → ℕ) (widenMask : ℕ)
  {region : Finset base.Index} {pad : base.Index → Bool}

/-- **True endpoints of the compiled pieces give the exponent claims of the plan's Xbigint
front.** At Rust's layout of the plan, bind the value of class `i` to the piece that the
compiler builds for it (`XbigintLayout.compiledPiece`, with the RAM chunks' word offsets). Let
the records' logical bits `bits` have the layout's live counts and sit at their places. If every
piece's endpoint holds on `bits` and every auxiliary claim holds on the committed payload, the
claims are in `exponentClaimsLanguage`. This is `claims_of_endpoints` with its `bound` premise
discharged by `planXbigintLayout_binds`.
`crates/binary-jolt-verifier/src/bitz/leaves/compile.rs:645-687` (`bigint_original`),
`crates/binary-jolt-verifier/src/bitz/leaves.rs:270-354` (`normalize_endpoints`) -/
theorem planClaims_of_endpoints {schedule : ExponentSchedule base.system.logBits}
    {claims : ExponentClaims ((planXbigintLayout capacities counts widenMask
      base.system.logBits).toSplitSources region pad) schedule}
    {output : (exponentOracles ((planXbigintLayout capacities counts widenMask
      base.system.logBits).toSplitSources region pad) schedule).Data}
    (bits : XbigintClassBits)
    (hcount : bits.count = (planXbigintLayout capacities counts widenMask
      base.system.logBits).count)
    (placed : ∀ ordinal record bit index,
      planXbigintPosition capacities widenMask base.system.logBits ordinal record bit =
        some index →
      base.bitsOf (configuredData ((planXbigintLayout capacities counts widenMask
        base.system.logBits).toSplitSources region pad) schedule schedule.hasAuxiliary output)
        index = bits.bit ordinal record bit)
    (endpoints : ∀ i endpoint,
      ((planXbigintLayout capacities counts widenMask base.system.logBits).compiledPiece
        claims.weight (planChunkOffsets widenMask) (claims.original i)
        ((planXbigintLayout capacities counts widenMask base.system.logBits).classes.get i)
        ).endpoint? = some endpoint → endpoint.Holds bits)
    (deferred : ∀ level, (claims.auxiliary level).Holds
      (auxiliaryData ((planXbigintLayout capacities counts widenMask
        base.system.logBits).toSplitSources region pad) schedule schedule.hasAuxiliary output)) :
    (claims, output) ∈ exponentClaimsLanguage ((planXbigintLayout capacities counts widenMask
      base.system.logBits).toSplitSources region pad) schedule :=
  XbigintLayout.claims_of_endpoints _ bits hcount placed _
    (fun i => planXbigintLayout_binds capacities counts widenMask base.system.logBits
      claims.weight _ (claims.original i)) endpoints deferred

end XbigintLayout

end BinaryJoltQed.Piop.Integer
