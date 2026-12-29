import BinaryJoltQed.Piop.Integer.Exponent.Proofs.Full.SourceClaims

/-!
# The joint front at a plan's base, with the M classes read from the given M records

The joint front of a plan reads the M classes through M leaves. Leaves that read the M records
of `SplitBase.AtPlan.live`, some records whose plan vector is the base's bits, would not do: the
plan vector fixes only the logical bits of each record, while an M class value is a weighted sum
of one source of the record (a word, a flag, or a part decoded from the advice word and the
position), so those class values would be about a record that nothing ties to the M records
Rust opens. This file builds the M leaves at the base of a plan from the record
projection itself: the M record of opcode `op` at rank `i` is `read table (.m op) i`, with no
choice. At the place of each M logical bit the base's bit is that record's logical bit
(`planBase_bitsOf_mPlace`), so these leaves meet the same split identity, and the whole front
holds at the joint sources they give (`planReadSources`).

At the base whose Xbigint records are read from their source words (`planSourceRead`), true
Xbigint endpoints on the source words, true M leaf claims on `mRead`, and true auxiliary claims
give the pending claims of that front (`planSourceJoint_claims_of_endpoints`), which is the claim
part of the front's output language (`planSourceJoint_output_of_endpoints`).

What this file does not show. The M leaf claims are a premise of
`planSourceJoint_claims_of_endpoints`: they are the M half of its conclusion, in the form the
M-only reductions prove, so the content of that theorem is the Xbigint half. Rust checks the M
leaves in steps this file does not model: the decoder pieces go through the sparse prologue
(`crates/binary-jolt-verifier/src/bitz/leaves.rs::BoundLeaves::normalize`, which calls
`split_decoder`), and the native gathers and the advice opening take the endpoints of
`crates/binary-jolt-verifier/src/bitz/leaves.rs:272-363` (`normalize_endpoints`). The M classes
here are the classes of the M-only layout built with the plan's widen mask, which are those of
`jointMClasses` (`planReadMSources_classes_eq_jointMClasses`), the Lean transcription of Rust's
loop over the joint layout
(`crates/binary-jolt-verifier/src/bitz/leaves/compile/sizes.rs:27-64`, `original_sizes`). The
transcription is a definition: its agreement with the Rust code is by reading, not by proof.
Their weights are those the leaf compiler gives on the M-only layout under the joint weight read
through the place of each position; that these are the weights Rust gives on the joint layout
is not proved.
Nor is it shown that `mRead` and the source words are what Rust opens. The Xbigint RAM endpoints
are those of the gathers of
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs:338-359` (`RegisteredBigint::register`).

## Main definitions

* `planReadMLeaves`: the M leaves of a plan's base, read from the record projection.
* `planReadSources`: the joint sources of the plan's base with those M leaves.
* `planReadMPiece`, `planReadXbigintPiece`: the piece the verifier binds to each class.

## Main statements

* `planBase_bitsOf_mPlace`: the base's bit at the place of an M bit is the M record's bit.
* `planReadFront_complete`, `planReadFront_round_by_round_sound`: the whole front at those
  sources. The M capacity bound `fits` is the one layout premise. Completeness also needs the
  schedule to admit the prime source (`schedule.AdmitsSource source`) and holds up to
  `primeAbortProbability source`; soundness with a fixed prime needs the prime at least
  `2 ^ logBound` (`hlarge`).
* `planSourceJoint_claims_of_endpoints`: true endpoints give the pending claims.
* `planSourceJoint_output_of_endpoints`: with the carried claims, the front's output language.
-/

namespace BinaryJoltQed.Piop.Integer

open Interactive
open Ext.Bigint (Call)

variable (capacities counts : CatalogueClass → ℕ) (widenMask : ℕ) {logRows : ℕ}
  (read : ConfiguredBits logRows → (cls : CatalogueClass) → ℕ → cls.Record)
  (fits : ∀ op, capacities (.m op) < 2 ^ 32)

include fits in
/-- **The M sources of a plan's base**: the plan's M-only layout with the plan's widen mask,
placed when some M capacity is positive and every M capacity fits in 32 bits, with the M record
of opcode `op` at rank `i` the record `read table (.m op) i` of the projection. -/
def planReadMSources (present : ∃ op, capacities (.m op) ≠ 0) : LeafSources where
  layout := planMLayout capacities counts widenMask
  placed := planMLayout_placed counts widenMask fits present
  bounded := (planMLayout_placed counts widenMask fits present).residualBounded
  logRows := logRows
  records table op rank := read table (.m op) rank

include fits in
/-- **The base's bit at the place of an M bit is the M record's bit.** Take a position of the
plan's M-only layout matched to its joint place. The base's bit at the joint place is the bit of
the M-only layout's vector of the records `read table (.m op) i` at that position: the base
holds the plan vector of those same records, and the two layouts place each logical bit of each
rank. -/
theorem planBase_bitsOf_mPlace (present : ∃ op, capacities (.m op) ≠ 0)
    (table : ConfiguredBits logRows) {index : ℕ}
    (hmatch : RankPositionsMatch capacities widenMask index (planMPlace capacities widenMask index))
    (hlt : index < 2 ^ (planMLayout capacities counts widenMask).logBits) :
    (planBase capacities counts widenMask logRows read).bitsOf table
        (planMPlaceIndex (planBase_atPlan capacities counts widenMask logRows read) index) =
      (planMLayout capacities counts widenMask).logicalVector
        (fun op rank => read table (.m op) rank) ⟨index, hlt⟩ := by
  obtain ⟨cls, rank, bit, hmpos, hjpos⟩ := hmatch
  obtain ⟨mslot, hmslot, hmb⟩ := Option.bind_eq_some_iff.1 hmpos
  obtain ⟨jslot, hjslot, hjb⟩ := Option.bind_eq_some_iff.1 hjpos
  obtain ⟨mspan, hmspan, rfl, hmholds, hmrank, hmlt, -⟩ := planRankSlot_spec widenMask hmslot
  obtain ⟨jspan, hjspan, hjcls, hjholds, hjrank, hjlt, hjc⟩ :=
    planRankSlot_spec widenMask hjslot
  obtain ⟨op, hop⟩ := exists_m_of_mem_classSpans hmspan
  have placed := planMLayout_placed counts widenMask fits present
  have hrec := planMLayout_slotRecord placed hmspan hop hmholds
  rw [← hmrank] at hrec
  rw [← planMLayout_toClassLayout capacities counts widenMask] at hmlt hmb
  have hm := placed.logicalVector_eq_slotBit (fun op rank => read table (.m op) rank) hmlt
    (position := ⟨index, hlt⟩) hmb
  simp only [Records.MLayout.slotBit, hrec] at hm
  rw [hm]
  refine (show _ = (planLayout capacities widenMask).logicalVector
    (planRecords capacities counts fun cls rank => cls.cutToWidths (read table cls rank))
    ⟨planMPlace capacities widenMask index, planMPlace_lt _ _ _⟩ from rfl).trans ?_
  rw [ClassLayout.logicalVector_eq_recordBit (planLayout_placesBitsApart _ _) _
    hjlt hjc hjb, hop]
  obtain ⟨lo, hi⟩ := of_decide_eq_true hjholds
  have cap := rank_lt_of_mem_classSpans hjspan (rank := rank) (by omega)
  rw [hjcls, hop] at cap
  simp only [planRecords, classSpans_find_eq hjspan hjholds, ← hjrank,
    CatalogueClass.recordAtRank, CatalogueClass.padding, CatalogueClass.recordBit,
    CatalogueClass.cutToWidths, Records.recordAt, planMLayout_counts, planMCounts, lt_min_iff,
    cap, and_true]
  rfl

include fits in
/-- **The M leaves of a plan's base, read from the record projection.** The M layout is the
plan's M-only layout, its M record of opcode `op` at rank `i` is `read table (.m op) i`, and a
position goes to the joint position of the same logical bit of the same class rank, as in
`planMLeaves`. Unlike `planMLeaves` at `planBase_atPlan`, no record here is picked by choice.
`crates/binary-jolt-verifier/src/bitz/leaves/compile/sizes.rs:16-64` (`original_sizes`) -/
noncomputable def planReadMLeaves (present : ∃ op, capacities (.m op) ≠ 0) :
    JointMLeaves (planBase capacities counts widenMask logRows read) where
  sources := planReadMSources capacities counts widenMask read fits present
  place index :=
    planMPlaceIndex (planBase_atPlan capacities counts widenMask logRows read) index.val
  injOn := (planMLeaves (planBase_atPlan capacities counts widenMask logRows read) fits present
    (Equiv.refl (ConfiguredBits logRows))).injOn
  data table := table
  bits joint index hp := planBase_bitsOf_mPlace capacities counts widenMask read fits present joint
    (planMSources_placed_match (planBase_atPlan capacities counts widenMask logRows read) fits
      present (Equiv.refl (ConfiguredBits logRows)) hp) index.isLt

include fits in
open Classical in
/-- **The M classes of a plan's base**: those of `planReadMLeaves` when some M capacity is
positive, and no class otherwise. -/
noncomputable def planReadMPart : SplitPart (planBase capacities counts widenMask logRows read) :=
  if present : ∃ op, capacities (.m op) ≠ 0 then
    (planReadMLeaves capacities counts widenMask read fits present).part
  else SplitPart.empty _

/-- **The joint sources of a plan's base with the M classes read from the projection**: the M
classes of `planReadMPart` on the plan's M region, then Rust's Xbigint layout of the plan on the
places of the live records' logical bits, with the plan's padding.
`crates/binary-jolt-verifier/src/bitz/leaves/compile/sizes.rs:16-84` (`original_sizes`) -/
noncomputable abbrev planReadSources : SplitSources :=
  (planXbigintLayout capacities counts widenMask
      (planBase capacities counts widenMask logRows read).system.logBits).jointSources
    (planReadMPart capacities counts widenMask read fits)
    (planMRegion (planBase_atPlan capacities counts widenMask logRows read) fits
        (Equiv.refl (ConfiguredBits logRows)) ∪
      planXbigintRegion capacities counts widenMask
        (planBase capacities counts widenMask logRows read).system.logBits)
    (planPadding capacities widenMask
      (planBase capacities counts widenMask logRows read).system.logBits)

/-- With some M capacity positive, the M classes of the base are those of `planReadMLeaves`. -/
theorem planReadMPart_of_present (present : ∃ op, capacities (.m op) ≠ 0) :
    planReadMPart capacities counts widenMask read fits =
      (planReadMLeaves capacities counts widenMask read fits present).part := by
  unfold planReadMPart
  exact dite_eq_left present

/-- With every M capacity zero, the base has no M class. -/
theorem planReadMPart_of_absent (absent : ¬ ∃ op, capacities (.m op) ≠ 0) :
    planReadMPart capacities counts widenMask read fits = SplitPart.empty _ := by
  unfold planReadMPart
  exact dite_eq_right absent

/-- The plan's M region at the base, with some M capacity positive. -/
private theorem planMRegion_of_present (present : ∃ op, capacities (.m op) ≠ 0) :
    planMRegion (planBase_atPlan capacities counts widenMask logRows read) fits
        (Equiv.refl (ConfiguredBits logRows)) =
      (planMLeaves (planBase_atPlan capacities counts widenMask logRows read) fits present
        (Equiv.refl (ConfiguredBits logRows))).region :=
  dite_eq_left present

/-- The plan's M region at the base, with every M capacity zero. -/
private theorem planMRegion_of_absent (absent : ¬ ∃ op, capacities (.m op) ≠ 0) :
    planMRegion (planBase_atPlan capacities counts widenMask logRows read) fits
      (Equiv.refl (ConfiguredBits logRows)) = ∅ :=
  dite_eq_right absent

/-- **The split identity of the joint sources of a plan's base**, with or without M classes. -/
theorem planReadSources_splitSumEq :
    (planReadSources capacities counts widenMask read fits).SplitSumEq := by
  have h := planBase_atPlan capacities counts widenMask logRows read
  refine (planXbigintLayout capacities counts widenMask
    (planBase capacities counts widenMask logRows read).system.logBits).joint_splitSumEq ?_ ?_
    (planXbigintLayout_covers capacities counts widenMask _) (SplitBase.padded_planPadding h ?_)
  · by_cases present : ∃ op, capacities (.m op) ≠ 0
    · rw [planMRegion_of_present capacities counts widenMask read fits present]
      exact JointMLeaves.disjoint_planXbigintRegion counts
        (planMLeaves_atPlanMSlots h fits present (Equiv.refl (ConfiguredBits logRows)))
    · rw [planMRegion_of_absent capacities counts widenMask read fits present]
      exact Finset.disjoint_empty_left _
  · by_cases present : ∃ op, capacities (.m op) ≠ 0
    · rw [planMRegion_of_present capacities counts widenMask read fits present,
        planReadMPart_of_present capacities counts widenMask read fits present]
      exact (planReadMLeaves capacities counts widenMask read fits present).regionEq_bits
    · rw [planMRegion_of_absent capacities counts widenMask read fits present,
        planReadMPart_of_absent capacities counts widenMask read fits present]
      exact SplitPart.empty_regionEq _ _ _
  · by_cases present : ∃ op, capacities (.m op) ≠ 0
    · rw [planMRegion_of_present capacities counts widenMask read fits present]
      exact planMLeaves_coversPlanMSlots h fits present (Equiv.refl (ConfiguredBits logRows))
    · rw [planMRegion_of_absent capacities counts widenMask read fits present]
      exact SplitBase.coversPlanMSlots_empty _ fun op => not_not.1 fun hne => present ⟨op, hne⟩

/-- **Completeness of the whole front at a plan's base with the M classes read from the
projection**, with Rust's prime source. If the carried claims and the integer equations of the
joint layout hold and the schedule admits every prime of the source, the honest run succeeds
with true pending claims except with the sampler's abort probability.

The one layout premise, `fits`, says every M capacity is below $2^{32}$. Rust's admission
rejects any larger capacity (`crates/binary-jolt-verifier/src/bitz/plan/layout.rs:125-135`,
`Layout::record_entries`, `u32::try_from`). It does not restrict the prime source. The source
premise `hadm` (`schedule.AdmitsSource source`) asks that a fixed prime be admitted by the
schedule, or that a sampled interval end at most at $2^{128 - \max_k r_k}$. The error is the
sampler's abort probability, `primeAbortProbability source`: zero for a fixed prime, and possibly
positive for a sampled source, which can abort.
`crates/binary-jolt-verifier/src/bitz/front.rs::verify_arithmetic` -/
theorem planReadFront_complete
    (schedule : ExponentSchedule
      (planReadSources capacities counts widenMask read fits).system.logBits)
    (context : FullFrontContext (planReadSources capacities counts widenMask read fits))
    (source : PrimeSource) (hadm : schedule.AdmitsSource source) :
    (Choreo.oracleReduction
        (fullBitzFront (planReadSources capacities counts widenMask read fits) schedule context
          source)).completeness
      (.ofStateless ⟨Choreo.uniformDraw (fullBitzFrontProtocolSpec source
        (planReadSources capacities counts widenMask read fits).system schedule
        (planReadSources capacities counts widenMask read fits))⟩)
      {input | input.1 ∈ FullFrontContext.inputLanguage _ context}
      {output | output.1 ∈ FullFrontContext.outputLanguage _ schedule context}
      (primeAbortProbability source) :=
  splitFullBitzFront_complete _ (planReadSources_splitSumEq capacities counts widenMask read fits)
    schedule context source hadm

/-- **Round-by-round soundness of the whole front at a plan's base with the M classes read from
the projection**, with Rust's prime source and the errors of `fullBitzFrontRoundError`. If a
carried claim or an integer equation of the joint layout fails, acceptance with true pending
claims on the M and Xbigint classes requires a bad challenge. The one layout premise is `fits`,
as in `planReadFront_complete`. With a fixed prime $q$, soundness needs $2^D \le q$ for the
joint system's bound $D$ = `logBound` (`hlarge`); a sampled source needs no such premise.
`crates/binary-jolt-verifier/src/bitz/front.rs::verify_arithmetic` -/
theorem planReadFront_round_by_round_sound
    (schedule : ExponentSchedule
      (planReadSources capacities counts widenMask read fits).system.logBits)
    (context : FullFrontContext (planReadSources capacities counts widenMask read fits))
    (source : PrimeSource)
    (hlarge : ∀ prime hPrime hLarge hFits, source = .fixed prime hPrime hLarge hFits →
      2 ^ (planReadSources capacities counts widenMask read fits).system.logBound ≤ prime) :
    (Choreo.oracleVerifier
        (fullBitzFront (planReadSources capacities counts widenMask read fits) schedule context
          source)).rbrSoundness
      (FullFrontContext.inputLanguage _ context)
      (FullFrontContext.outputLanguage _ schedule context)
      (fullBitzFrontRoundError source
        (planReadSources capacities counts widenMask read fits).system schedule
        (planReadSources capacities counts widenMask read fits)) :=
  splitFullBitzFront_round_by_round_sound _
    (planReadSources_splitSumEq capacities counts widenMask read fits) schedule context source
    hlarge

/-! ### The pending claims from endpoints on the record sources -/

/-- Equal groups have equal honest values, with the class index carried across. -/
private theorem SplitPart.honestSplit_cast {base : SplitBase} {part part' : SplitPart base}
    (e : part = part') (data : base.bundle.Data) (weight : base.Weight)
    (k : Fin part.classCount) :
    part.honestSplit data weight k =
      part'.honestSplit data weight (Fin.cast (congrArg SplitPart.classCount e) k) := by
  subst e
  rfl

variable {schedule : ExponentSchedule
  (planReadSources capacities counts widenMask read fits).system.logBits}

/-- **The M leaf claim the verifier binds to M class `k`**, with some M capacity positive: the
class's opcode and source, the weight the leaf compiler gives that source under the joint
logical weight read on the M-only layout, and the value the prover sends for the class. It holds
when the value is the weighted sum of that source's bits over the live M records of the
projection. The classes are those of `jointMClasses`, the Lean transcription of Rust's loop
`original_sizes` on the joint layout (`planReadMSources_classes_eq_jointMClasses`); the
transcription agrees with the Rust code by reading, not by proof. The weights are those of the
M-only layout with the plan's widen mask; that they are Rust's weights on the joint layout is
not proved here.
`crates/binary-jolt-verifier/src/bitz/leaves/compile.rs:580-642` (`original`),
`crates/binary-jolt-verifier/src/bitz/leaves.rs::CompiledLeaves::bind` -/
noncomputable def planReadMPiece
    (claims : ExponentClaims (planReadSources capacities counts widenMask read fits) schedule)
    (present : ∃ op, capacities (.m op) ≠ 0)
    (k : Fin (planReadMPart capacities counts widenMask read fits).classCount) :
    OriginalClaim (planReadMSources capacities counts widenMask read fits present) :=
  ⟨Fin.cast (congrArg SplitPart.classCount
      (planReadMPart_of_present capacities counts widenMask read fits present)) k,
    (planReadMSources capacities counts widenMask read fits present).sourceWeight
      ((planReadMLeaves capacities counts widenMask read fits present).weight claims.weight)
      ((planReadMSources capacities counts widenMask read fits present).classes.get
        (Fin.cast (congrArg SplitPart.classCount
          (planReadMPart_of_present capacities counts widenMask read fits present)) k)),
    claims.original (Fin.castAdd _ k)⟩

/-- **The Xbigint piece the verifier binds to Xbigint class `i`**: the piece the leaf compiler
builds for the class at the claims' logical weight, with the RAM chunks' word offsets, carrying
the value the prover sends for the class.
`crates/binary-jolt-verifier/src/bitz/leaves/compile.rs:644-686` (`bigint_original`) -/
noncomputable def planReadXbigintPiece
    (claims : ExponentClaims (planReadSources capacities counts widenMask read fits) schedule)
    (i : Fin (planXbigintLayout capacities counts widenMask
      (planBase capacities counts widenMask logRows read).system.logBits).classes.length) :
    XbigintBoundLeaf :=
  (planXbigintLayout capacities counts widenMask
      (planBase capacities counts widenMask logRows read).system.logBits).compiledPiece
    claims.weight (planChunkOffsets widenMask)
    (claims.original
      (Fin.natAdd (planReadMPart capacities counts widenMask read fits).classCount i))
    ((planXbigintLayout capacities counts widenMask
      (planBase capacities counts widenMask logRows read).system.logBits).classes.get i)

variable {logRows : ℕ}
  (mRead : ConfiguredBits logRows → Records.MOpcode → ℕ → Records.MRecord)
  (sources : ConfiguredBits logRows → Call → ℕ → XbigintSourceWords)

/-- **The joint sources of a plan's base with every record read from its sources**: the M
records are `mRead`, and each Xbigint record is read from its source words. -/
noncomputable abbrev planSourceJointSources : SplitSources :=
  planReadSources capacities counts widenMask (planSourceRead mRead sources) fits

/-- **True endpoints on the record sources give the pending claims of the joint front at a
plan's base.** Take the base whose M records are `mRead` and whose Xbigint records are read from
their source words, with the M classes read from `mRead` (`planSourceJointSources`). Let the
configured table be the one the front's oracles hold. If
* `mLeaves`: every M class's leaf claim holds on `mRead` (`planReadMPiece`),
* `xbigint`: every Xbigint piece's endpoint holds on the bits of the source words
  (`sourceClassBits`), and
* `deferred`: every auxiliary claim holds on the committed payload,
the claims are in `exponentClaimsLanguage` of the joint sources, the claim part of the output
language of `planReadFront_complete` and `planReadFront_round_by_round_sound`.

The Xbigint endpoints are those of the RAM gathers and the advice opening
(`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs:338-359`, `RegisteredBigint::register`,
and `crates/binary-jolt-verifier/src/bitz/bigint/reads.rs:99-171`, `advice_claims_with_plan`).
The premise `mLeaves` is the M half of the conclusion, unfolded to the leaf claims: the content
of this theorem is the Xbigint half. Rust checks the M leaf claims through the sparse prologue
for the decoder pieces
(`crates/binary-jolt-verifier/src/bitz/leaves.rs::BoundLeaves::normalize`) and through the
native gathers and the advice opening on the endpoints
of `crates/binary-jolt-verifier/src/bitz/leaves.rs:272-363` (`normalize_endpoints`); this theorem
derives them from none of these. Nor does it show that `mRead` and the source words are what
Rust opens. -/
theorem planSourceJoint_claims_of_endpoints
    {schedule : ExponentSchedule
      (planSourceJointSources capacities counts widenMask fits mRead sources).system.logBits}
    {claims : ExponentClaims (planSourceJointSources capacities counts widenMask fits mRead sources)
      schedule}
    {output : (exponentOracles (planSourceJointSources capacities counts widenMask fits mRead
      sources) schedule).Data}
    (mLeaves : ∀ present k, (planReadMPiece capacities counts widenMask
      (planSourceRead mRead sources) fits claims present k).Holds
        (configuredData _ schedule schedule.hasAuxiliary output))
    (xbigint : ∀ i endpoint, (planReadXbigintPiece capacities counts widenMask
      (planSourceRead mRead sources) fits claims i).endpoint? = some endpoint →
        endpoint.Holds (sourceClassBits counts
          (sources (configuredData _ schedule schedule.hasAuxiliary output))))
    (deferred : ∀ level, (claims.auxiliary level).Holds
      (auxiliaryData _ schedule schedule.hasAuxiliary output)) :
    (claims, output) ∈ exponentClaimsLanguage
      (planSourceJointSources capacities counts widenMask fits mRead sources) schedule := by
  refine ⟨fun index => ?_, deferred⟩
  refine Fin.addCases
    (motive := fun index =>
      claims.original index = SplitSources.honestSplit _ _ claims.weight index)
    (fun k => ?_) (fun i => ?_) index
  · dsimp only [SplitPart.append]
    rw [Fin.append_left]
    by_cases present : ∃ op, capacities (.m op) ≠ 0
    · exact (mLeaves present k).trans (SplitPart.honestSplit_cast
        (planReadMPart_of_present capacities counts widenMask _ fits present) _ _ k).symm
    · exact (Fin.cast (congrArg SplitPart.classCount
        (planReadMPart_of_absent capacities counts widenMask _ fits present)) k).elim0
  · dsimp only [SplitPart.append]
    rw [Fin.append_right]
    have bound := planXbigintLayout_binds capacities counts widenMask
      (planBase capacities counts widenMask logRows (planSourceRead mRead sources)).system.logBits
      claims.weight ((planXbigintLayout capacities counts widenMask
        (planBase capacities counts widenMask logRows
          (planSourceRead mRead sources)).system.logBits).classes.get i)
      (claims.original (Fin.natAdd _ i))
    obtain ⟨endpoint, hend⟩ := XbigintBoundLeaf.exists_endpoint bound.2.2.1
    exact (planXbigintLayout capacities counts widenMask _).value_eq_classSum bound
      (planSourceBase_pieceClaim capacities counts widenMask mRead sources
        (configuredData _ schedule schedule.hasAuxiliary output) claims.weight _ _ endpoint hend
        (xbigint i endpoint hend))

/-- **The front's output language from endpoints on the record sources.** An output of the
joint front at a plan's base whose earlier obligations hold, and whose pending claims have true
endpoints as in `planSourceJoint_claims_of_endpoints`, is in the output language of
`planReadFront_complete` and `planReadFront_round_by_round_sound`. -/
theorem planSourceJoint_output_of_endpoints
    {schedule : ExponentSchedule
      (planSourceJointSources capacities counts widenMask fits mRead sources).system.logBits}
    {context : FullFrontContext
      (planSourceJointSources capacities counts widenMask fits mRead sources)}
    {result : FullFrontOutput _ schedule context}
    {output : (exponentOracles (planSourceJointSources capacities counts widenMask fits mRead
      sources) schedule).Data}
    (carried : (result.previous, configuredData _ schedule schedule.hasAuxiliary output) ∈
      context.carried)
    (mLeaves : ∀ present k, (planReadMPiece capacities counts widenMask
      (planSourceRead mRead sources) fits result.claims present k).Holds
        (configuredData _ schedule schedule.hasAuxiliary output))
    (xbigint : ∀ i endpoint, (planReadXbigintPiece capacities counts widenMask
      (planSourceRead mRead sources) fits result.claims i).endpoint? = some endpoint →
        endpoint.Holds (sourceClassBits counts
          (sources (configuredData _ schedule schedule.hasAuxiliary output))))
    (deferred : ∀ level, (result.claims.auxiliary level).Holds
      (auxiliaryData _ schedule schedule.hasAuxiliary output)) :
    (result, output) ∈ FullFrontContext.outputLanguage _ schedule context :=
  ⟨carried, planSourceJoint_claims_of_endpoints capacities counts widenMask fits mRead sources
    mLeaves xbigint deferred⟩

end BinaryJoltQed.Piop.Integer
