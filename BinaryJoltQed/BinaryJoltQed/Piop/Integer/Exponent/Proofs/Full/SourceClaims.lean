import BinaryJoltQed.Piop.Integer.Exponent.Proofs.Full.PlanBase
import BinaryJoltQed.Piop.Integer.Proofs.Bigint.SourceWords

/-!
# The claims at the base of a plan are claims on the record sources

At the base of a plan (`planBase`) the logical bits are the plan's vector of the records that a
projection of the configured table gives. This file fixes that projection for the Xbigint
classes: each record is read from its source words (`XbigintSourceWords.record`), which are the
RAM words before and after the call and the advice words
(`crates/binary-jolt-verifier/src/bitz/leaves/compile.rs:130-163`, `BigintChunk::for_rectangle`).
The M records stay an input, as in `LeafSources.records`.

At every place of an Xbigint record bit, the base's bit is the bit of the plan's record at that
rank (`logicalVector_planXbigintPosition`). Below the live count that record's bits are the
source words' bits. So an endpoint that holds on the source words holds on the base's records,
and true endpoints on the source words give the piece's claim on the logical vector and the
exponent claims of the plan's Xbigint front.

What this file does not show: that the source words are what Rust opens. The advice words are
cells of the configured table, which the advice opening checks
(`crates/binary-jolt-verifier/src/bitz/bigint/reads.rs:99-171`, `advice_claims_with_plan`). The
RAM words are the RAM state at the call's port accesses, which the RAM gather of each side checks
(`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::RegisteredBigint::register`).

Scope: the claims here are those of the plan's Xbigint front, for the Xbigint sources alone.
`JointClaims.lean` carries them to the joint front, whose M classes read the M records of the
same projection (`planSourceJoint_claims_of_endpoints`).

## Main definitions

* `planClassBits`: the logical bits of the plan's Xbigint records, by class ordinal and rank.
* `planSourceRead`: the record projection with each Xbigint record read from its source words.
* `sourceClassBits`: the logical bits of the source words, by class ordinal and rank.

## Main statements

* `logicalVector_planXbigintPosition`: at the place of a record bit, the plan's vector holds the
  bit of the plan's record at that rank.
* `XbigintEndpoint.holds_planClassBits`: an endpoint that holds on the source words holds on the
  base's live records.
* `planSourceBase_pieceClaim`: a true endpoint on the source words gives the piece's claim on
  the base's logical vector.
* `planSourceBase_claims_of_endpoints`: true endpoints on the source words give the exponent
  claims of the plan's Xbigint front at the base.
-/

namespace BinaryJoltQed.Piop.Integer

open BF128Ghash
open Ext.Bigint (Call)

/-- **The logical bits of the plan's Xbigint records** by class ordinal: the live count of the
class, and bit `bit` of its record at rank `record` (the live record below the count and the
padding record past it). An ordinal past the catalogue has no record. -/
def planClassBits (counts : CatalogueClass → ℕ)
    (live : (cls : CatalogueClass) → ℕ → cls.Record) :
    XbigintClassBits where
  count ordinal := ((xbigintCallOf? ordinal).map fun call => counts (.bigint call)).getD 0
  bit ordinal record bit := ((xbigintCallOf? ordinal).map fun call =>
    (CatalogueClass.bigint call).recordBit
      ((CatalogueClass.bigint call).recordAtRank counts live record) bit).getD false

variable {capacities counts : CatalogueClass → ℕ} {widenMask logBits : ℕ}

/-- **At the place of a record bit the plan's vector holds that bit of the rank's record.** Take
the place `index` of bit `bit` of the rank-`record` record of an Xbigint class. The plan's honest
vector there is that bit of the plan's record at that rank, for every bit, inside the class width
or past it, since the plan places no two bits at one position. -/
theorem logicalVector_planXbigintPosition (live : (cls : CatalogueClass) → ℕ → cls.Record)
    {ordinal record bit : ℕ} {index : Fin (2 ^ logBits)}
    (h : planXbigintPosition capacities widenMask logBits ordinal record bit = some index)
    (hlt : index.val < 2 ^ (planLayout capacities widenMask).logBits) :
    (planLayout capacities widenMask).logicalVector (planRecords capacities counts live)
        ⟨index.val, hlt⟩ = (planClassBits counts live).bit ordinal record bit := by
  unfold planXbigintPosition at h
  rcases hc : xbigintCallOf? ordinal with _ | call
  · simp [hc] at h
  rcases hs : planRankSlot capacities (.bigint call) record with _ | slot
  · simp [hc, hs] at h
  rcases hp : (planLayout capacities widenMask).bitPosition slot bit with _ | position
  · simp [hc, hs, hp] at h
  have hidx : index.val = position := by
    simp only [hc, hs, hp, Option.bind_some] at h
    split_ifs at h
    exact (congrArg Fin.val (Option.some_injective _ h)).symm
  obtain ⟨span, hfind, rfl⟩ := Option.map_eq_some_iff.1 hs
  have hspan := List.mem_of_find?_eq_some hfind
  have found := List.find?_some hfind
  simp only [decide_eq_true_eq] at found
  obtain ⟨hcls, lo, hi⟩ := found
  have holds : span.holds (span.slotBase + (record - span.firstRank)) = true :=
    decide_eq_true ⟨Nat.le_add_right _ _, by omega⟩
  have hslot := slot_lt_of_span (widenMask := widenMask) hspan
    (j := record - span.firstRank) (by omega)
  have apart := planLayout_placesBitsApart capacities widenMask
  have vec : (planLayout capacities widenMask).logicalVector (planRecords capacities counts live)
      ⟨index.val, hlt⟩ = (planLayout capacities widenMask).slotBit
        (planRecords capacities counts live) (span.slotBase + (record - span.firstRank)) bit := by
    classical
    unfold ClassLayout.logicalVector
    rw [hidx] at hlt ⊢
    refine Bool.eq_iff_iff.2
      ⟨fun hv => ?_, fun hb => decide_eq_true ⟨_, hslot, bit, hp, hb⟩⟩
    obtain ⟨slot', hs', bit', hp', hb'⟩ := of_decide_eq_true hv
    obtain ⟨rfl, rfl⟩ := apart.apart hs' hslot hp' hp
    exact hb'
  rw [vec, planLayout_slot_of_span hspan holds,
    show span.firstRank + (span.slotBase + (record - span.firstRank) - span.slotBase) = record by
      omega]
  rw [hcls]
  simp only [planClassBits, hc, Option.map_some, Option.getD_some]

/-- **The record projection with each Xbigint record read from its source words.** The M
records are `mRead`, as in `LeafSources.records`. The Xbigint record of call `call` at rank
`rank` is the record of its source words `sources table call rank`.
`crates/binary-jolt-verifier/src/bitz/leaves/compile.rs:645-687` (`bigint_original`) -/
def planSourceRead {logRows : ℕ} (mRead : ConfiguredBits logRows → Records.MOpcode → ℕ →
      Records.MRecord) (sources : ConfiguredBits logRows → Call → ℕ → XbigintSourceWords) :
    ConfiguredBits logRows → (cls : CatalogueClass) → ℕ → cls.Record
  | table, .m op, rank => mRead table op rank
  | table, .bigint call, rank => (sources table call rank).record call

/-- **The logical bits of the source words** by class ordinal: the class's live count, and bit
`bit` of the source words at rank `record`, zero past the class width. -/
def sourceClassBits (counts : CatalogueClass → ℕ)
    (words : Call → ℕ → XbigintSourceWords) :
    XbigintClassBits where
  count ordinal := ((xbigintCallOf? ordinal).map fun call => counts (.bigint call)).getD 0
  bit ordinal record bit := ((xbigintCallOf? ordinal).map fun call =>
    decide (bit < Bigint.logicalBits call) && (words call record).bit call bit).getD false

/-- An endpoint's claim reads only the live records of its class. -/
theorem XbigintEndpoint.holds_congr {bits bits' : XbigintClassBits}
    (hcount : bits.count = bits'.count)
    (hbit : ∀ ordinal record, record < bits.count ordinal → ∀ bit,
      bits.bit ordinal record bit = bits'.bit ordinal record bit)
    (endpoint : XbigintEndpoint) : endpoint.Holds bits ↔ endpoint.Holds bits' := by
  have chunk : ∀ ordinal first width weight, bits.chunkSum ordinal first width weight =
      bits'.chunkSum ordinal first width weight := by
    intro ordinal first width weight
    unfold XbigintClassBits.chunkSum
    rw [← hcount]
    refine Finset.sum_congr rfl fun record hr => Finset.sum_congr rfl fun b _ => ?_
    rw [hbit ordinal record (Finset.mem_range.1 hr)]
  cases endpoint <;> simp only [XbigintEndpoint.Holds, chunk]

variable {logRows : ℕ}
  (mRead : ConfiguredBits logRows → Records.MOpcode → ℕ → Records.MRecord)
  (sources : ConfiguredBits logRows → Call → ℕ → XbigintSourceWords)

/-- **The live records at the base have the source words' bits.** -/
theorem planClassBits_planSourceRead (table : ConfiguredBits logRows) :
    ∀ ordinal record, record < (planClassBits counts fun cls rank =>
        cls.cutToWidths (planSourceRead mRead sources table cls rank)).count ordinal →
      ∀ bit, (planClassBits counts fun cls rank =>
          cls.cutToWidths (planSourceRead mRead sources table cls rank)).bit ordinal record bit =
        (sourceClassBits counts (sources table)).bit ordinal record bit := by
  intro ordinal record hr bit
  rcases hc : xbigintCallOf? ordinal with _ | call
  · simp [planClassBits, sourceClassBits, hc]
  simp only [planClassBits, hc, Option.map_some, Option.getD_some] at hr
  simp only [planClassBits, sourceClassBits, hc, Option.map_some, Option.getD_some,
    CatalogueClass.recordAtRank, hr, ↓reduceIte, CatalogueClass.recordBit,
    CatalogueClass.cutToWidths, planSourceRead]
  rw [Bigint.logicalBit_reduceToWidths call (XbigintSourceWords.record_fits _ call),
    XbigintSourceWords.logicalBit_record]

/-- An endpoint that holds on the source words holds on the base's live records. -/
theorem XbigintEndpoint.holds_planClassBits (table : ConfiguredBits logRows)
    {endpoint : XbigintEndpoint} (holds : endpoint.Holds (sourceClassBits counts (sources table))) :
    endpoint.Holds (planClassBits counts fun cls rank =>
      cls.cutToWidths (planSourceRead mRead sources table cls rank)) :=
  (XbigintEndpoint.holds_congr
    (bits := planClassBits counts fun cls rank =>
      cls.cutToWidths (planSourceRead mRead sources table cls rank))
    (bits' := sourceClassBits counts (sources table)) rfl
    (planClassBits_planSourceRead mRead sources table) endpoint).2 holds

variable (capacities counts widenMask)

/-- The configured table that a datum of the base holds. -/
abbrev planBaseTable (data : (planBase capacities counts widenMask logRows
    (planSourceRead mRead sources)).bundle.Data) : ConfiguredBits logRows :=
  data

/-- The base's bits at the place of a record bit are the plan's record bits. -/
theorem planSourceBase_placed (table : ConfiguredBits logRows) (ordinal record bit : ℕ)
    (index : Fin (2 ^ (planBase capacities counts widenMask logRows
      (planSourceRead mRead sources)).system.logBits))
    (h : planXbigintPosition capacities widenMask (planBase capacities counts widenMask logRows
      (planSourceRead mRead sources)).system.logBits ordinal record bit = some index) :
    (planBase capacities counts widenMask logRows (planSourceRead mRead sources)).bitsOf table
        index =
      (planClassBits counts fun cls rank =>
        cls.cutToWidths (planSourceRead mRead sources table cls rank)).bit ordinal record bit :=
  logicalVector_planXbigintPosition _ h index.isLt

/-- **A true endpoint on the source words gives the piece's claim on the base's vector.** Take a
class of the plan's Xbigint layout and its compiled piece at query weight `weight`. If the
piece's endpoint holds on the source words' bits (`sourceClassBits`), the piece's claim on the
base's logical vector holds (`XbigintBoundLeaf.PieceClaim`). This is `xbigintEndpointsGivePieces`
with its placement premise discharged at the base.
`crates/binary-jolt-verifier/src/bitz/leaves/compile.rs:645-687` (`bigint_original`),
`crates/binary-jolt-verifier/src/bitz/leaves.rs:270-354` (`normalize_endpoints`) -/
theorem planSourceBase_pieceClaim (table : ConfiguredBits logRows)
    (weight : Fin (2 ^ (planBase capacities counts widenMask logRows
      (planSourceRead mRead sources)).system.logBits) → ConcreteBF128Ghash)
    (value : ConcreteBF128Ghash) (cls : XbigintLeafClass) (endpoint : XbigintEndpoint)
    (hend : ((planXbigintLayout capacities counts widenMask (planBase capacities counts widenMask
      logRows (planSourceRead mRead sources)).system.logBits).compiledPiece weight
        (planChunkOffsets widenMask) value cls).endpoint? = some endpoint)
    (holds : endpoint.Holds (sourceClassBits counts (sources table))) :
    ((planXbigintLayout capacities counts widenMask (planBase capacities counts widenMask
      logRows (planSourceRead mRead sources)).system.logBits).compiledPiece weight
        (planChunkOffsets widenMask) value cls).PieceClaim
      (planXbigintPosition capacities widenMask _) (planClassBits counts fun cls rank =>
        cls.cutToWidths (planSourceRead mRead sources table cls rank)).count weight
      ((planBase capacities counts widenMask logRows (planSourceRead mRead sources)).bitsOf
        table) := by
  have placed := planSourceBase_placed capacities counts widenMask mRead sources table
  have compiled := (planXbigintLayout_binds capacities counts widenMask
    (planBase capacities counts widenMask logRows (planSourceRead mRead sources)).system.logBits
    weight cls value).2.2.1
  have onBase := XbigintEndpoint.holds_planClassBits mRead sources table holds
  exact xbigintEndpointsGivePieces _ _ (planClassBits counts fun cls rank =>
    cls.cutToWidths (planSourceRead mRead sources table cls rank)) weight _ _ endpoint placed
    compiled hend onBase

/-- **True endpoints on the source words give the exponent claims of the plan's Xbigint front
at the base.** At the base of a plan with each Xbigint record read from its source words, bind
the value of class `i` to its compiled piece. If every piece's endpoint holds on the bits of the
source words of the configured table that the oracles hold, and every auxiliary claim holds on
the committed payload, the claims are in `exponentClaimsLanguage`. This is
`planClaims_of_endpoints` with its placement premise discharged at the base.
`crates/binary-jolt-verifier/src/bitz/leaves/compile.rs:645-687` (`bigint_original`),
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs:345-359` (`RegisteredBigint::register`) -/
theorem planSourceBase_claims_of_endpoints
    {region : Finset (planBase capacities counts widenMask logRows
      (planSourceRead mRead sources)).Index}
    {pad : (planBase capacities counts widenMask logRows (planSourceRead mRead sources)).Index →
      Bool}
    {schedule : ExponentSchedule (planBase capacities counts widenMask logRows
      (planSourceRead mRead sources)).system.logBits}
    {claims : ExponentClaims ((planXbigintLayout capacities counts widenMask (planBase capacities
      counts widenMask logRows (planSourceRead mRead sources)).system.logBits).toSplitSources
        region pad) schedule}
    {output : (exponentOracles ((planXbigintLayout capacities counts widenMask (planBase
      capacities counts widenMask logRows (planSourceRead mRead sources)).system.logBits
        ).toSplitSources region pad) schedule).Data}
    (endpoints : ∀ i endpoint,
      ((planXbigintLayout capacities counts widenMask (planBase capacities counts widenMask
        logRows (planSourceRead mRead sources)).system.logBits).compiledPiece
        claims.weight (planChunkOffsets widenMask) (claims.original i)
        ((planXbigintLayout capacities counts widenMask (planBase capacities counts widenMask
          logRows (planSourceRead mRead sources)).system.logBits).classes.get i)
        ).endpoint? = some endpoint →
      endpoint.Holds (sourceClassBits counts (sources (planBaseTable capacities counts widenMask
        mRead sources (configuredData
        ((planXbigintLayout capacities counts widenMask (planBase capacities counts widenMask
          logRows (planSourceRead mRead sources)).system.logBits).toSplitSources region pad)
          schedule schedule.hasAuxiliary output)))))
    (deferred : ∀ level, (claims.auxiliary level).Holds (auxiliaryData
        ((planXbigintLayout capacities counts widenMask (planBase capacities counts widenMask
          logRows (planSourceRead mRead sources)).system.logBits).toSplitSources region pad)
          schedule schedule.hasAuxiliary output)) :
    (claims, output) ∈ exponentClaimsLanguage ((planXbigintLayout capacities counts widenMask
      (planBase capacities counts widenMask logRows (planSourceRead mRead sources)).system.logBits
        ).toSplitSources region pad) schedule := by
  have onBase := fun i endpoint hend =>
    XbigintEndpoint.holds_planClassBits mRead sources _ (endpoints i endpoint hend)
  exact XbigintLayout.planClaims_of_endpoints capacities counts widenMask _ rfl
    (planSourceBase_placed capacities counts widenMask mRead sources _) onBase deferred

end BinaryJoltQed.Piop.Integer
