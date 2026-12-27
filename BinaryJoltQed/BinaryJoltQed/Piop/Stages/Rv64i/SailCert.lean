import BinaryJoltQed.Piop.Stages.Rv64i.Cert
import BinaryJoltQed.Protocol.Correspondence.SpartanRouting

/-!
# From the input claims of the plain RV64I PIOP to the ideal trace

`rv64i_cert` certifies the plain RV64I PIOP from its input claims `Rv64iPre`: five claims about
the committed bit table and the halt claim of the public program. The paper's decoding lemma
(`lem:piop-replay`) replays a table that satisfies conditions (R), (E) and (O) as a run of the
public program. This file proves the first step of that replay: the input claims give the ideal
trace of the protocol layer (`Protocol.IdealTrace`), whose fields are those three conditions, and
the routing condition (`Protocol.RoutedWitnessMatches`) under which the routed witness that
`spartan.outer` tests is the lane witness of every cycle.

`OuterResidualVanishes` states that the residual `A B′ + C″` of the routed witness vanishes at
every lane row and cycle. The routed witness is the sum, through the lane route tensor, of the
committed columns and the fetched fields of the public row that the bytecode chunks select
(`crates/binary-jolt-verifier/src/public/routes.rs::RouteTensors::lane`). The proof has three
steps.

* At a cycle whose bytecode chunks select an invalid public row, the residual of lane row 1 is
  `θ⁴ ≠ 0` (`Routes.laneResidual_invalid`). So the vanishing residual makes every selected row
  valid.
* Admission makes every valid row the row of a source instruction (`Admitted.sourceRows`; Rust's
  lowering rejects the others,
  `crates/binary-jolt-arith/src/bytecode/row.rs::BytecodeRow::from_source`). On such a row the
  lane route tensor routes the lane witness column by column
  (`Routes.routedWitnessMatches_of_rows`), which gives `RoutedWitnessMatches`.
* Under routing, a vanishing residual at every row and cycle is `LaneRowsHold`, the lane relation
  of every cycle (`laneRowsHold_iff_laneResidual`).

The other fields of the ideal trace, `ChunksOneHot`, `EntryPc` and `OutputsAgree`, are input
claims as they stand.

## Main statements

* `rv64iPre_routedWitnessMatches`: the input claims give the routing condition.
* `rv64iPre_idealTrace`: the input claims give the ideal trace.

## Implementation notes

The replay does not reach a halting Sail run in this file. Eight files under
`Piop/Stages/Sail/` continue it, and `Widths.lean` beside them proves a fact about chunk widths
that the end-to-end theorem does not use.

* `Entries.lean` proves from `Rv64iPre` the ideal constraint entries of every batch
  (`rv64iPre_constraintEquations`), including the router cycle entries: register reads and
  writes, register zero and the RAM access.
* `BaseStart.lean` proves that the Sail start `Spec.Epoch1.initial base` represents the initial
  machine state and that every code word is protected (`startAndCodeOfBase`).
* `InstanceLink.lean` builds the admitted context of an RV64I instance (`admittedOfInstance`)
  and moves the program facts, the start facts and the admissible-run statement between that
  context and the instance (`AdmittedMatchesInstance`).
* `CoreLift.lean` lifts the input claims to an admissible Sail run that halts at the declared
  final PC (`rv64iPre_admissibleSailRun`), from the program and start facts that
  `InstanceLink.lean` supplies.
* `FitsCapacity.lean` proves that such a run fits every record capacity
  (`fitsCapacity_of_admissibleRv64i`).
* `Admit.lean` proves that the context `Verifier.admit` builds from a statement and a header
  that carry an RV64I instance's fields matches the instance (`admit_matchesInstance`), that the
  two program digests agree at RV64I (`rv64i_programDigest_eq`), and that `Verifier.admit`
  accepts the instance when its trace exponent is at most 28 (`admit_ofInstance`).
* `Widths.lean` proves that the chunk widths of an RV64I instance's base admission are those of
  its placement (`baseWidths_eq_shapeWidths`), so the widths of a matching admitted context are
  too (`AdmittedMatchesInstance.widths_eq_shapeWidths`).
* `Sail/Cert.lean` holds the end-to-end theorem and uses every file above except `Widths.lean`. It
  derives `Spec.Epoch1.HaltingSailRun` from the input claims (`rv64iPre_haltingSailRun`) and
  proves that the plain RV64I PIOP is round-by-round sound whenever the instance has no halting
  Sail run (`rv64iStage_haltingSailRun_sound`), also at the context `Verifier.admit` builds
  (`rv64iStage_haltingSailRun_sound_of_admit`).
* `Sail/Committed.lean` carries `Sail/Cert.lean` to the committed RV64I PIOP
  (`rv64iCommittedStage`), whose input claims are also `Rv64iPre`: the committed stage verifier
  is round-by-round sound whenever the instance has no halting Sail run
  (`rv64iCommittedStage_haltingSailRun_sound`). It has no version at the verifier's admission,
  because the model has no admission of a committed program.

## References

* `sections/04_piop.tex` of the paper: the decoding lemma (`lem:piop-replay`) and the lane lemma
  (`lem:piop-lane`).
* `crates/binary-jolt-verifier/src/claims/spartan_outer.rs::output_expression`: the lane factors
  of the routed witness that `spartan.outer` tests.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive
open BinaryJoltQed.Protocol
open BinaryJoltQed.Verifier (Admitted)
open BinaryJoltQed.Verifier.Transcript (F128)

variable {admitted : Admitted} {O : OracleBundle} {bitsOf : O.Data → BitTable admitted}
  {d : O.Data}

/-- On a table with one-hot chunks, every constraint chunk of every cycle is one-hot as a
Boolean vector. -/
theorem constraintChunks_oneHot {bits : BitTable admitted}
    (hot : ChunksOneHot admitted.widths (fieldTable bits)) (j : Fin (2 ^ admitted.logT)) :
    ∀ c ∈ Layout.constraintChunks admitted.widths, Tables.OneHot (bits j) c.1 c.2 := by
  refine Run.Sound.oneHot_of_chunksOneHot admitted.widths bits (fun c j => ?_) j
  obtain ⟨v, hv⟩ := hot c j
  refine ⟨v, fun w => Run.Sound.bitHom_injective (F := F128) ?_⟩
  rw [← Tables.mirrorChunk_map, ← Tables.embed_eq_mapTable bits]
  exact (hv w).trans (Tables.map_indicator _ _).symm

/-- **The input claims give the routing condition.** On a bit table that satisfies `Rv64iPre`,
the routed witness at the lane route tensor is the lane witness of every cycle
(`RoutedWitnessMatches`). A vanishing residual at lane row 1 makes the public row that the
bytecode chunks select valid, admission makes a valid row the row of a source instruction
(`Admitted.sourceRows`), and the route tensor routes the lane witness of such a row.
`crates/binary-jolt-verifier/src/public/routes.rs::RouteTensors::lane` -/
theorem rv64iPre_routedWitnessMatches (pre : Rv64iPre admitted bitsOf d) :
    RoutedWitnessMatches admitted.widths (fieldTable (bitsOf d)) admitted.pub
      admitted.lowestAddress.toBitVec := by
  obtain ⟨zero, -, -, -, hot, -⟩ := pre
  apply Run.routedWitnessMatchesWith_embed
  apply Routes.routedWitnessMatches_of_rows
  · exact constraintChunks_oneHot hot
  · intro j
    have hbc :
        ∀ c ∈ Layout.bytecodeChunks admitted.widths, Tables.OneHot (bitsOf d j) c.1 c.2 :=
      fun c hc => constraintChunks_oneHot hot j c (by simp [Layout.constraintChunks, hc])
    let k : Fin (2 ^ Tables.logKBytecode admitted.widths) :=
      ⟨_, Tables.bytecodeIndex_lt admitted.widths (bitsOf d j) hbc⟩
    have valid : admitted.pub.valid k = true := by
      cases hv : admitted.pub.valid k with
      | true => rfl
      | false =>
        have invalid := Routes.laneResidual_invalid admitted.widths (bitsOf d) admitted.pub
          admitted.encoded j hbc (k := k) rfl hv
          (Routes.laneRoute admitted.widths admitted.lowestAddress.toBitVec.toNat) Encoding.theta
        exact absurd (invalid.symm.trans (zero 1 j)) (pow_ne_zero 4 (by decide))
    obtain ⟨_, _, _, row⟩ := admitted.sourceRows k valid
    exact ⟨k, _, rfl, row⟩

/-- **The input claims give the ideal trace.** On a bit table that satisfies `Rv64iPre`, the
field table satisfies the ideal trace of the protocol layer (`IdealTrace`), the conditions (R),
(E) and (O) of the decoding lemma: every chunk is one-hot, the lane relation holds at every
cycle (`LaneRowsHold`), the final RAM agrees with the public outputs, and the PC of cycle 0 is
the entry PC. The lane relation follows from `OuterResidualVanishes` under the routing condition
(`rv64iPre_routedWitnessMatches`).
`crates/binary-jolt-verifier/src/claims/spartan_outer.rs::output_expression` -/
theorem rv64iPre_idealTrace (pre : Rv64iPre admitted bitsOf d) :
    IdealTrace admitted.widths (fieldTable (bitsOf d)) admitted.pub
      admitted.lowestAddress.toBitVec := by
  have route := rv64iPre_routedWitnessMatches pre
  obtain ⟨zero, entry, outputs, -, hot, -⟩ := pre
  exact ⟨hot, (laneRowsHold_iff_laneResidual (bitsOf d) admitted.widths admitted.pub
    admitted.lowestAddress.toBitVec _ route).mpr zero, outputs, entry⟩

end BinaryJoltQed.Piop.Stages
