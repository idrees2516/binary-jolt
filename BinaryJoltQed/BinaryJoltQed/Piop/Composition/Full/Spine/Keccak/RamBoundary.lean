import BinaryJoltQed.Piop.Composition.Full.Spine.Keccak.Chain
import BinaryJoltQed.Piop.Keccak.Link.Proofs.SegmentZero
import BinaryJoltQed.Piop.Keccak.Link.Proofs.ReadTables
import BinaryJoltQed.Piop.Keccak.Concrete.WordTail
import BinaryJoltQed.Piop.Keccak.Concrete.Rmfe
import BinaryJoltQed.Piop.Keccak.Concrete.ProductSampler

/-!
# The boundary premise of the native chain from the RAM equations

The native chain's certificate (`nativeChain_checked`) takes two facts about the RAM endpoints.
`TailCertifiesSegments` asks that closed endpoints and true routed claims make a native tail's
middle and input openings true on the viewed starts. It follows from closed pre-state endpoints,
true routed checkpoint claims and the layout of segment 0 (`CheckedSplit.boundaryHolds_of_closed`)
once the viewed starts are those read from the RAM. `OutputHalfWritten` asks that closed
post-state endpoints bind each partition's written lanes at the head's lane point. It follows
from the multilinear identity of the post-state endpoint (`outputEndpoint_residual_written`)
once the viewed output table holds the words that endpoint reads
(`crates/binary-jolt-verifier/src/stages/link/keccak.rs:475-491`).

Rust commits neither the GKR's segment starts nor its output table. The verifier reduces both to
RAM endpoints and committed checkpoint claims and adds the dead state's contribution itself
(`crates/binary-jolt-verifier/src/stages/link/keccak.rs:427-474`,
`crates/binary-jolt-verifier/src/stages/link/keccak/ram.rs:125-147`). So at Rust's parameters
the chain is stated on the tables that those reductions read (`CornerRecords.readView`), and the
viewed starts and output table are definitions, not premises.

The earlier output premise asked the output opening to hold on the output table at all 25 lanes.
With an occupied short partition it is false: the output opening weighs all 25 output lanes of
the short partition, and the post-state endpoint reads only its 4 written lanes
(`crates/binary-jolt-verifier/src/stages/link/keccak/ram.rs:130-137`). Raising an unwritten lane
gives another accepting native tail with the same endpoints and routed claims and another output
value (`NativeTail.bump_not_both`). Rust binds those lanes through the GKR's segment part to the
permutation, not through the RAM, and `OutputHalfWritten` asks only for the written lanes.

The middle opening's input endpoint uses the output flags
(`crates/binary-jolt-verifier/src/stages/link/keccak.rs:457`), which the prover claims at the
output opening's record point (`:490`). For a native tail that point is the middle opening's
record point (`cornerRecordPoint_middle`), so with true routed flag claims the segment 0 read
from the RAM (`CornerRecords.inputStates`) follows the layout at both boundary points
(`CornerRecords.layouts_of_routed`).

## Main statements

* `TailCertifiesSegments.of_reads`: the boundary openings on the starts read from the RAM, from
  the RAM sources' content: the premise `TailCertifiesSegments` of `nativeChain_checked`.
* `OutputHalfWritten.of_empty`: with no occupied partition, `OutputHalfWritten` holds.
* `OutputHalfWritten.of_tables`: `OutputHalfWritten` from the viewed output table, for any shape.
* `OutputHalfWritten.shortOnly`: the same on the shape with one short partition.
* `afterStatement_checked_of_records`, `nativeChain_checked_of_records`: the chain theorems with
  both RAM premises proved from the records, the RAM sources and the viewed tables.
* `deadOutputPacked_ghash`: Rust's raw reading of each dead output word is its packed value.
* `OutputHalfWritten.of_tables_ghash`: `OutputHalfWritten` at Rust's parameters.
* `afterStatement_checked_ghash`, `nativeChain_checked_ghash`: the chain theorems at Rust's
  parameters on the tables read from the records, for a nonempty list of occupied partitions
  (`nonempty`) and corner records `g` taken as inputs. The remaining RAM condition is `named`:
  the RAM sources name the port words of those records. These are separate from
  `OutputHalfWritten.of_empty`, which covers only the output half and only the case with no
  occupied partition.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Spine

open Interactive
open Router.Slots (Checked)
open Verifier.Transcript (F128)
open Piop.Keccak (Params Claims LanesHold keccakTables wordScale maskLanes)
open Piop.Keccak.Link (CornerRecords RoutedClaim RoutedClaimsHold SourcesName gkrShape
  DeadOutputPacked OutputTableWritten outputEndpoint outputEndpoint_residual_written
  checkedOutput_bit checkedOutput_lane checkedOutput_record cornerLog cornerLog_le_low
  low_le_instanceLog lowPrefix flagPair cornerWidth checkedOpenings writtenActual
  WrittenChainHolds NativeOutputs SplitTargets nativeStatement finishScript)
open Ledger.Full (KeccakShape PortFamily)
open scoped ENNReal
open VirtualOperands (RecordTable)
open Router.Slots.Virtual (RamSources)
open BinaryJoltQed.Full.Epoch1 (RecordEntries)

variable {O : OracleBundle} {keccak : KeccakShape} {params : Params F128}
  (tables : Fin keccak.partitions.length → RecordTable)

/-- **The boundary openings of every native tail from the starts read from the RAM.** Let the
viewed starts be segment 0 read from the RAM (`CornerRecords.inputStates`) with segment 1 from
the committed checkpoints, and let the RAM sources name the records' port words. Then closed
endpoints and true routed claims (`RoutedClaimsHold`: checkpoints and flags) make every native
tail's middle and input openings true on the viewed starts. It asks nothing of the output
opening, so it holds with an occupied short partition.

What remains unproved: `starts` (the viewed starts are the ones read from the committed records
and the RAM), `named` (the RAM sources' content, which `honestSources_name` gives for the honest
sources), and the routed claims, which the opening stage certifies.
`crates/binary-jolt-verifier/src/stages/link/keccak.rs:406-474` (`Routing::finish`) -/
theorem TailCertifiesSegments.of_reads {entries : RecordEntries}
    (g : CornerRecords keccak entries) (nonempty : keccak.partitions ≠ [])
    (ramAt : ℕ → Ports.Ram)
    (view : OracleMap O (Piop.Keccak.keccakTables (gkrShape keccak) F128))
    (sources : RamSources (O.sum (Piop.Keccak.keccakTables (gkrShape keccak) F128)))
    (d : O.Data) (named : SourcesName keccak g.tables g.records ramAt sources (d, view.f d))
    (starts : (view.f d).start = g.checkpointStates (g.inputStates ramAt)) :
    TailCertifiesSegments keccak g.tables params (RoutedClaimsHold g) view sources d := by
  intro run split closes holds
  rw [starts]
  have layouts := g.layouts_of_routed ramAt nonempty run split holds.2
  exact split.boundaryHolds_of_closed run.low run.outputs g _ nonempty holds.1 ramAt sources
    (d, view.f d) named layouts.1 layouts.2 closes

/-- **`OutputHalfWritten` holds with no occupied partition**: it asks nothing of a shape with no
corner. With an occupied partition `OutputHalfWritten.of_tables` proves it from the viewed output
table.
`crates/binary-jolt-verifier/src/stages/link/keccak.rs:475-491` (`Routing::finish`, which builds one
post-state endpoint per occupied partition) -/
theorem OutputHalfWritten.of_empty (empty : keccak.partitions = [])
    (routedHold : List (RoutedClaim keccak) → Prop)
    (view : OracleMap O (Piop.Keccak.keccakTables (gkrShape keccak) F128))
    (sources : RamSources (O.sum (Piop.Keccak.keccakTables (gkrShape keccak) F128)))
    (d : O.Data) : OutputHalfWritten keccak tables params routedHold view sources d :=
  fun _ _ _ _ c => absurd c.isLt (by simp only [empty, List.length_nil]; omega)

/-- **`OutputHalfWritten` from the viewed output table.** Let the RAM sources name the records'
written words, and the viewed output table hold, on the written lanes, the words the post-state
endpoint reads (`OutputTableWritten`). Then closed post-state endpoints and true
routed flag claims bind each partition's written lanes at the head's lane point.

Why each premise: the post-state endpoint's residual is the inverse word scale times the
difference of the two weighted sums (`outputEndpoint_residual_written`). Its bit point is the
word tail (`checkedOutput_bit`), its record point the prefix of the `KeccakLow` draw
(`checkedOutput_record`) and its lane point the head's (`checkedOutput_lane`); the routed output
flag claims give the flag reads (`crates/binary-jolt-verifier/src/stages/link/keccak.rs:490`).
`htail` makes the word scale invertible. `hdead` asks that Rust's raw reading of the dead output
words is their packed value; it holds at Rust's parameters (`deadOutputPacked_ghash`).
`crates/binary-jolt-verifier/src/stages/link/keccak.rs:475-491` (`Routing::finish`) -/
theorem OutputHalfWritten.of_tables {entries : RecordEntries} (g : CornerRecords keccak entries)
    (htail : params.WordTailDefined) (hdead : DeadOutputPacked params.wordBasis)
    (ramAt : ℕ → Ports.Ram)
    (view : OracleMap O (keccakTables (gkrShape keccak) F128))
    (sources : RamSources (O.sum (keccakTables (gkrShape keccak) F128)))
    (d : O.Data) (named : SourcesName keccak g.tables g.records ramAt sources (d, view.f d))
    (written : OutputTableWritten g ramAt (view.f d)) :
    OutputHalfWritten keccak g.tables params (RoutedClaimsHold g) view sources d := by
  intro run split closes holds c
  have hrecord : (fun i : Fin (cornerLog keccak c) =>
      (checkedOpenings keccak run.claims split).output.record c i.val) =
      lowPrefix run.low (cornerLog keccak c) := funext fun i => by
    have hlow := lt_of_lt_of_le i.isLt (cornerLog_le_low keccak c)
    rw [checkedOutput_record run split c i.val (lt_of_lt_of_le hlow (low_le_instanceLog keccak)),
      lowPrefix, dite_eq_left hlow]
    exact Fin.append_left run.low run.top ⟨i.val, hlow⟩
  have hflags : ∀ k, g.flagRead c
      (fun i => (checkedOpenings keccak run.claims split).output.record c i.val) k =
      run.outputs.flags c k := fun k =>
    holds.2 c _ k _ (List.mem_append_right _ (List.mem_flatMap.2
      ⟨c, List.mem_finRange c, by fin_cases k <;> simp [flagPair]⟩))
  have closed := closes
    (outputEndpoint keccak g.tables run.low run.outputs
      (checkedOpenings keccak run.claims split).output c)
    (List.mem_append_right _ (List.mem_map.2 ⟨c, List.mem_finRange c, rfl⟩))
  rw [outputEndpoint_residual_written params htail hdead g ramAt sources _ named
    (view.f d) written run.low run.outputs _ c (checkedOutput_bit run split c) hrecord hflags,
    checkedOutput_lane run split] at closed
  have hscale : (wordScale params.wordBasis)⁻¹ ≠ 0 :=
    inv_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ => htail k)
  exact (sub_eq_zero.1 ((mul_eq_zero.1 closed).resolve_left hscale)).symm

/-- **A Keccak shape with one short partition**, of local exponent `localLog`: a test shape. -/
def shortOnlyShape (localLog : ℕ) (port : PortFamily) : KeccakShape where
  short := some ⟨localLog, 0, [], port⟩
  sponge := none
  familyClaims := 0

/-- The short-only shape has one corner. -/
theorem shortOnlyShape_length (localLog : ℕ) (port : PortFamily) :
    (shortOnlyShape localLog port).partitions.length = 1 :=
  rfl

/-- **The short corner writes 4 of the 25 lanes**, so its post-state endpoint reads lanes 0 to 3
and the masked sums of `OutputHalfWritten` drop lanes 4 to 24. -/
theorem shortOnlyShape_width (localLog : ℕ) (port : PortFamily) :
    cornerWidth (shortOnlyShape localLog port)
        ⟨0, (shortOnlyShape_length localLog port).symm ▸ Nat.zero_lt_one⟩ = 4 ∧
      ∀ v : Fin 25 → F128, ∀ l : Fin 25, 4 ≤ l.val →
        maskLanes (cornerWidth (shortOnlyShape localLog port)
          ⟨0, (shortOnlyShape_length localLog port).symm ▸ Nat.zero_lt_one⟩) v l = 0 :=
  ⟨rfl, fun _ l hl => ite_eq_right (by
    change ¬l.val < 4
    omega)⟩

/-- **`OutputHalfWritten` on the shape with one short partition.** The instance applies to the
short partition alone, where the output opening weighs 25 lanes and the post-state endpoint
reads 4. -/
theorem OutputHalfWritten.shortOnly (localLog : ℕ) (port : PortFamily) {entries : RecordEntries}
    (g : CornerRecords (shortOnlyShape localLog port) entries)
    (htail : params.WordTailDefined) (hdead : DeadOutputPacked params.wordBasis)
    (ramAt : ℕ → Ports.Ram)
    (view : OracleMap O (keccakTables (gkrShape (shortOnlyShape localLog port)) F128))
    (sources : RamSources (O.sum (keccakTables (gkrShape (shortOnlyShape localLog port)) F128)))
    (d : O.Data) (named : SourcesName _ g.tables g.records ramAt sources (d, view.f d))
    (written : OutputTableWritten g ramAt (view.f d)) :
    OutputHalfWritten _ g.tables params (RoutedClaimsHold g) view sources d :=
  OutputHalfWritten.of_tables g htail hdead ramAt view sources d named written

variable (low : Fin keccak.low → F128) (outputs : NativeOutputs keccak)

/-- **The chain after the statement is certified on the written lanes, from the records.** This
is `afterStatement_checked` over the corner tables of `g`, with the routed claims read on `g`'s
committed columns, and both RAM premises proved: `TailCertifiesSegments.of_reads` and
`OutputHalfWritten.of_tables`.

The premises left: the viewed starts are segment 0 read from the RAM and the committed
checkpoints (`starts`), the viewed output table holds the words the post-state endpoint reads
(`written`), the RAM sources name the records' port words (`named`), and Rust's raw dead output
words are packed (`hdead`). At Rust's parameters on the tables read from the records only
`named` is left (`afterStatement_checked_ghash`).
`crates/binary-jolt-verifier/src/stages/link/keccak.rs:370-496` (`Routing::finish`) -/
theorem afterStatement_checked_of_records [SampleableType params.productPoints]
    {entries : RecordEntries} (g : CornerRecords keccak entries)
    (nonempty : keccak.partitions ≠ [])
    (hcorrect : params.rmfe.Correct) (htail : params.WordTailDefined)
    (hdead : DeadOutputPacked params.wordBasis) (ramAt : ℕ → Ports.Ram)
    (view : OracleMap O (keccakTables (gkrShape keccak) F128))
    (top : Fin keccak.top.toNat → F128)
    (honestSplit : Claims (gkrShape keccak) F128 →
      (O.sum (keccakTables (gkrShape keccak) F128)).Data → SplitTargets keccak)
    (logT : ℕ) (sources : RamSources (O.sum (keccakTables (gkrShape keccak) F128)))
    (other : F128) (d : O.Data)
    (named : SourcesName keccak g.tables g.records ramAt sources (d, view.f d))
    (starts : (view.f d).start = g.checkpointStates (g.inputStates ramAt))
    (written : OutputTableWritten g ramAt (view.f d)) :
    Checked ((gkrOnHost params (gkrShape keccak) view
        (nativeStatement keccak low top outputs)).bind fun claims =>
        (finishScript keccak claims _ (honestSplit claims)).bind fun targets =>
          ramDrop keccak g.tables low outputs _ claims targets)
      d ((nativeStatement keccak low top outputs).SegmentsHold params (view.f d).start ∧
        LanesHold (cornerWidth keccak) outputs.lanes (writtenActual params keccak low)
          (view.f d))
      (fun out _ => RoutedDrawCloses logT sources other (RoutedClaimsHold g) out (d, view.f d))
      (afterStatementError keccak params) :=
  afterStatement_checked keccak g.tables low outputs params hcorrect htail view top honestSplit
    logT sources other (RoutedClaimsHold g) d
    (TailCertifiesSegments.of_reads g nonempty ramAt view sources d named starts)
    (OutputHalfWritten.of_tables g htail hdead ramAt view sources d named written)

/-- **The native Keccak chain is certified from the records on the written lanes.** This is
`nativeChain_checked` over the corner tables of `g`, with the routed claims read on `g`'s
committed columns, and both RAM premises proved: `TailCertifiesSegments.of_reads` and
`OutputHalfWritten.of_tables`. The premises left are those of
`afterStatement_checked_of_records`, with distinct words packing to distinct values.
`crates/binary-jolt-verifier/src/stages/link/keccak/stream.rs:252-263` (`verify_stream`) -/
theorem nativeChain_checked_of_records [SampleableType params.productPoints]
    {entries : RecordEntries} (g : CornerRecords keccak entries)
    (nonempty : keccak.partitions ≠ [])
    (hwords : params.WordsInjective) (hcorrect : params.rmfe.Correct)
    (htail : params.WordTailDefined) (hdead : DeadOutputPacked params.wordBasis)
    (ramAt : ℕ → Ports.Ram)
    (view : OracleMap O (keccakTables (gkrShape keccak) F128))
    (honestOutputs : (Fin keccak.low → F128) → O.Data → NativeOutputs keccak)
    (honestSplit : Claims (gkrShape keccak) F128 →
      (O.sum (keccakTables (gkrShape keccak) F128)).Data → SplitTargets keccak)
    (logT : ℕ) (sources : RamSources (O.sum (keccakTables (gkrShape keccak) F128)))
    (other : F128) (d : O.Data)
    (named : SourcesName keccak g.tables g.records ramAt sources (d, view.f d))
    (starts : (view.f d).start = g.checkpointStates (g.inputStates ramAt))
    (written : OutputTableWritten g ramAt (view.f d)) :
    Checked (nativeChain keccak params view g.tables honestOutputs honestSplit) d
      (WrittenChainHolds keccak (view.f d))
      (fun out _ => RoutedDrawCloses logT sources other (RoutedClaimsHold g) out (d, view.f d))
      (combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (keccakRoutingProtocolSpec keccak) _
        (ledgerError keccak.routingEvents (keccakRoutingProtocolSpec keccak)) fun _ =>
          combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (keccakStatementProtocolSpec keccak) _
            (ledgerError keccak.statementEvents (keccakStatementProtocolSpec keccak)) fun _ =>
              afterStatementError keccak params) :=
  nativeChain_checked keccak g.tables params hwords hcorrect htail view honestOutputs
    honestSplit logT sources other (RoutedClaimsHold g) d
    (TailCertifiesSegments.of_reads g nonempty ramAt view sources d named starts)
    (OutputHalfWritten.of_tables g htail hdead ramAt view sources d named written)

/-! ## At Rust's parameters -/

open Piop.Keccak.Concrete (ghashParams ofBitVec_word packing_correct wordTailDefined
  wordsInjective)

/-- **Rust's raw reading of each dead output word is its packed value at Rust's parameters.** The
post-state endpoint adds dead output word `pad` as `F128::from_raw(u128::from(pad))`, whose
coefficient of $X^z$ is bit `z` of `pad`
(`crates/binary-jolt-verifier/src/stages/link/keccak/ram.rs:140`), and the GKR weighs bit `z` by
$X^z$ (`crates/binary-jolt-keccak-gkr/src/protocol.rs::first_claim`). So the two agree on every
word (`ofBitVec_word`). -/
theorem deadOutputPacked_ghash : DeadOutputPacked ghashParams.wordBasis :=
  fun _ => ofBitVec_word _

/-- **`OutputHalfWritten` from the viewed output table at Rust's parameters.** This is
`OutputHalfWritten.of_tables` with the word tail defined (`wordTailDefined`) and the dead output
words packed (`deadOutputPacked_ghash`).
`crates/binary-jolt-verifier/src/stages/link/keccak.rs:475-491` (`Routing::finish`) -/
theorem OutputHalfWritten.of_tables_ghash {entries : RecordEntries}
    (g : CornerRecords keccak entries) (ramAt : ℕ → Ports.Ram)
    (view : OracleMap O (keccakTables (gkrShape keccak) F128))
    (sources : RamSources (O.sum (keccakTables (gkrShape keccak) F128)))
    (d : O.Data) (named : SourcesName keccak g.tables g.records ramAt sources (d, view.f d))
    (written : OutputTableWritten g ramAt (view.f d)) :
    OutputHalfWritten keccak g.tables ghashParams (RoutedClaimsHold g) view sources d :=
  OutputHalfWritten.of_tables g wordTailDefined deadOutputPacked_ghash ramAt view sources d named
    written

/-- **The chain after the statement is certified from the records at Rust's parameters.** This
is `afterStatement_checked_of_records` on the tables read from the records and the RAM
(`CornerRecords.readView`), with every premise on the field and the packing proved: the packing
is correct (`packing_correct`), the word tail is defined (`wordTailDefined`) and the dead output
words are packed (`deadOutputPacked_ghash`).

The conclusion is about the RAM: the segment part of the native statement holds on segment 0
read from the RAM and segment 1 from the committed checkpoints, and each partition's claimed
written lanes are those of the words the post-state endpoint reads. Nothing is asked of the
viewed tables, which are definitions. No premise mentions the records with equal flags, but the
conclusion does: below the capacity the chain's written lanes at such a record are its written
word XOR the dead output (`CornerRecords.outputWord`). The theorem needs at least one occupied
partition (`nonempty`) and takes the corner records `g` as inputs. Relative to those records,
the RAM premise left is `named`: the RAM sources name the records' port words. Prove it for
records whose increments the port sums read, such as `maskedRecords`, which clears the
increments of a record without a flavour.
`crates/binary-jolt-verifier/src/stages/link/keccak.rs:370-496` (`Routing::finish`) -/
theorem afterStatement_checked_ghash {entries : RecordEntries} (g : CornerRecords keccak entries)
    (nonempty : keccak.partitions ≠ []) (ramAt : ℕ → Ports.Ram)
    (top : Fin keccak.top.toNat → F128)
    (honestSplit : Claims (gkrShape keccak) F128 →
      (O.sum (keccakTables (gkrShape keccak) F128)).Data → SplitTargets keccak)
    (logT : ℕ) (sources : RamSources (O.sum (keccakTables (gkrShape keccak) F128)))
    (other : F128) (d : O.Data)
    (named : SourcesName keccak g.tables g.records ramAt sources (d, g.readTables ramAt)) :
    Checked ((gkrOnHost ghashParams (gkrShape keccak) (g.readView O ramAt)
        (nativeStatement keccak low top outputs)).bind fun claims =>
        (finishScript keccak claims _ (honestSplit claims)).bind fun targets =>
          ramDrop keccak g.tables low outputs _ claims targets)
      d ((nativeStatement keccak low top outputs).SegmentsHold ghashParams
          (g.readTables ramAt).start ∧
        LanesHold (cornerWidth keccak) outputs.lanes (writtenActual ghashParams keccak low)
          (g.readTables ramAt))
      (fun out _ => RoutedDrawCloses logT sources other (RoutedClaimsHold g) out
        (d, g.readTables ramAt))
      (afterStatementError keccak ghashParams) :=
  afterStatement_checked_of_records low outputs g nonempty packing_correct wordTailDefined
    deadOutputPacked_ghash ramAt (g.readView O ramAt) top honestSplit logT sources other d named
    rfl (g.readTables_written ramAt)

/-- **The native Keccak chain is certified from the records at Rust's parameters.** This is
`nativeChain_checked_of_records` on the tables read from the records and the RAM
(`CornerRecords.readView`), with every premise on the field and the packing proved: distinct
words pack to distinct values (`wordsInjective`), the packing is correct (`packing_correct`), the
word tail is defined (`wordTailDefined`) and the dead output words are packed
(`deadOutputPacked_ghash`).

The conclusion `WrittenChainHolds` is about the RAM: at every record the segments read from the
RAM and the committed checkpoints link, and the permutation's written lanes are the words the
post-state endpoint reads. For a record with one flag that word is its written word; for a
record with equal flags below the capacity it is the written word XOR the dead output.

Scope: the chain is active, with at least one occupied partition (`nonempty`). A shape with
neither the short nor the sponge partition has no partition, and then the corner conditions
hold vacuously while this theorem still does not apply. The corner records `g` are inputs: the
statement does not recover them from the checkpoint and flag tables (the full configuration
takes them as `keccakRecords`, `committedCorners`). Relative to those records the remaining RAM
condition is `named`: the RAM sources name the records' port words. The output-half lemma for
the empty case (`OutputHalfWritten.of_empty`) is a separate fact and does not give this
chain.
`crates/binary-jolt-verifier/src/stages/link/keccak/stream.rs:252-263` (`verify_stream`) -/
theorem nativeChain_checked_ghash {entries : RecordEntries} (g : CornerRecords keccak entries)
    (nonempty : keccak.partitions ≠ []) (ramAt : ℕ → Ports.Ram)
    (honestOutputs : (Fin keccak.low → F128) → O.Data → NativeOutputs keccak)
    (honestSplit : Claims (gkrShape keccak) F128 →
      (O.sum (keccakTables (gkrShape keccak) F128)).Data → SplitTargets keccak)
    (logT : ℕ) (sources : RamSources (O.sum (keccakTables (gkrShape keccak) F128)))
    (other : F128) (d : O.Data)
    (named : SourcesName keccak g.tables g.records ramAt sources (d, g.readTables ramAt)) :
    Checked (nativeChain keccak ghashParams (g.readView O ramAt) g.tables honestOutputs
        honestSplit) d
      (WrittenChainHolds keccak (g.readTables ramAt))
      (fun out _ => RoutedDrawCloses logT sources other (RoutedClaimsHold g) out
        (d, g.readTables ramAt))
      (combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (keccakRoutingProtocolSpec keccak) _
        (ledgerError keccak.routingEvents (keccakRoutingProtocolSpec keccak)) fun _ =>
          combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (keccakStatementProtocolSpec keccak) _
            (ledgerError keccak.statementEvents (keccakStatementProtocolSpec keccak)) fun _ =>
              afterStatementError keccak ghashParams) :=
  nativeChain_checked_of_records g nonempty wordsInjective packing_correct wordTailDefined
    deadOutputPacked_ghash ramAt (g.readView O ramAt) honestOutputs honestSplit logT sources other
    d named rfl (g.readTables_written ramAt)

end BinaryJoltQed.Piop.Composition.Full.Spine
