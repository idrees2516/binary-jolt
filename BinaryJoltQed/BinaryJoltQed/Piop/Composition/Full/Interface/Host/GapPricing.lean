import BinaryJoltQed.Piop.Composition.Full.Interface.Addon.NodeCounts
import BinaryJoltQed.Piop.Composition.Full.Interface.Offsets
import BinaryJoltQed.Piop.Composition.Full.Proofs.Schedule.StageRows
import BinaryJoltQed.Piop.Integer.Bridge.Defs.Configured.Join

/-!
# Exact pricing of the cycle stages after the join

After the cycle batch, `read_cycles` runs five more cycle stages before the memory stream, in
Rust's order (`crates/binary-jolt-verifier/src/verifier/lanes.rs:735-783`,
`RouterSession::read_cycles`):

1. the crossing weights: one coefficient per occupied crossing family (`:735`,
   `Straddles::bind`);
2. the Xbigint records: the record phase, then the increment's column coefficient when the cycle
   stage sends the increment (`:743`, `:746`);
3. the product reads: for each occupied binary product, the prover's count, then the product's
   column-read coefficients (`:751-766`);
4. the coverage check, which draws nothing (with M, `:769`, `read_coverage`; without M, `:779-781`,
   `check_port_advice_coverage`);
5. M's pointer certificate: the prover's coverage contribution, then one vector of certificate
   and column-read coefficients (`:769`, `read_coverage`; `:773`, `prepare`; `:775`,
   `column_claim`).

Each stage runs the protocol of the configured join after its batch
(`Integer.Bridge.JoinHost.afterBatchSpec`) or of M's record preparation
(`Integer.Bridge.recordPreparationProtocolSpec`), and the ledger's rows of the stage
(`FullShape.stageRows`) price it exactly (`gapSegment_exactlyPricedBy`). The Xbigint records
follow the ledger's exchange (`bigintRecordsProtocolSpec`), which always draws the increment's
coefficient after the record phase, as `increment_claim` does
(`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::increment_claim`). The coverage
contribution is a prover message: it takes no row, so the coverage stage's protocol is empty and the
message opens the pointer certificate's protocol.

In stage order the segments' rows are the rows between the join and the memory stream
(`joinGapRows_eq_gapSegments`), so these rows price the five protocols run one after another
(`joinGapRows_exactlyPricedBy`).

## Main definitions

* `PointerViewMatches`: M's bridge view has the ledger bridge's dimensions.
* `gapSegment`, `gapSegments`: the rows and protocol of each of the five stages.

## Main results

* `exactlyPricedBy_appendAll`: exactly priced segments price their protocols in turn exactly.
* `productRounds_exactlyPricedBy`: the product reads price the configured product rounds.
* `pointerCertificateRows_exactlyPricedBy`: M's rows price its record preparation.
* `gapSegment_exactlyPricedBy`: each of the five stages is exactly priced by its rows.
* `joinGapRows_exactlyPricedBy`: the rows between the join and the memory stream price the five
  stages' protocols exactly.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive Interaction PFunctor
open Verifier.Transcript (F128)
open Ledger (ChallengeGroup GroupKind BridgePlan mirrorDraws)
open Ledger.Epoch1 (coordinates)
open Ledger.Full (FullShape lift)
open Integer.Bridge (BridgeView PointerCertificateView pointerDrawCount
  recordPreparationProtocolSpec productRoundsSpec)
open Schedule (Stage)

/-! ### General facts -/

/-- **Exactly priced segments price their protocols in turn exactly.** Each segment is exactly
priced by its own rows. Then their rows in order exactly price the segments' protocols run one
after another. -/
theorem exactlyPricedBy_appendAll :
    ∀ segments : List (List Ledger.Full.Event × OracleProtocolSpec),
      (∀ x ∈ segments, ExactlyPricedBy x.1 x.2) →
      ExactlyPricedBy (segments.flatMap Prod.fst)
        (appendAll (segments.map Prod.snd) OracleProtocolSpec.done)
  | [], _ => exactlyPricedBy_done
  | x :: xs, exact => by
    rw [List.flatMap_cons]
    exact ExactlyPricedBy.append (exact x List.mem_cons_self) fun _ =>
      exactlyPricedBy_appendAll xs fun y mem => exact y (List.mem_cons_of_mem x mem)

/-- **An exactly priced protocol followed by nothing.** -/
theorem exactlyPricedBy_append_done {e : List Ledger.Full.Event} {p : OracleProtocolSpec}
    (h : ExactlyPricedBy e p) : ExactlyPricedBy e (p.append fun _ => OracleProtocolSpec.done) := by
  have run := ExactlyPricedBy.append h fun _ => exactlyPricedBy_done
  rw [List.append_nil] at run
  exact run

/-- **A plain draw of the ledger prices the configured join's vector draw.** The join draws `n`
coefficients as one vector, and nothing when `n` is zero (`Integer.Bridge.drawSpec`). The ledger
lists one plain draw of `n` coefficients, left out when `n` is zero. -/
theorem exactlyPricedBy_drawSpec (site : Ledger.Epoch1.Site) :
    ∀ n, ExactlyPricedBy (lift (Ledger.Epoch1.plainLinear site n)) (Integer.Bridge.drawSpec n)
  | 0 => ExactlyPricedBy.of_length_eq (e := []) rfl exactlyPricedBy_done
  | m + 1 => by
    have draw := exactlyPricedBy_plainLinear site (m + 1) exactlyPricedBy_done
    rw [List.append_nil] at draw
    exact draw

/-- **A draw with one part has one node, or none**, whatever subdraws it records. -/
theorem length_ledgerNodes_lift_sharedDraw (site : Ledger.Epoch1.Site)
    {guard : Ledger.Epoch1.Guard} (groups : List ChallengeGroup)
    (shared : List (Ledger.Epoch1.Subdraw × ℕ)) (priced : guard.priced = true) :
    (ledgerNodes (lift (Ledger.Epoch1.draw site guard [groups] shared))).length =
      if coordinates groups = 0 then 0 else 1 := by
  by_cases zero : coordinates groups = 0 <;>
    simp [Ledger.Epoch1.draw, Ledger.Epoch1.fieldDraw, zero, lift, ledgerNodes,
      Ledger.Full.Event.nodes, Ledger.Epoch1.Event.nodes, Ledger.Epoch1.Squeeze.nodes, priced]

/-- **A draw with one part prices one vector challenge**, whatever subdraws it records. The
subdraws name parts of the vector in Rust's coverage table; the vector is still one draw. -/
theorem exactlyPricedBy_lift_sharedDraw (site : Ledger.Epoch1.Site)
    {guard : Ledger.Epoch1.Guard} (groups : List ChallengeGroup)
    (shared : List (Ledger.Epoch1.Subdraw × ℕ)) (priced : guard.priced = true)
    {es : List Ledger.Full.Event} {rest : OracleProtocolSpec} (h : ExactlyPricedBy es rest) :
    ExactlyPricedBy (lift (Ledger.Epoch1.draw site guard [groups] shared) ++ es)
      (OracleProtocolSpec.challenge (Fin (coordinates groups) → F128) rest) := by
  refine ExactlyPricedBy.challenge ?_ h
  rw [length_ledgerNodes_lift_sharedDraw site groups shared priced, drawWidth_challenge]
  by_cases zero : coordinates groups = 0
  · rw [ite_eq_left zero, ite_eq_left ((subsingleton_vector_iff F128 _).2 zero)]
  · rw [ite_eq_right zero,
      ite_eq_right fun single => zero ((subsingleton_vector_iff F128 _).1 single)]

/-! ### The five stages -/

/-- **The product reads price the configured product rounds.** For each product in registration
order, the prover sends its count and the verifier draws its column-read coefficients
(`Integer.Bridge.productRoundsSpec`). The ledger lists, per product, the absorb of the count, the
advice check and one plain draw of the coefficients.
`crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::read_cycles` -/
theorem productRounds_exactlyPricedBy :
    ∀ products : List (Ledger.Epoch1.Product × Ledger.Epoch1.ProductShape),
      ExactlyPricedBy
        (products.flatMap fun (product, dims) => productReadsEvents product dims.reads)
        (productRoundsSpec (products.map fun x => x.2.reads))
  | [] => exactlyPricedBy_done
  | (product, dims) :: rest => by
    rw [List.flatMap_cons, List.map_cons]
    refine ExactlyPricedBy.message fun _ => ExactlyPricedBy.of_length_eq ?_
      (ExactlyPricedBy.append (exactlyPricedBy_drawSpec (.productReads product) dims.reads)
        fun _ => exactlyPricedBy_append_done (productRounds_exactlyPricedBy rest))
    rw [ledgerNodes_append, ledgerNodes_append]
    rfl

/-- **M's bridge view has the ledger bridge's dimensions**: its record exponent, its number of
gather sources and its number of mirror coefficients. These fix the length of the pointer
certificate vector.
`crates/binary-jolt-verifier/src/bitz/bridge/coverage.rs::RegisteredCoverage::prepare` -/
structure PointerViewMatches {O : OracleBundle} (view : BridgeView O)
    (certificate : PointerCertificateView view) (bridge : BridgePlan) : Prop where
  /-- The record exponent is the bridge's. -/
  logRecords : view.logRecords = bridge.logRecords
  /-- The number of gather sources is the bridge's. -/
  sourceCount : view.sourceCount = bridge.sourceCount
  /-- The number of mirror coefficients is the bridge's. -/
  mirrorCount : certificate.mirrorCount = mirrorDraws bridge.widths

/-- **The pointer certificate's vector has the bridge's coordinates**: the certificate draws and
then the column-read coefficients. -/
theorem coordinates_sharedGroups {O : OracleBundle} {view : BridgeView O}
    {certificate : PointerCertificateView view} {bridge : BridgePlan}
    (same : PointerViewMatches view certificate bridge) :
    coordinates bridge.sharedGroups = pointerDrawCount view certificate + bridge.readCount := by
  simp only [BridgePlan.sharedGroups, BridgePlan.pointerGroups, coordinates_append,
    coordinates_group, GroupKind.len, pointerDrawCount, same.logRecords, same.sourceCount,
    same.mirrorCount]
  omega

/-- **The protocol of M's pointer certificate**: M's record preparation for a reserved M table,
nothing otherwise.
`crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::read_cycles` -/
def pointerGapSpec {O : OracleBundle} (view : BridgeView O)
    (certificate : PointerCertificateView view) : Option BridgePlan → OracleProtocolSpec
  | none => OracleProtocolSpec.done
  | some bridge => recordPreparationProtocolSpec view certificate bridge.readCount

/-- **M's rows price its record preparation.** The coverage contribution is a prover message, so
it takes no row, and the absorb of the coverage has no node. The pointer certificate's draw is
one vector of the certificate and column-read coefficients, as in the protocol.
`crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::read_cycles`,
`:769` (`read_coverage`), `:773` (`prepare`) and `:775` (`column_claim`) -/
theorem pointerCertificateRows_exactlyPricedBy (full : FullShape) {O : OracleBundle}
    (view : BridgeView O) (certificate : PointerCertificateView view)
    (same : ∀ bridge ∈ full.base.reserved, PointerViewMatches view certificate bridge) :
    ExactlyPricedBy (lift (FullShape.pointerCertificateRows full))
      (pointerGapSpec view certificate full.base.reserved) := by
  unfold FullShape.pointerCertificateRows
  cases reserved : full.base.reserved with
  | none => exact exactlyPricedBy_done
  | some bridge =>
    have draw := exactlyPricedBy_lift_sharedDraw .pointerCertificate (guard := .phase 1)
      bridge.sharedGroups ((.recordCoefficients, bridge.sourceCount + 1) ::
        if bridge.readCount = 0 then [] else [(.columnReads, bridge.readCount)]) rfl
      exactlyPricedBy_done
    rw [List.append_nil, coordinates_sharedGroups (same bridge reserved)] at draw
    refine ExactlyPricedBy.message fun _ => ExactlyPricedBy.of_length_eq ?_ draw
    simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rfl

/-- **The protocol of the Xbigint records**: the ledger's exchange when Xbigint has records,
nothing otherwise.
`crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::read_cycles` -/
def bigintGapSpec : Option Ledger.Full.BigintRecords → OracleProtocolSpec
  | none => OracleProtocolSpec.done
  | some records => bigintRecordsProtocolSpec (coordinates records.recordGroups)

/-- **The Xbigint records' rows price their protocol.** -/
theorem bigintGap_exactlyPricedBy :
    ∀ bigint : Option Ledger.Full.BigintRecords,
      ExactlyPricedBy ((bigint.map Ledger.Full.BigintRecords.recordEvents).getD [])
        (bigintGapSpec bigint)
  | none => exactlyPricedBy_done
  | some records => bigintRecords_exactlyPricedBy records

section Segments

variable (full : FullShape) {O : OracleBundle} (view : BridgeView O)
  (certificate : PointerCertificateView view)

/-- **The rows and protocol of each stage between the join and the memory stream.** The rows are
the ledger's rows of the stage (`FullShape.stageRows`). The protocols are those of the configured
join after its batch (`Integer.Bridge.JoinHost.afterBatchSpec`): the crossing weights' vector, the
Xbigint records and the product rounds; the coverage check, which draws nothing; and M's record
preparation. Every other stage has no segment here.
`crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::read_cycles` -/
def gapSegment : Stage → Option (List Ledger.Full.Event × OracleProtocolSpec)
  | .crossingWeights => some (FullShape.stageRows full .crossingWeights,
    Integer.Bridge.drawSpec full.base.crossings.length)
  | .bigintRecords => some (FullShape.stageRows full .bigintRecords, bigintGapSpec full.bigint)
  | .productReads => some (FullShape.stageRows full .productReads,
    productRoundsSpec (full.base.products.map fun x => x.2.reads))
  | .coverage => some (FullShape.stageRows full .coverage, OracleProtocolSpec.done)
  | .pointerCertificate => some (FullShape.stageRows full .pointerCertificate,
    pointerGapSpec view certificate full.base.reserved)
  | _ => none

/-- **The five stages between the join and the memory stream, in Rust's order.**
`crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::read_cycles` -/
def gapStages : List Stage :=
  [.crossingWeights, .bigintRecords, .productReads, .coverage, .pointerCertificate]

/-- **The segments of the five stages, in Rust's order.** -/
def gapSegments : List (List Ledger.Full.Event × OracleProtocolSpec) :=
  gapStages.filterMap (gapSegment full view certificate)

/-- **Each stage between the join and the memory stream is exactly priced by its rows**, when
M's bridge view has the ledger bridge's dimensions. -/
theorem gapSegment_exactlyPricedBy
    (same : ∀ bridge ∈ full.base.reserved, PointerViewMatches view certificate bridge)
    (st : Stage) : ∀ x ∈ gapSegment full view certificate st, ExactlyPricedBy x.1 x.2 := by
  intro x mem
  cases st <;> cases mem
  · exact exactlyPricedBy_drawSpec .straddleWeights full.base.crossings.length
  · exact bigintGap_exactlyPricedBy full.bigint
  · exact productRounds_exactlyPricedBy full.base.products
  · exact ExactlyPricedBy.of_length_eq (e := []) rfl exactlyPricedBy_done
  · exact pointerCertificateRows_exactlyPricedBy full view certificate same

/-- **In stage order, the segments' rows are the rows between the join and the memory stream.** -/
theorem joinGapRows_eq_gapSegments :
    FullShape.joinGapRows full = (gapSegments full view certificate).flatMap Prod.fst := by
  simp only [gapSegments, gapStages, gapSegment, List.filterMap_cons, List.filterMap_nil,
    List.flatMap_cons, List.flatMap_nil, FullShape.stageRows, FullShape.joinGapRows,
    FullShape.cycleCoverageRows, FullShape.pointerCertificateRows, Ledger.Full.lift_append,
    List.append_assoc, List.append_nil]

/-- **The rows between the join and the memory stream price the five stages exactly.** Run the
protocols of the crossing weights, the Xbigint records, the product reads, the coverage check
and M's pointer certificate one after another. The ledger's rows between the join and the
memory stream (`FullShape.joinGapRows`) price that run exactly, when M's bridge view has the
ledger bridge's dimensions.
`crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::read_cycles` -/
theorem joinGapRows_exactlyPricedBy
    (same : ∀ bridge ∈ full.base.reserved, PointerViewMatches view certificate bridge) :
    ExactlyPricedBy (FullShape.joinGapRows full)
      (appendAll ((gapSegments full view certificate).map Prod.snd) OracleProtocolSpec.done) := by
  rw [joinGapRows_eq_gapSegments full view certificate]
  refine exactlyPricedBy_appendAll _ fun x mem => ?_
  obtain ⟨st, -, seg⟩ := List.mem_filterMap.1 mem
  exact gapSegment_exactlyPricedBy full view certificate same st x seg

end Segments

end BinaryJoltQed.Piop.Composition.Full
