import Batteries.Tactic.OpenPrivate
import BinaryJoltQed.Piop.Composition.Configured.Proofs.Integer.SparseSound
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Native.Proofs.Outer.Reports
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.PostReport
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.ReadingTransfer
import BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Reserved.Local.AdviceReads
import BinaryJoltQed.Piop.Composition.Proofs.Honest.FlagWeights

/-!
# The reports of the reserved reader fix the sparse endpoints

The suffix after the joint outer batch tests coverage, the advice tensors and the last opening.
Take a reading with one-hot chunks, one-hot pointer digits and class membership. Then each live
record bit of the registered bridge is the bit of the packed record. Coverage then gives the
native endpoints and the advice tensors give the advice endpoints. Every registered endpoint
thus holds on the packed records of the sheets. So the reported sparse outputs are the true
outputs of the sparse members, and the sign-extension claims are zero. The front piece values
also hold at the packed bits.

## Main results

* `record_bits_of`: the live record bits of the reader are the bits of the packed records.
* `endpoints_hold`: the reports give every registered endpoint on the packed records.
* `hosted_outputs`: the reports give every output of the hosted sparse members.
* `signs_zero`: the reports give the sign-extension claims.
* `remaining_holds`: the reports give the remaining claims of the front.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedExtraction.SparseEndpoints

open Interactive Interaction Hosted Integer Integer.Bridge Integer.Records Verifier.Transcript
open CrossingRegistration CrossingRegistration.IntegerHost
open Obligations (ChunksHold)
open Spec.Epoch1 (Instance)
open Reduce.Ports (PortClaimsHold)

section Generic

variable {s : Spec.Epoch1.Shape} {i : Instance s} (k : PackedInput.Input i) (w : s.Sheets)

local notation "reader" => SparseReport.selected k.u k.v k.a
local notation "setup" => FrontPacking.Host.setup k.host
local notation "stage" => CommittedFront.stage (FrontPacking.front k.u k.v k.a)
local notation "plan" => packedPlan k.u.packing

/-- Every live record bit of the bridge at a datum is the bit of the packed record of the sheets.
`crates/binary-jolt-verifier/src/bitz/bridge/reads.rs::SourceId::reads` -/
def RecordBitsAgree (e : (reader).bundle.Data) : Prop :=
  ∀ (rank : Fin (2 ^ k.host.bridge.logRecords)) (op : MOpcode) (index : ℕ),
    (plan).rankRecord rank.val = some (op, index) → ∀ source, MachineProofs.native source →
      ∀ bit : Fin 64, k.host.bridge.recordBit source e rank bit =
        MachineProofs.sourceBit ((plan).recordsOf (k.read w) op index) source bit

/-- The bridge registers the live counts of the packed plan. -/
private theorem census : k.host.bridge.registration.placement.counts = (plan).layout.counts :=
  k.host.commitment.counts.trans (funext fun op => k.u.live op)

/-- The bridge registers the record tiles of the packed plan. -/
private theorem bridge_tiles :
    k.host.bridge.registration.placement.tiles = recordTiles (plan).layout.counts := by
  have tiles := k.host.bridge.registration.placement.admitted
  rw [census k] at tiles
  exact tiles.2.2.2.trans (canonicalTiles_eq_recordTiles _ tiles.1)

/-- The bridge's live records are the live records of the packed plan. -/
private theorem bridge_live :
    k.host.bridge.live = (MOpcode.all.map (plan).layout.counts).sum := by
  rw [k.host.bridge.live_eq, census k]

variable {k w}

/- Local notations do not reach the types of section variables, so these types spell them out. -/
variable (split : (k.u.front k.v k.a).stage.Split)
    (x : SparseOutput (k.u.front k.v k.a).stage.Stage
      ((k.u.front k.v k.a).stage.sparseShape split).drawCount)
    (output : HostOutput (outerShape (FrontPacking.Host.setup k.host).bridge.logT)
      (Prologue.ofSparse (SparseReport.selected k.u k.v k.a).queries split x).batch.shapes)
    {e : (SparseReport.selected k.u k.v k.a).bundle.Data} (bits : RecordBitsAgree k w e)
    (original : (SparseReport.selected k.u k.v k.a).queries.original.f e = k.read w)

/- Quotation precheck cannot check field projections on parenthesized terms. These notations
therefore apply the projection functions by name. -/
local notation "sparse" => Prologue.ofSparse (SparseReport.Reader.queries (reader)) split x
local notation "claims" => FrontResult.endpoints
  (Prologue.finish (sparse) (logT := BridgeView.logT (FrontSetup.bridge (setup))) output)
local notation "records" => ConfiguredLayout.recordsOf (plan) (k.read w)

include bits in
/-- **Coverage gives the native endpoints.** Each live bit that an endpoint weighs is the bit
of the packed record.
`crates/binary-jolt-verifier/src/bitz/bridge/coverage.rs::RegisteredCoverage::register` -/
theorem native_hold
    (covered : let v := ((setup).rebind split x output).order.registeredView
      (v.registration.endpointValues, e) ∈ coverageInputLanguage v) :
    ∀ c ∈ (claims).native, c.value = c.evaluate (plan) (records) := by
  let reb := (setup).rebind split x output
  refine ((coverage_input_of_endpoints (setup).bridge reb.plan (plan) (claims) reb.order e
    (records) (bridge_tiles k) (bridge_live k) ?_).mp covered).2
  intro endpoint rank active claim index found bit used
  obtain ⟨allowed, same⟩ := endpoint_source (stage) split _ (sparse).draws (sparse).batch
    (nativeShape := outerShape (setup).bridge.logT) output claim ((claims).native.get_mem endpoint)
    (reb.plan.source (reb.order.index endpoint)) (reb.order.source endpoint)
    ((records) claim.opcode index) index bit used
  exact (bits rank claim.opcode index found _ allowed bit).trans same

include original in
/-- **The advice tensors give the advice endpoints.** Each advice claim reads the packed advice
words of the sheets.
`crates/binary-jolt-verifier/src/bitz/front.rs::advice_claims` -/
theorem advice_hold
    (tensors : let reb := (setup).rebind split x output
      let v := reb.order.registeredView
      PortClaimsHold (committedTable v) e
        (reb.layout.front.endpoints.advice.map
          (reb.layout.physical.adviceClaim (committedTable v)))) :
    ∀ c ∈ (claims).advice, c.value = c.evaluate (plan) (records) := by
  let reb := (setup).rebind split x output
  let v := reb.order.registeredView
  have physical : reb.layout.physical = k.u.physical := by
    change physicalAt k.host.placed.frame k.u.integer (packedPlan k.u.packing) = k.u.physical
    rw [k.host.same, k.u.physical_eq]
  have sheets : v.pointer.committedSheetsLog = k.u.packing.placement.logSheets :=
    k.host.placed.sheets.trans ((congrArg
      (fun f : Spec.Epoch1.PlacedHeader => f.placement.logSheets) k.host.same).trans
        k.u.sheets.symm)
  intro claim mem
  have tensor := tensors _ (List.mem_map.mpr ⟨claim, mem, rfl⟩)
  rw [physical] at tensor
  have reads := ReservedCompleteness.LocalAdvice.reads_advice k.u k.v (view := v)
    (read := (reader).queries.original.f) k.host.commitment.traceLength sheets k.selected.flat e
  rw [original] at reads
  exact tensor.symm.trans (advice_endpoint_tensor_eq reads (stage) split _ (sparse).draws
    (sparse).batch (nativeShape := outerShape (setup).bridge.logT) output claim mem)

include bits original in
/-- **The reports give every registered endpoint.** Coverage gives the native endpoints and the
advice tensors give the advice endpoints. -/
theorem endpoints_hold (facts : PostReport.Facts k split x output e) :
    (claims).Holds (plan) (records) := by
  intro c mem
  rcases List.mem_append.mp mem with native | advice
  · exact native_hold split x output bits facts.2.1 c native
  · exact advice_hold split x output original facts.2.2.1 c advice

include bits original in
/-- The reports give the front piece values, the block member outputs and the sign claims. -/
private theorem report_parts (facts : PostReport.Facts k split x output e) :
    (∀ piece, ((stage).sources.kind piece).IsDecoder = false →
      split.values.1 piece = ∑ bit, (stage).catalogue.binding.weight
        ((stage).originalWeight split) piece bit *
          bitValue ((stage).bits ((reader).queries.extend e).1 bit)) ∧
    (∀ j : Fin (sparse).batch.shapes.length,
      j.val < (sparseBlocks ((stage).sparseShape split)).length →
        output.2.2.2.1 j = ((sparse).batch.members j).outputs ((reader).queries.extend e)
          (tailPoint ((sparse).batch.shapes.get j).windowLength output.1)) ∧
      ∀ c ∈ ((stage).sparseShape split).signExtensionClaims ((stage).sourcesForSparse
        ((stage).sparseShape split) ((reader).queries.extend e)) (sparse).draws, c = 0 :=
  (registered_endpoints_exact (stage) ((reader).queries.extend e) _
    ((stage).sparseInput split) (sparse).draws (sparse).batch (outerShape (setup).bridge.logT)
    output split rfl (sparse).represents).mp (by
      change (claims).Holds (plan) ((plan).recordsOf ((reader).queries.original.f e))
      rw [original]
      exact endpoints_hold split x output bits original facts)

include bits original in
/-- **The reports give the remaining claims of the front.** Coverage gives each front piece
value at the packed bits. The committed front carries no other claim.
`crates/binary-jolt-verifier/src/bitz/front.rs::verify_arithmetic_stream` -/
theorem remaining_holds (facts : PostReport.Facts k split x output e) (earlier : (stage).Stage) :
    (stage).remaining split earlier ((reader).queries.extend e) :=
  Configured.SparseSound.remaining_of_values (stage) split _
    (report_parts split x output bits original facts).1 earlier trivial

include bits original in
/-- **The reports give every output of the hosted sparse members.** The endpoints give the
outputs of the block members. The last opening gives the output of the auxiliary member.
`crates/binary-jolt-verifier/src/verifier/outer.rs::verify_outer_stream` -/
theorem hosted_outputs (facts : PostReport.Facts k split x output e) :
    ∀ j, output.2.2.2.1 j = ((sparse).batch.members j).outputs ((reader).queries.extend e)
      (tailPoint ((sparse).batch.shapes.get j).windowLength output.1) := by
  intro j
  by_cases inside : j.val < (sparseBlocks ((stage).sparseShape split)).length
  · exact (report_parts split x output bits original facts).2.1 j inside
  let reb := (setup).rebind split x output
  let physical := physicalAt (setup).placed.frame (setup).reservation (stage).plan
  refine Configured.PhysicalSparse.auxiliary_output_eq (stage) split ((reader).queries.extend e)
    (sparse).draws (sparse).batch (sparse).represents
    (Configured.PhysicalSparse.columns (setup).bridge physical e)
    (s := outerShape (setup).bridge.logT) output ?_
    (ReservedNative.OuterReports.pending_opening_holds (setup) split x output e facts.2.2.2)
    j inside
  refine Configured.PhysicalSparse.endpoints (setup).bridge physical e reb.order facts.2.1
    ?_ (Configured.PhysicalSparse.unrouted (stage) split (sparse).draws (sparse).batch output)
  intro c hc
  exact (facts.2.2.1 _ (List.mem_map.mpr ⟨c, hc, rfl⟩)).symm

include bits original in
/-- **The reports give the sign-extension claims.**
`crates/binary-jolt-verifier/src/bitz/sparse.rs::SparsePrologue::register` -/
theorem signs_zero (facts : PostReport.Facts k split x output e) :
    ∀ c ∈ ((stage).sparseShape split).signExtensionClaims
      ((stage).sourcesForSparse ((stage).sparseShape split) ((reader).queries.extend e))
        (sparse).draws, c = 0 :=
  (report_parts split x output bits original facts).2.2

end Generic

section Reading

variable {s : Spec.Epoch1.Shape} {on : s.placement.integer ≠ none} {cursor : Integer.LaneCursor}
    {π : ℕ → ℕ} {i : Instance s}
    {w : s.Sheets} (chunks : ChunksHold i w)

include chunks in
/-- **A live record bit of the reader is the bit of the packed record.** The reading reads the
packed records by `reading_record`. Its pointer selects the cycle of each record.
`crates/binary-jolt-verifier/src/bitz/bridge/reads.rs::SourceId::reads` -/
theorem record_bits (r : ReaderReading on cursor π i w) (pointers : r.1.Pointers)
    (member : r.1.Membership) :
    RecordBitsAgree (PublicVerifier.input on i cursor) w r.1.data := by
  let k := PublicVerifier.input on i cursor
  intro rank op index found source allowed bit
  change (readerBridge on cursor i π).recordBit source r.1.data rank bit = _
  obtain ⟨positions, selected, advice⟩ := reader_premises on cursor π i w chunks r
  have lookup :
      (readerBridge on cursor i π).registration.placement.recordAt rank = some (op, index) := by
    refine Eq.trans ?_ found
    unfold Bridge.RecordPlacement.recordAt ConfiguredLayout.rankRecord readerBridge
    rw [bridge_tiles k]
  have atRank : k.u.packing.placement.atRank rank.val = some (op, index) := by
    have found := lookup
    unfold Bridge.RecordPlacement.recordAt readerBridge at found
    rw [k.host.bridge.registration.placement.admitted.2.2.2, k.host.commitment.counts] at found
    exact found
  have live := (index_lt_counts_of_atRank k.u.packing.placement atRank).trans_eq (k.u.live op)
  have record := reading_record k.host.commitment (k.u.admitted k.v) r.1.witness r.1.data
    pointers positions selected member advice op index live
  rw [MachineProofs.recordBit_eq_sourceBit r.1.witness pointers positions lookup source allowed bit]
  exact congrArg (fun x => MachineProofs.sourceBit x source bit)
    (record.trans (congrArg (fun d => (packedPlan k.u.packing).recordsOf d op index) r.2.1))

include chunks in
/-- **The live record bits agree at every datum with the original sheets.** Each such datum is
the datum of a reading by `reading_at`. Its bits are the packed bits by `record_bits`. -/
theorem record_bits_of (hot : ∀ r : ReaderReading on cursor π i w, r.1.Pointers)
    (member : ∀ r : ReaderReading on cursor π i w, r.1.Membership)
    (e : (let k := PublicVerifier.input on i cursor; SparseReport.selected k.u k.v k.a).bundle.Data)
    (original : (let k := PublicVerifier.input on i cursor;
      SparseReport.selected k.u k.v k.a).queries.original.f e =
        (PublicVerifier.input on i cursor).read w) :
    RecordBitsAgree (PublicVerifier.input on i cursor) w e := by
  obtain ⟨r, rfl⟩ := reading_at on cursor π i w e original
  exact record_bits chunks r (hot r) (member r)

end Reading

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedExtraction.SparseEndpoints
