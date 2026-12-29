import BinaryJoltQed.Piop.Composition.Full.Spine.AddonDraws
import BinaryJoltQed.Piop.Bigint.Defs.GatherWeight
import BinaryJoltQed.Piop.Composition.Full.KeccakLink.HostInputs
import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.Link.RoutedClaims

/-!
# The `reduce.cycles` endpoints as the inputs of the add-on stages

Each add-on's endpoint record (`ProductReduceEnd`, `KeccakReduceEnd`, `BigintReduceEnd`) holds
lists. The Lean stages that finish them take vectors of fixed length. This file reads each
record into the inputs of its stage.

* A binary product's endpoint gives the point and the reads of `RecordReduction.ReadsHold`.
  This serves both Xgf128 and Zbc. `HostReadsHold` takes $r_{\mathrm{bit}}, r_3, r_5$ and the
  record draw from the host's values at `memory.bytecode`. The committed table stays an
  argument: the verifier never holds it and checks the claims only through the opening.
* A Keccak partition's values and its members' common point give a `KeccakEarlyEndpoint`.
  `hostEarlyEndpoint` builds the partition's early link from the flag link after
  `router.cycles` and the link draw and address at `memory.bytecode`. Its output count is
  that of the cycle layout at $\log T$.
* An Xbigint record's endpoint gives the point and the values of `RecordReduction.terminal`.
  `hostTerminal` takes $r_3$ at `reduce.cycles`, the class draws after `router.cycles`, and
  the membership tensors from these and the registration draws before `spartan.outer`.

The arguments that are not host values are the reductions, the Keccak layout (`KeccakShape`)
and the committed table view. They are fixed by the statement and the shape.

How to read the length premises: each reader takes a proof that a list has the length the stage
expects. The well-formedness predicates of `EndCounts` give these proofs for the products.

## Main definitions

* `listVector`: a list read as a vector of its length.
* `ProductReduceEnd.recordPoint`, `ProductReduceEnd.readValues`, `ProductReduceEnd.ReadsHold`,
  `ProductReduceEnd.HostReadsHold`.
* `earlyMemberCount`, `KeccakReduceEnd.earlyEndpoint`, `KeccakReduceEnd.hostLinkDraws`,
  `KeccakReduceEnd.hostEarlyEndpoint`.
* `BigintRecordDraws.classDraws`, `BigintRegistrationDraws.gatherDraws`.
* `BigintReduceEnd.recordPoint`, `BigintReduceEnd.recordValues`, `BigintReduceEnd.terminal`,
  `BigintReduceEnd.hostTerminal`.

## Main statements

* `ProductReduceEnd.reads_length_of_wellFormed`: a well-formed endpoint has the read count of
  the record reduction.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Spine

open Spec.Full.Epoch1 (Shape)
open Verifier.Transcript (F128)
open Interactive (OracleBundle)
open Integer.Bridge (wordBits)
open BinaryJoltQed.Piop.Binary (BinaryKind)
open Schedule (Addon)
open Ledger.Full (KeccakShape)
open BinaryJoltQed.Piop.Keccak.Link (cornerCapacity)
open Piop.Reduce.Ports.Ported (KeccakLinkValues hostLinkInputs keccakRecordBits
  keccakCycleWidths keccakCycleShape)

variable {O : OracleBundle}

/-- **A list read as a vector**: entry `i` of the list, for a list of length `n`. -/
def listVector {n : ℕ} (l : List F128) (h : l.length = n) : Fin n → F128 :=
  fun i => l.get (Fin.cast h.symm i)

/-- Entry `i` of `listVector` is entry `i` of the list. -/
theorem listVector_apply {n : ℕ} (l : List F128) (h : l.length = n) (i : Fin n) :
    listVector l h i = l.get (Fin.cast h.symm i) :=
  rfl

/-! ## Binary products -/

namespace ProductReduceEnd

variable {logRecords : ℕ} (e : ProductReduceEnd logRecords)

/-- **The endpoint's point over the record cube of a reduction** with the same record
dimension. -/
def recordPoint (R : Piop.Binary.RecordReduction O) (h : R.logRecords = logRecords) :
    Fin R.logRecords → F128 :=
  fun j => e.point (Fin.cast h j)

/-- **The endpoint's reads as a vector** over the reduction's read positions. -/
def readValues (R : Piop.Binary.RecordReduction O) (h : e.reads.length = R.readCount) :
    Fin R.readCount → F128 :=
  listVector e.reads h

/-- The point of the reduction is the endpoint's point. -/
theorem recordPoint_apply (R : Piop.Binary.RecordReduction O) (h : R.logRecords = logRecords)
    (j : Fin R.logRecords) : e.recordPoint R h j = e.point (Fin.cast h j) :=
  rfl

/-- **The record reduction's claims at the endpoint**: each read the endpoint reports is the
read table's extension at the endpoint's point.

How to read the arguments: `data` is the committed table. `bitPoint`, `cyclePoint` and
`writePoint` are $r_{\mathrm{bit}}, r_3, r_5$ of the bytecode draws. `draws` is the record draw
of `memory.bytecode`. `HostReadsHold` reads these four from the host records.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` (`product.finish`) -/
def ReadsHold (R : Piop.Binary.RecordReduction O) (hLog : R.logRecords = logRecords)
    (hReads : e.reads.length = R.readCount) (data : O.Data) (bitPoint : Fin wordBits → F128)
    (cyclePoint writePoint : Fin R.logT → F128) (draws : Fin R.drawCount → F128) : Prop :=
  R.ReadsHold data bitPoint cyclePoint writePoint draws (e.recordPoint R hLog)
    (e.readValues R hReads)

/-- **A well-formed endpoint has the read count of the reduction**, when the reduction has the
placement's digit count and the kind's write flag. -/
theorem reads_length_of_wellFormed {s : Shape} {kind : BinaryKind}
    (R : Piop.Binary.RecordReduction O) (hWell : e.WellFormed s kind)
    (hDigits : s.placement.pointerDigits = some R.digitCount) (hWrites : R.writes = kind.writes) :
    e.reads.length = R.readCount := by
  unfold WellFormed productReadCount at hWell
  rw [hDigits, Option.map_some, Option.some_inj] at hWell
  rw [readCount_eq_productReadCountOf R kind hWrites, hWell]

/-- **The record reduction's claims, with the points and the draw from the host records.**

How to read the premises: `hT` says the reduction's $\log T$ is the shape's. `hDraw` says the
product's record draw has the reduction's draw count. `data` is the committed table. The
verifier never holds it, so no host record carries it. The opening checks the claims.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify`, `:149` (`prepare`) and `:229`
(`finish`) -/
def HostReadsHold {s : Shape} (R : Piop.Binary.RecordReduction O) (kind : BinaryKind)
    (b : AddonBytecodeDraws s) (hT : R.logT = s.core.logT) (hLog : R.logRecords = logRecords)
    (hReads : e.reads.length = R.readCount) (hDraw : (b.recordDraw kind).length = R.drawCount)
    (data : O.Data) : Prop :=
  e.ReadsHold R hLog hReads data b.bitPoint (fun i => b.cyclePoint (Fin.cast hT i))
    (fun i => b.writePoint (Fin.cast hT i)) (listVector _ hDraw)

/-- The host form is the record reduction's claims at the host's points and draw. -/
theorem hostReadsHold_iff {s : Shape} (R : Piop.Binary.RecordReduction O) (kind : BinaryKind)
    (b : AddonBytecodeDraws s) (hT : R.logT = s.core.logT) (hLog : R.logRecords = logRecords)
    (hReads : e.reads.length = R.readCount) (hDraw : (b.recordDraw kind).length = R.drawCount)
    (data : O.Data) :
    e.HostReadsHold R kind b hT hLog hReads hDraw data ↔
      R.ReadsHold data b.bitPoint (fun i => b.cyclePoint (Fin.cast hT i))
        (fun i => b.writePoint (Fin.cast hT i)) (listVector _ hDraw) (e.recordPoint R hLog)
        (e.readValues R hReads) :=
  Iff.rfl

end ProductReduceEnd

/-! ## Keccak partitions -/

/-- **The number of early members of a Keccak partition**: `LinkWeights`, `LinkCount`,
`LinkTable`, `OneHot` and `GroupFlags`. Each ends at the partition's common record endpoint.
`stages/link/keccak_port/link/members.rs::KeccakPortShape::members` -/
def earlyMemberCount : ℕ := 5

namespace KeccakReduceEnd

variable (e : KeccakReduceEnd)

/-- **The point of partition `c`'s early members**: the point of its first member. It is empty
past the end of the list. -/
def partitionPoint (c : ℕ) : List F128 :=
  e.linkPoints.getD (earlyMemberCount * c) []

/-- **Partition `c`'s early link at its endpoint**, from the endpoint record and the partition's
link.

How to read the arguments: `link` is the partition's early link on the committed table.
`hostEarlyEndpoint` builds it from the host records. The premise `h` says the members' point
has one coordinate per record bit.
`crates/binary-jolt-verifier/src/stages/link/keccak/framework.rs::KeccakChain::finish_records` -/
def earlyEndpoint {logT : ℕ} (view : Piop.Reduce.Cycles.SizedTable logT O)
    (c : ℕ) (wire : ℕ)
    (link : Piop.Reduce.Ports.Ported.KeccakEarlyLink O wire (2 ^ logT)
      (256 * 2 ^ view.logCommittedSheets))
    (h : (e.partitionPoint c).length = link.recordBits) :
    Piop.Reduce.Ports.Ported.KeccakEarlyEndpoint view where
  wire := wire
  link := link
  point := listVector (e.partitionPoint c) h
  sent := e.partitionValues.getD c []

/-- The sent outputs of partition `c` are its values in the endpoint record. -/
theorem earlyEndpoint_sent {logT : ℕ}
    (view : Piop.Reduce.Cycles.SizedTable logT O) (c wire : ℕ)
    (link : Piop.Reduce.Ports.Ported.KeccakEarlyLink O wire (2 ^ logT)
      (256 * 2 ^ view.logCommittedSheets))
    (h : (e.partitionPoint c).length = link.recordBits) :
    (e.earlyEndpoint view c wire link h).sent = e.partitionValues.getD c [] :=
  rfl

/-- **The link values of a partition from the host records**: $r_{\mathrm{link}}$,
$\alpha_{\mathrm{lane}}$, the weights, the count and $z_{\mathrm{link}}$ of its flag link after
`router.cycles`, then the address it sends at `memory.bytecode`.
`crates/binary-jolt-verifier/src/statement/keccak.rs::CheckedInputs::keccak_port_link`,
`crates/binary-jolt-verifier/src/stages/link/keccak_port/link.rs::KeccakPortShape::early_members` -/
def hostLinkValues {s : Shape} (flag : KeccakFlagLink) (link : KeccakPartitionLink s) {n : ℕ}
    (h : flag.linkPoint.length = n) : KeccakLinkValues n where
  linkPoint := listVector flag.linkPoint h
  lane := flag.lane
  weightInputs := flag.weights
  count := flag.count
  linkValue := flag.linkValue
  address := link.address

/-- **A partition's link draw over the cycle layout at $\log T$**: the host's draw, with one
`MirrorCoefficients` per cycle chunk. The premise `h` says the draw has the layout's chunk
count, as `MirrorCoefficients::split` checks.
`stages/link/keccak_port/link.rs::KeccakPortShape::parse_link_draws`,
`crates/binary-jolt-verifier/src/stages/link/pointer.rs::MirrorCoefficients::split` -/
def hostLinkDraws {s : Shape} (link : KeccakPartitionLink s)
    (h : link.draw.certificate.length = (keccakCycleWidths s.core.logT).length) :
    Piop.Reduce.Ports.Ported.KeccakEarlyDraws (keccakCycleShape s.core.logT) where
  rho := link.draw.rho
  prefixCoefficient := link.draw.prefixCoefficient
  certificate u := link.draw.certificate.get (Fin.cast h.symm u)

/-- **Partition `c`'s early endpoint, with its link from the host records.**

How to read the premises: `hOn` opens the Keccak gate of `memory.bytecode`. `hFlag` and `hLink`
say the host records list partition `c`. The three length premises say the flag link's point,
the link draw's chunks and the members' point have the layout's lengths.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` (`keccak_port_link`),
`crates/binary-jolt-verifier/src/stages/link/keccak_port/link.rs::KeccakPortShape::finish_link` -/
def hostEarlyEndpoint (s : Shape) (keccak : KeccakShape) (c : Fin keccak.partitions.length)
    (view : Piop.Reduce.Cycles.SizedTable s.core.logT (committedBundle s))
    (cycle : AddonCycleDraws s) (b : BytecodeDraws s)
    (hOn : Addon.xkeccak.enabled s.configuration = true)
    (hFlag : c.val < cycle.keccakFlags.length)
    (hLink : c.val < (Gate.get _ hOn b.keccakLinks).length)
    (hPoint : (cycle.keccakFlags.get ⟨c, hFlag⟩).linkPoint.length =
      keccakRecordBits (cornerCapacity keccak s.records c))
    (hChunks : ((Gate.get _ hOn b.keccakLinks).get ⟨c, hLink⟩).draw.certificate.length =
      (keccakCycleWidths s.core.logT).length)
    (hEnd : (e.partitionPoint c).length = keccakRecordBits (cornerCapacity keccak s.records c)) :
    Piop.Reduce.Ports.Ported.KeccakEarlyEndpoint view :=
  e.earlyEndpoint view c _
    (hostLinkInputs s keccak c view b (hostLinkDraws _ hChunks)
      (hostLinkValues (cycle.keccakFlags.get ⟨c, hFlag⟩)
        ((Gate.get _ hOn b.keccakLinks).get ⟨c, hLink⟩) hPoint)).link hEnd

/-- **The output count of the host's early endpoint is that of the cycle layout at $\log T$.**
`crates/binary-jolt-verifier/src/stages/link/keccak_port/link.rs::KeccakPortShape::link_outputs` -/
theorem hostEarlyEndpoint_wire (s : Shape) (keccak : KeccakShape)
    (c : Fin keccak.partitions.length)
    (view : Piop.Reduce.Cycles.SizedTable s.core.logT (committedBundle s))
    (cycle : AddonCycleDraws s) (b : BytecodeDraws s)
    (hOn : Addon.xkeccak.enabled s.configuration = true)
    (hFlag : c.val < cycle.keccakFlags.length)
    (hLink : c.val < (Gate.get _ hOn b.keccakLinks).length)
    (hPoint : (cycle.keccakFlags.get ⟨c, hFlag⟩).linkPoint.length =
      keccakRecordBits (cornerCapacity keccak s.records c))
    (hChunks : ((Gate.get _ hOn b.keccakLinks).get ⟨c, hLink⟩).draw.certificate.length =
      (keccakCycleWidths s.core.logT).length)
    (hEnd : (e.partitionPoint c).length = keccakRecordBits (cornerCapacity keccak s.records c)) :
    (e.hostEarlyEndpoint s keccak c view cycle b hOn hFlag hLink hPoint hChunks hEnd).wire =
      (keccakCycleShape s.core.logT).wire :=
  rfl

end KeccakReduceEnd

/-! ## Xbigint records -/

/-- **Class `j`'s draws of the `BigintRecord` phase**: its two pushed coefficients, then its own
draws.

How to read the premises: `hWell` gives two pushed coefficients per class. `hTau` and `hMirror`
say the class's point and mirror coefficients have the reduction's lengths.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::RegisteredBigint::prepare` -/
def BigintRecordDraws.classDraws (d : BigintRecordDraws) (hWell : d.WellFormed)
    (j : Fin d.classes.length) (R : Piop.Bigint.RecordReduction O)
    (hTau : (d.classes.get j).tau.length = R.logRecords)
    (hMirror : (d.classes.get j).mirror.length = R.mirrorCount) : Piop.Bigint.ClassDraws R where
  advice := d.pushed.get ⟨j, by
    have h : d.pushed.length = 2 * d.classes.length := hWell
    have := j.isLt
    omega⟩
  imm := d.pushed.get ⟨j + d.classes.length, by
    have h : d.pushed.length = 2 * d.classes.length := hWell
    have := j.isLt
    omega⟩
  coverage := (d.classes.get j).coverage
  tau := listVector _ hTau
  mirror := listVector _ hMirror

/-- **Class `j`'s registration draws**: its point $\tau$ and its two membership coefficients.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::RegisteredBigint::register` -/
def BigintRegistrationDraws.gatherDraws (d : BigintRegistrationDraws) (j : ℕ)
    (hPoint : j < d.points.length) (hMember : j < d.membership.length)
    (R : Piop.Bigint.RecordReduction O) (hTau : (d.points.get ⟨j, hPoint⟩).length = R.logRecords) :
    Piop.Bigint.GatherDraws R where
  tau := listVector _ hTau
  advice := (d.membership.get ⟨j, hMember⟩).advice
  imm := (d.membership.get ⟨j, hMember⟩).imm

namespace BigintReduceEnd

variable (e : BigintReduceEnd)

/-- **Record `j`'s point over the record cube of a reduction.** -/
def recordPoint (j : Fin e.records.length) (R : Piop.Bigint.RecordReduction O)
    (h : (e.records.get j).point.length = R.logRecords) : Fin R.logRecords → F128 :=
  listVector (e.records.get j).point h

/-- **Record `j`'s outputs as a vector** over the reduction's outputs. -/
def recordValues (j : Fin e.records.length) (R : Piop.Bigint.RecordReduction O)
    (h : (e.records.get j).outputs.length = R.outputCount) : Fin R.outputCount → F128 :=
  listVector (e.records.get j).outputs h

/-- **The expected final claim of record `j`'s member** from the endpoint.

How to read the arguments: `cycle` is $r_3$, `draws` the class draws of `router.cycles` and
`membership` the class's membership tensors. `hostTerminal` reads them from the host records.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint_record.rs:289`
(`BigintRecordReduction::terminal`),
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` (`verifier_claims`) -/
def terminal (j : Fin e.records.length) (R : Piop.Bigint.RecordReduction O)
    (hPoint : (e.records.get j).point.length = R.logRecords)
    (hValues : (e.records.get j).outputs.length = R.outputCount) (cycle : Fin R.logT → F128)
    (draws : Piop.Bigint.ClassDraws R)
    (membership : List (Piop.Bigint.MembershipTensor R.logRecords)) : F128 :=
  R.terminal cycle draws membership (e.recordPoint j R hPoint) (e.recordValues j R hValues)

/-- **The expected final claim of record `j`'s member, with every input from the host records.**

How to read it: $r_3$ comes from `reduce.cycles`. Class `j`'s draws come from the end of
`router.cycles`. The membership tensors are `registeredMembership` of class `j`'s registration
draws, its class draws and $r_{\mathrm{bit}}$. Record `j` is class `j`, as Rust zips them.

Why the premises: each says a host list has the length the reduction expects.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` (the zip of records and
classes), `crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs:491` (the membership) -/
def hostTerminal {s : Shape} (j : Fin e.records.length) (R : Piop.Bigint.RecordReduction O)
    (hPoint : (e.records.get j).point.length = R.logRecords)
    (hValues : (e.records.get j).outputs.length = R.outputCount)
    (front : AddonFrontDraws s) (cycle : AddonCycleDraws s) (reduce : AddonReduceDraws s)
    (hT : R.logT = s.core.logT) (hWell : cycle.recordDraws.WellFormed)
    (hClass : j.val < cycle.recordDraws.classes.length)
    (hTau : (cycle.recordDraws.classes.get ⟨j, hClass⟩).tau.length = R.logRecords)
    (hMirror : (cycle.recordDraws.classes.get ⟨j, hClass⟩).mirror.length = R.mirrorCount)
    (hGather : j.val < front.registration.points.length)
    (hMember : j.val < front.registration.membership.length)
    (hGatherTau : (front.registration.points.get ⟨j, hGather⟩).length = R.logRecords) : F128 :=
  let draws := cycle.recordDraws.classDraws hWell ⟨j, hClass⟩ R hTau hMirror
  let gather := front.registration.gatherDraws j hGather hMember R hGatherTau
  e.terminal j R hPoint hValues (fun i => reduce.cyclePoint (Fin.cast hT i)) draws
    (R.registeredMembership gather draws cycle.bitPoint)

end BigintReduceEnd

end BinaryJoltQed.Piop.Composition.Full.Spine
