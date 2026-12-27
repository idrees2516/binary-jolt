import BinaryJoltQed.Piop.Composition.Full.Program.DecodedReplay
import BinaryJoltQed.Piop.Router.Slots.Proofs.GatherSoundness

/-!
# The committed sheet identities as stage certificates

`CommittedIdentities` cannot hold at raw acceptance. A cheating prover passes the checks with
false identities after a bad challenge. So this module states the identities the way every
other stage result is stated here. Each group of facts gets a soundness certificate
(`Router.Slots.Checked`) on one verifier script. Its claim is the group. Its error is the error
of the stage that checks the group.

A certificate with claim `S` says the following. If `S` is false, the script accepts only after a
bad challenge. Each challenge is bad with probability at most its error.

## The groups and their stages

The groups follow the conjuncts of `CommittedIdentities`, in the order of their dependencies.

* `chunks`: the chunk columns are one-hot. The reduction and opening batches check them.
* `bytecode`: the entry PC and the halting final row. The committed bytecode read checks them,
  with the halt term at the final PC.
* `slotCycle`: the key links, the crossing values and the coverage identity. The slot and cycle
  batches check them.
* `lanes`: the lane rows. The outer batch checks their residuals.
* `memory`: the outputs, the protected words and the base bounds. The RAM read and value stages
  check them, from the initial image that the image batch certifies.
* `integer`: the integer clause. The BitZ bridge checks it.

Each group's certificate may assume the groups before it. A run with false identities fails a
first group. That group's certificate then bounds the run. So the certificates compose with the
sum of their errors (`IdentityCertificates.identities`).

## Main definitions

* `CommittedChunksHold`, `CommittedBytecodeHolds`, `CommittedSlotCycleHolds`,
  `CommittedLanesHold`, `CommittedMemoryHolds`, `CommittedIntegerHolds`: the groups.
* `IdentityGroup`: the six groups, as an index for the errors.
* `IdentityCertificates`: one certificate per group, on one script.
* `SourceIdentityCertificates`: the certificates at the rows of an encoded source.

## Main statements

* `checked_of_error_le`: a certificate holds at any larger error.
* `committedIdentities_of_groups`: the six groups give `CommittedIdentities`.
* `IdentityCertificates.identities`: the certificates give one certificate for
  `CommittedIdentities`, at the sum of the errors.
* `SourceIdentityCertificates.identities`: the same at the rows of an encoded source.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Program

open scoped ENNReal
open Interactive Interaction OracleComp PFunctor FreeM
open BinaryJoltQed.Constraints.Run.Epoch1 (scanPairs OutputsAgree ProtectionHolds LaneRowsHold)
open BinaryJoltQed.Piop.Integer (IntegerEquationsHold)
open BinaryJoltQed.Piop.Integer.Bridge (ArithmeticWitness BridgeView MembershipHolds
  ParityCoverage)
open BinaryJoltQed.Piop.Integer.Records (MOpcode PrologueInput mLayout_residualBounded)
open BinaryJoltQed.Piop.Straddle (TableKeyLinkAt ValueReads ValueHolds CoverageHolds)
open BinaryJoltQed.Protocol.Layout (balancedWidths)
open BinaryJoltQed.Protocol.Tables (PublicRows logKBytecode logKRam ofBool)
open BinaryJoltQed.Rv64i (Window)
open BinaryJoltQed.Spec (pointerIndicators)
open BinaryJoltQed.Spec.Epoch1 (PlacedHeader)
open BinaryJoltQed.Spec.Full.Epoch1 (Frame ValidMetadata Shape CommittedSource AdviceBytes
  memoryOf)
open BinaryJoltQed.Verifier.Transcript (F128)
open Router.Slots (Checked Errors)

/-! ### The groups of facts -/

section Groups

variable (f : PlacedHeader) (P : PublicRows (logKRam f.widths) (logKBytecode f.widths))
  (W : Window (2 ^ logKRam f.widths)) (panic : Bool) (protectedWords : List (ℕ × ℕ))
  (sheets : f.Sheets)

/-- **The chunk columns are one-hot.** In the trace sheet, each chunk of every cycle selects
exactly one value. It is the first conjunct of `CommittedIdentities`.
`crates/binary-jolt-verifier/src/verifier/reduce.rs::verify_stream`,
`crates/binary-jolt-verifier/src/verifier/openings.rs::verify_stream` -/
def CommittedChunksHold : Prop :=
  let B := sheets ⟨0, Nat.two_pow_pos _⟩
  Protocol.ChunksOneHot f.widths fun j c => (ofBool (B j c) : F128)

/-- **The bytecode facts.** The first cycle starts at the entry PC. The final row of `P` is a
valid halt for the panic flag. These are the second and third conjuncts of `CommittedIdentities`.

For a committed key, the address sumcheck of the bytecode read checks the halt at the final PC.
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::batch_from_points`,
`stages/memory/bytecode/bytecode_read.rs::BytecodeReadAddress::with_halt_check` -/
def CommittedBytecodeHolds : Prop :=
  let B := sheets ⟨0, Nat.two_pow_pos _⟩
  Protocol.EntryPc f.widths (fun j c => (ofBool (B j c) : F128)) P ∧
  (∀ k, P.finalRow = some k → P.valid k = true ∧
    Protocol.Configured.SelectsVariant f.registration.configuration f.widths P k
      (Protocol.haltVariant panic) ∧
    (P.imm k).setWidth 32 = 0#32 ∧
    Protocol.registerXor (P.rs1Ra k) = Protocol.registerXor (P.rs2Ra k))

/-- **The slot and cycle facts.** The crossing records agree with the trace in keys and values.
Every crossing cycle is covered exactly once. These are the eighth to tenth conjuncts of
`CommittedIdentities`.
`crates/binary-jolt-verifier/src/stages/router/slots/verify.rs::from_upstream_with_routes`,
`crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::read_cycles` -/
def CommittedSlotCycleHolds : Prop :=
  let B := sheets ⟨0, Nat.two_pow_pos _⟩
  let tables := f.decodeTable sheets
  let rows := (tables .load).live ++ (tables .store).live
  let cycles := fun n => (committedRowAt f P sheets (Fin.ofNat _ n)).1
  let selector := fun n => (committedRowAt f P sheets (Fin.ofNat _ n)).2
  (∀ family α x u, TableKeyLinkAt f.logT (tables family) (fun n => (cycles n).key) α x u) ∧
  (∀ family, ∃ view v,
    ValueReads (tables family) view cycles (scanPairs B f.widths P rows (tables family)) v ∧
    ValueHolds (tables family) view v) ∧
  CoverageHolds F128 f.logT selector [(tables .load).records, (tables .store).records]

/-- **The lane rows hold.** Every cycle's lane witness satisfies all 64 lane rows. The lowest
address of the window `W` anchors the base words. It is the sixth conjunct of
`CommittedIdentities`.
`crates/binary-jolt-verifier/src/verifier/outer.rs::verify_outer_stream` -/
def CommittedLanesHold : Prop :=
  let B := sheets ⟨0, Nat.two_pow_pos _⟩
  let tables := f.decodeTable sheets
  let rows := (tables .load).live ++ (tables .store).live
  LaneRowsHold f.registration.configuration f.widths (fun j c => (ofBool (B j c) : F128)) rows P
    W.lowestAddress

/-- **The memory facts.** The final RAM matches the public outputs. No store changes a
protected word. Every crossing row's base word lies below the RAM bound. These are the fourth,
fifth and seventh conjuncts of `CommittedIdentities`.

The RAM history starts from the initial RAM of the rows `P`. For an encoded source that is the
source image. The image batch certifies the claim that carries it
(`readThenImage_initialImage_round_by_round_sound`).
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify`,
`crates/binary-jolt-verifier/src/stages/memory/value/verify.rs::from_upstream_with_evaluators`,
`:189` (`checked_ram_initial_image`) -/
def CommittedMemoryHolds : Prop :=
  let B := sheets ⟨0, Nat.two_pow_pos _⟩
  let bits := fun j c => (ofBool (B j c) : F128)
  let tables := f.decodeTable sheets
  let rows := (tables .load).live ++ (tables .store).live
  OutputsAgree f.widths bits rows P ∧
  ProtectionHolds f.widths bits rows P protectedWords ∧
  (∀ family, ∀ g < (tables family).census.live,
    ((tables family).row g).baseWord + 1 < 2 ^ logKRam f.widths)

/-- **The integer clause**, the last conjunct of `CommittedIdentities`. With an M reservation,
one bridge datum satisfies the reserved table's relations. With no reservation and M enabled,
every Advice fetch of the native trace is zero. The text is that of `CommittedIdentities`.
`crates/binary-jolt-verifier/src/bitz/prepared.rs::PreparedInteger::prepare` -/
def CommittedIntegerHolds : Prop :=
  let B := sheets ⟨0, Nat.two_pow_pos _⟩
  match f.placement.integer with
  | some m =>
    ∃ (O : OracleBundle) (v : BridgeView O) (d : O.Data)
        (witness : ArithmeticWitness v) (input : PrologueInput witness.sparse),
      v.logT = f.logT ∧ v.admitted.widths = f.widths ∧
      v.bytecode.configuration = f.registration.configuration ∧ HEq v.bytecode.pub P ∧
      v.pointer.committedSheetsLog = f.placement.logSheets ∧
      (∀ j c, v.pointer.cell d j c =
        BinaryJoltQed.Piop.Composition.Epoch1.Original.cell f sheets j.val c.val) ∧
      v.registration.placement.counts = (fun op => f.header.integerCount (MOpcode.index op)) ∧
      (∀ op, witness.layout.capacities op = f.placement.integerCapacity (MOpcode.index op)) ∧
      IntegerEquationsHold (witness.layout.toIntegerSystem
        (mLayout_residualBounded _ witness.admitted))
        (witness.layout.logicalVector (witness.live d)) ∧
      witness.sparse.SparseRelationsHold input (witness.sources d) ∧
      v.registration.placement.ranks = m.ranks ∧
      List.ofFn v.pointer.width = balancedWidths f.logT m.pointerChunks ∧
      v.pointer.OneHot v.live d ∧ ParityCoverage v d ∧ MembershipHolds v d ∧
      let ws := balancedWidths f.logT m.pointerChunks
      let spans := Piop.Integer.Records.recordSpans m.ranks (pointerIndicators ws).flatten.length
      let rects := f.placement.rects.drop (f.placement.rects.length - spans.length)
      v.pointer.spans = (spans.zip rects).map (fun (s, r) =>
        ⟨s.first, s.logRecords, s.offset, s.logWidth, r.row, r.column, r.logColumns⟩)
  | none =>
    f.registration.configuration.m = true →
    ∃ (a : Verifier.Admitted) (native : Piop.Memory.Bytecode.NativeConfiguration a)
        (dim : a.logT = f.logT),
      a.widths = f.widths ∧ native.configuration = f.registration.configuration ∧
      HEq native.pub P ∧
      let trace : Piop.BitTable a := fun j => B (Fin.cast (congrArg (2 ^ ·) dim) j)
      ∀ j, Protocol.Tables.fetch a.widths (Piop.fieldTable trace)
        (Piop.Memory.Bytecode.adviceRowTable native) j = 0

/-- **The six groups give the committed identities.** The groups are a regrouping of the
conjuncts of `CommittedIdentities`, so this is a reordering of the facts. -/
theorem committedIdentities_of_groups (chunks : CommittedChunksHold f sheets)
    (bytecode : CommittedBytecodeHolds f P panic sheets)
    (slotCycle : CommittedSlotCycleHolds f P sheets) (lanes : CommittedLanesHold f P W sheets)
    (memory : CommittedMemoryHolds f P protectedWords sheets)
    (integer : CommittedIntegerHolds f P sheets) :
    CommittedIdentities f P W panic protectedWords sheets :=
  ⟨chunks, bytecode.1, bytecode.2, memory.1, memory.2.1, lanes, memory.2.2, slotCycle.1,
    slotCycle.2.1, slotCycle.2.2, integer⟩

end Groups

/-! ### Errors and certificates -/

/-- **The six groups of the committed identities.** They index the stage errors. -/
inductive IdentityGroup
  | chunks
  | bytecode
  | slotCycle
  | lanes
  | memory
  | integer
  deriving DecidableEq

instance : Fintype IdentityGroup where
  elems := {.chunks, .bytecode, .slotCycle, .lanes, .memory, .integer}
  complete g := by cases g <;> simp

universe u in
/-- A tree stays a tree at any larger error. -/
private def raiseTree {P : PFunctor.{u, 0}} {roles : PFunctor.Lens P rolePoly0} :
    {p : FreeM P Unit} → {state : Prop} → {accepts : Generic.Transcript roles p → Prop} →
    {draw : QueryImpl (challengeSpec roles p) ProbComp} →
    {ε ε' : ChallengeNode roles p → ℝ≥0∞} → (∀ n, ε n ≤ ε' n) →
    RBRSoundnessTree roles p state accepts draw ε → RBRSoundnessTree roles p state accepts draw ε'
  | _, _, _, _, _, _, _, .done hfull => .done hfull
  | _, _, _, _, _, _, le, .proverMove hsender nextState hmove k =>
      .proverMove hsender nextState hmove fun x => raiseTree (fun _ => le _) (k x)
  | _, _, _, _, _, _, le, .challenge hrec nextState hbound k =>
      .challenge hrec nextState (fun h => (hbound h).trans (le _)) fun ch =>
        raiseTree (fun _ => le _) (k ch)

variable {O M : OracleBundle} {A : Type} {p : OracleProtocolSpec} [Choreo.HasUniformChallenges p]

/-- **A certificate holds at any larger error.** If a bad challenge has probability at most
`err`, it has probability at most any larger `err'`. -/
theorem checked_of_error_le {s : Choreo .oracle (.base O) M Unit Unit A p} {d : O.Data}
    {state : Prop} {post : A → M.Data → Prop} {err err' : Errors p}
    (cert : Checked s d state post err) (le : ∀ n, err n ≤ err' n) :
    Checked s d state post err' := by
  obtain ⟨tree⟩ := cert
  exact ⟨raiseTree le tree⟩

/-- **The sum of the stage errors.** At each challenge it adds the six groups' errors. -/
def totalIdentityError (err : IdentityGroup → Errors p) : Errors p :=
  fun n => ∑ g, err g n

omit [Choreo.HasUniformChallenges p] in
/-- **Each group's error is at most the sum.** The errors are nonnegative. -/
theorem le_totalIdentityError (err : IdentityGroup → Errors p) (g : IdentityGroup)
    (n : ChallengeNode oracleRoles p) : err g n ≤ totalIdentityError err n :=
  Finset.single_le_sum (f := fun g => err g n) (fun _ _ => by simp) (Finset.mem_univ g)

/-- **One certificate per group of the committed identities.** All six are on the script
`script` at the committed data `d`, with the output test `post`. The certificate of group `g`
has the error `err g`, the error of the stage that checks `g`. Each may assume the groups
before it.

Read a field as follows. If its group is false and the earlier groups hold, `script` accepts
with `post` true only after a bad challenge.

For the full verifier, `script` is `fullRemaining` at the default route and `post` is `True`.
No field is proved for that script yet. Each one is the claim of a stage of the schedule.
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
structure IdentityCertificates (script : Choreo .oracle (.base O) M Unit Unit A p) (d : O.Data)
    (post : A → M.Data → Prop) (err : IdentityGroup → Errors p) (f : PlacedHeader)
    (P : PublicRows (logKRam f.widths) (logKBytecode f.widths))
    (W : Window (2 ^ logKRam f.widths)) (panic : Bool) (protectedWords : List (ℕ × ℕ))
    (sheets : f.Sheets) : Prop where
  /-- The reduction and opening batches reject chunk columns that are not one-hot. -/
  chunks : Checked script d (CommittedChunksHold f sheets) post (err .chunks)
  /-- The committed bytecode read rejects a wrong entry PC or a final row that does not halt. -/
  bytecode : CommittedChunksHold f sheets →
    Checked script d (CommittedBytecodeHolds f P panic sheets) post (err .bytecode)
  /-- The slot and cycle batches reject false key links, values or coverage. -/
  slotCycle : CommittedChunksHold f sheets → CommittedBytecodeHolds f P panic sheets →
    Checked script d (CommittedSlotCycleHolds f P sheets) post (err .slotCycle)
  /-- The outer batch rejects false lane rows. -/
  lanes : CommittedChunksHold f sheets → CommittedBytecodeHolds f P panic sheets →
    CommittedSlotCycleHolds f P sheets →
    Checked script d (CommittedLanesHold f P W sheets) post (err .lanes)
  /-- The RAM read, value and image stages reject false outputs, protection or base bounds. -/
  memory : CommittedChunksHold f sheets → CommittedBytecodeHolds f P panic sheets →
    CommittedSlotCycleHolds f P sheets → CommittedLanesHold f P W sheets →
    Checked script d (CommittedMemoryHolds f P protectedWords sheets) post (err .memory)
  /-- The BitZ bridge rejects a false integer clause. -/
  integer : CommittedChunksHold f sheets → CommittedBytecodeHolds f P panic sheets →
    CommittedSlotCycleHolds f P sheets → CommittedLanesHold f P W sheets →
    CommittedMemoryHolds f P protectedWords sheets →
    Checked script d (CommittedIntegerHolds f P sheets) post (err .integer)

/-- **The certificates establish the committed identities, at the sum of the stage errors.** If
`CommittedIdentities` is false, `script` accepts with `post` true only after a bad challenge. A
challenge is bad with probability at most the sum of the six groups' errors.

How the proof goes: a run with false identities fails a first group. The earlier groups hold,
so that group's certificate applies. Its error is at most the sum. -/
theorem IdentityCertificates.identities {script : Choreo .oracle (.base O) M Unit Unit A p}
    {d : O.Data} {post : A → M.Data → Prop} {err : IdentityGroup → Errors p} {f : PlacedHeader}
    {P : PublicRows (logKRam f.widths) (logKBytecode f.widths)}
    {W : Window (2 ^ logKRam f.widths)} {panic : Bool} {protectedWords : List (ℕ × ℕ)}
    {sheets : f.Sheets}
    (certs : IdentityCertificates script d post err f P W panic protectedWords sheets) :
    Checked script d (CommittedIdentities f P W panic protectedWords sheets) post
      (totalIdentityError err) := by
  have raise : ∀ g {S : Prop}, Checked script d S post (err g) →
      Checked script d S post (totalIdentityError err) :=
    fun g _ cert => checked_of_error_le cert (le_totalIdentityError err g)
  have fails : ∀ {S : Prop}, ¬ S → Checked script d S post (totalIdentityError err) →
      Checked script d (CommittedIdentities f P W panic protectedWords sheets) post
        (totalIdentityError err) :=
    fun hn cert => cert.weaken (fun h => (hn h).elim) fun _ _ h => h
  by_cases c : CommittedChunksHold f sheets
  swap
  · exact fails c (raise _ certs.chunks)
  by_cases b : CommittedBytecodeHolds f P panic sheets
  swap
  · exact fails b (raise _ (certs.bytecode c))
  by_cases sc : CommittedSlotCycleHolds f P sheets
  swap
  · exact fails sc (raise _ (certs.slotCycle c b))
  by_cases l : CommittedLanesHold f P W sheets
  swap
  · exact fails l (raise _ (certs.lanes c b sc))
  by_cases m : CommittedMemoryHolds f P protectedWords sheets
  swap
  · exact fails m (raise _ (certs.memory c b sc l))
  exact (raise _ (certs.integer c b sc l m)).weaken
    (committedIdentities_of_groups f P W panic protectedWords sheets c b sc l m) fun _ _ h => h

/-! ### At the rows of an encoded source -/

/-- **The certificates at the rows of an encoded source.** The rows are the frame's selected
rows for the read rows `pub`, at the source's initial memory. The window is the frame's. These
are the rows and window at which `IdentitiesOnAccept` states the identities.

Why the initial memory is the source's: the image batch certifies that the RAM checks read the
source image (`readThenImage_initialImage_round_by_round_sound`).
`crates/binary-jolt-verifier/src/stages/memory/image/verify.rs::verify_stream` -/
def SourceIdentityCertificates {s : Shape} (script : Choreo .oracle (.base O) M Unit Unit A p)
    (d : O.Data) (post : A → M.Data → Prop) (err : IdentityGroup → Errors p)
    (f : PlacedHeader) (frame : Frame) (bytes : AdviceBytes s.adviceRegion)
    {key : ValidMetadata s.configuration} (names : key.toProgramMetadata = frame.metadata)
    (ram : frame.logKRam = logKRam f.widths) (bytecode : frame.logKBytecode = logKBytecode f.widths)
    (source : CommittedSource (Full.fullSet s.configuration)) (pub : PublicRows 0 key.logKBytecode)
    (sheets : f.Sheets) : Prop :=
  IdentityCertificates script d post err f
    (selectedFrameRows frame names ram bytecode pub (memoryOf s.adviceRegion source.imageWord bytes))
    (selectedFrameWindow frame s.configuration ram) frame.panic frame.protectedWords sheets

/-- **The certificates establish the identities at the rows of an encoded source.** It is
`IdentityCertificates.identities` at the rows and window of `SourceIdentityCertificates`. -/
theorem SourceIdentityCertificates.identities {s : Shape}
    {script : Choreo .oracle (.base O) M Unit Unit A p} {d : O.Data} {post : A → M.Data → Prop}
    {err : IdentityGroup → Errors p} {f : PlacedHeader} {frame : Frame}
    {bytes : AdviceBytes s.adviceRegion} {key : ValidMetadata s.configuration}
    {names : key.toProgramMetadata = frame.metadata} {ram : frame.logKRam = logKRam f.widths}
    {bytecode : frame.logKBytecode = logKBytecode f.widths}
    {source : CommittedSource (Full.fullSet s.configuration)} {pub : PublicRows 0 key.logKBytecode}
    {sheets : f.Sheets}
    (certs : SourceIdentityCertificates script d post err f frame bytes names ram bytecode source
      pub sheets) :
    Checked script d
      (CommittedIdentities f
        (selectedFrameRows frame names ram bytecode pub
          (memoryOf s.adviceRegion source.imageWord bytes))
        (selectedFrameWindow frame s.configuration ram) frame.panic frame.protectedWords sheets)
      post (totalIdentityError err) :=
  IdentityCertificates.identities certs

end BinaryJoltQed.Piop.Composition.Full.Program
