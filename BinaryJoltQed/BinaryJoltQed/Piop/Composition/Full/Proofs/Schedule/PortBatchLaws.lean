import BinaryJoltQed.Piop.Composition.Full.Proofs.Schedule.BytecodePorts
import BinaryJoltQed.Piop.Reduce.Ports.Proofs.LawfulDraws

/-!
# The scheduled port batch satisfies its laws

`PortBatchLaws` holds three facts about the scheduled `memory.bytecode` batch `portBatchScript`:
it keeps the oracle data, it outputs its statement, and it is round-by-round sound. This file
proves all three and builds `PortBatchLaws`.

The batch is the general port reduction `portProtocol`, cast to fixed earlier shapes, then one
line that outputs the statement next to the reduction's output. The cast changes no move or
check. So the first two facts follow from evaluating the script, and the third from the port
reduction's certificate (`portProtocol_checked_lawful`) moved through the cast.

## Main results

* `portBatchScript_eval`: the batch's output and oracle data from those of the cast reduction.
* `portBatchScript_keeps`, `portBatchScript_reports`: the batch keeps its data and outputs its
  statement.
* `castPortScript_checked`: a certificate moves through the cast to fixed shapes.
* `portBatchScript_sound`: the batch is round-by-round sound for lawful batches.
* `portBatchLaws`: the laws of the batch, from lawful families and agreeing host terms.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Schedule

open Interactive Interaction PFunctor FreeM Verifier.Transcript
open BinaryJoltQed.Piop.Binary (BinaryView DigitPointer BinaryHost)
open BinaryJoltQed.Piop.Hosted (NativeShape MemberShape NativePart HostOutput)
open BinaryJoltQed.Piop.Reduce.Ports (HostedClaim claimShapes)
open BinaryJoltQed.Piop.Reduce.Ports.General (PortFamilyContract PortOutput portShapes
  portProtocolSpec portProtocol drawSpec drawProtocol drawOf portClaims drawErrors membersAt
  BatchLawful)
open BinaryJoltQed.Piop.Router.Slots (Checked Errors)
open BinaryJoltQed.Piop.Memory.Bytecode.HostComposition (errors)
open BinaryJoltQed.Piop.Ports (PortId)

section Keeps

variable {O : OracleBundle} {X Y : Type} {p q : OracleProtocolSpec}

/-- **Two scripts in sequence keep the oracle data when each does.** If `s` returns the data
it starts from on every transcript, and so does `k a` for every output `a`, then so does
`s.bind k`. -/
theorem bind_keeps {s : Choreo .oracle (.base O) O Unit Unit X p}
    {k : X → Choreo .oracle (.base O) O Unit Unit Y q}
    (hs : ∀ d tr, (s.eval d tr).2.2 = d) (hk : ∀ a d tr, ((k a).eval d tr).2.2 = d)
    (d : O.Data) (tr : OracleTranscript (FreeM.append p fun _ => q)) :
    ((s.bind k).eval d tr).2.2 = d := by
  rw [← Generic.Transcript.append_split p (fun _ => q) tr, Choreo.eval_bind]
  exact (hk _ _ _).trans (hs d _)

/-- Keeping the oracle data is unchanged by the equality that selects the draw specification. -/
private theorem keeps_cast (same : p = q) {s : Choreo.OracleScript Unit O X O q Unit Unit}
    {d : O.Data} (keeps : ∀ tr, ((s ()).eval d tr).2.2 = d) :
    ∀ tr, (((Eq.mpr (congrArg (fun r => Choreo.OracleScript Unit O X O r Unit Unit) same) s)
      ()).eval d tr).2.2 = d := by
  subst q
  exact keeps

variable {S : Type} (contracts : PortId → PortFamilyContract O S) (ids : List PortId)

/-- **The parameter draw keeps the oracle data**, on every transcript.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/draws.rs::draw_parameters` -/
theorem drawProtocol_keeps (d : O.Data) :
    ∀ tr, ((drawProtocol contracts ids ()).eval d tr).2.2 = d := by
  unfold drawProtocol
  split
  · rename_i empty
    apply keeps_cast (p := drawSpec contracts ids) (q := OracleProtocolSpec.done)
      (by simp [drawSpec, empty])
    intro _
    rfl
  · rename_i occupied
    apply keeps_cast (p := drawSpec contracts ids)
      (q := OracleProtocolSpec.challenge (BinaryJoltQed.Piop.Reduce.Ports.General.Draws
        contracts ids) OracleProtocolSpec.done)
      (by simp [drawSpec, occupied])
    intro _
    rfl

/-- **The port reduction keeps the oracle data**, on every transcript. The draw, the host and
the final check each return the data they start from.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/pipeline.rs::prepare_ports` -/
theorem portProtocol_keeps {shape : NativeShape} (native : NativePart O shape)
    (preceding : List (HostedClaim O)) (nativeTargets : Fin shape.claimCount → F128)
    (statement : S) (d : O.Data) (tr) :
    ((portProtocol contracts ids native preceding nativeTargets statement).eval d tr).2.2 = d := by
  unfold portProtocol
  exact bind_keeps (drawProtocol_keeps contracts ids)
    (fun _ => bind_keeps (Reduce.Cycles.host_data _ _ _) fun _ _ _ => rfl) d tr

end Keeps

variable {O : OracleBundle} {view : BinaryView O} {outerSpec joinSpec spec : OracleProtocolSpec}
  {digits : DigitPointer O view.logT} {writes : Bool}

section Batch

variable {cfg : Bytecode.Configuration}
  {host : BinaryHost view (view.recordDrawCount digits writes) outerSpec joinSpec spec}
  (A : AddonClaims (O := O) cfg (BytecodeStatement host))
  (contracts : PortId → PortFamilyContract O (BytecodeStatement host)) (ids : List PortId)
  {shape : NativeShape} (native : BytecodeStatement host → NativePart O shape)
  (nativeTargets : BytecodeStatement host → Fin shape.claimCount → F128)

/-- **The cast keeps the oracle data** when the script it casts does. -/
theorem castPortScript_keeps {before fixed : List MemberShape} (h : before = fixed)
    (s : Choreo .oracle (.base O) O Unit Unit
      (PortOutput contracts ids × HostOutput shape (before ++ portShapes contracts ids))
      (portProtocolSpec contracts ids shape before))
    (d : O.Data) (keeps : ∀ tr, (s.eval d tr).2.2 = d) :
    ∀ tr, ((castPortScript contracts ids h s).eval d tr).2.2 = d := by
  subst h
  exact keeps

/-- **The port reduction inside the batch**, cast to the fixed earlier shapes. It is the first
line of `portBatchScript` at the statement `st`. -/
abbrev portBatchCast (st : BytecodeStatement host) :
    Choreo .oracle (.base O) O Unit Unit
      (PortOutput contracts ids × HostOutput shape (A.precedingShapes ++ portShapes contracts ids))
      (portProtocolSpec contracts ids shape A.precedingShapes) :=
  castPortScript contracts ids (A.preceding_shapes st)
    (portProtocol contracts ids (native st) (A.preceding st) (nativeTargets st) st)

/-- **How the batch computes its output.** On a transcript of the cast reduction followed by
the empty transcript of the output line, the batch outputs its statement `st` next to the
reduction's output. Its oracle data is the reduction's. -/
theorem portBatchScript_eval (st : BytecodeStatement host) (d : O.Data)
    (tr : OracleTranscript (portProtocolSpec contracts ids shape A.precedingShapes))
    (tail : OracleTranscript OracleProtocolSpec.done) :
    ((portBatchScript A contracts ids native nativeTargets st).eval d
        (Generic.Transcript.append _ (fun _ => OracleProtocolSpec.done) tr tail)).2 =
      ((st, ((portBatchCast A contracts ids native nativeTargets st).eval d tr).2.1),
        ((portBatchCast A contracts ids native nativeTargets st).eval d tr).2.2) :=
  congrArg Prod.snd (Choreo.eval_bind (portBatchCast A contracts ids native nativeTargets st) _ d
    tr tail)

/-- Every transcript of the batch is a transcript of the cast reduction, then the empty one. -/
private theorem batch_transcript
    (tr : OracleTranscript (portBatchSpec A contracts ids (shape := shape))) :
    ∃ first : OracleTranscript (portProtocolSpec contracts ids shape A.precedingShapes),
      ∃ tail : OracleTranscript OracleProtocolSpec.done,
        tr = Generic.Transcript.append _ (fun _ => OracleProtocolSpec.done) first tail :=
  ⟨_, _, (Generic.Transcript.append_split _ (fun _ => OracleProtocolSpec.done) tr).symm⟩

/-- **The batch keeps the oracle data**, on every transcript. The port reduction keeps it, the
cast changes no move, and the output line returns the data it is given. -/
theorem portBatchScript_keeps (st : BytecodeStatement host) (d : O.Data)
    (tr : OracleTranscript (portBatchSpec A contracts ids (shape := shape))) :
    ((portBatchScript A contracts ids native nativeTargets st).eval d tr).2.2 = d := by
  obtain ⟨first, tail, rfl⟩ := batch_transcript A contracts ids tr
  rw [portBatchScript_eval]
  exact castPortScript_keeps contracts ids _ _ d
    (portProtocol_keeps contracts ids (native st) (A.preceding st) (nativeTargets st) st d) first

/-- **The batch outputs its statement**, on every transcript. -/
theorem portBatchScript_reports (st : BytecodeStatement host) (d : O.Data)
    (tr : OracleTranscript (portBatchSpec A contracts ids (shape := shape))) :
    ((portBatchScript A contracts ids native nativeTargets st).eval d tr).2.1.1 = st := by
  obtain ⟨first, tail, rfl⟩ := batch_transcript A contracts ids tr
  rw [portBatchScript_eval]

/-- **The challenge errors of the port reduction at earlier shapes `before`**: the draw's
error, then the host's errors, then nothing for the final check. These are the errors of
`portProtocol_checked_lawful`. -/
abbrev portErrorAt (before : List MemberShape) :
    Errors (portProtocolSpec contracts ids shape before) :=
  errors (drawErrors contracts ids) (errors (q := OracleProtocolSpec.done)
    (Hosted.hostRbrError shape (before ++ portShapes contracts ids)) (fun _ => 0))

/-- **A certificate moves through the cast to fixed shapes.** Let `post b` and `err b` be an
output test and challenge errors for each list `b` of earlier shapes. A certificate of `s` at
`before` with `post before` and `err before` is a certificate of the cast script at `fixed`
with `post fixed` and `err fixed`.

How to read it: the cast changes the type of the script only, never a move or a check. So the
two certificates are the same tree. ArkLib's `rbrSoundnessUsing_cast` moves soundness along an
equality of protocol specs only; here the output type moves too. -/
theorem castPortScript_checked {before fixed : List MemberShape} (h : before = fixed)
    (s : Choreo .oracle (.base O) O Unit Unit
      (PortOutput contracts ids × HostOutput shape (before ++ portShapes contracts ids))
      (portProtocolSpec contracts ids shape before))
    {d : O.Data} {state : Prop}
    (post : (b : List MemberShape) →
      PortOutput contracts ids × HostOutput shape (b ++ portShapes contracts ids) → O.Data → Prop)
    (err : (b : List MemberShape) → Errors (portProtocolSpec contracts ids shape b))
    (cert : Checked s d state (post before) (err before)) :
    Checked (castPortScript contracts ids h s) d state (post fixed) (err fixed) := by
  subst h
  exact cert

/-- **The batch's challenge errors**: those of the port reduction at the fixed earlier shapes,
then nothing for the output line. -/
abbrev portBatchError : Errors (portBatchSpec A contracts ids (shape := shape)) :=
  errors (portErrorAt contracts ids A.precedingShapes) (q := OracleProtocolSpec.done)
    (fun _ => 0)

/-- **The true host output at earlier shapes `b`.** The members are the earlier claims at the
statement `st` and the port claims at the reported draws, read at the shapes `b` and the port
shapes. The test is false when those claims do not have these shapes.

How to read it: at the fixed shapes this is `portBatchOutput`. At the shapes of
`A.preceding st` it is the output test of the port reduction. -/
def batchOutputAt (st : BytecodeStatement host) (b : List MemberShape)
    (out : PortOutput contracts ids × HostOutput shape (b ++ portShapes contracts ids))
    (e : O.Data) : Prop :=
  ∃ same : claimShapes (portClaims contracts ids st (drawOf contracts ids out.1.draws)
      (A.preceding st)) = b ++ portShapes contracts ids,
    (out.2, e) ∈ Hosted.hostOutputLanguage (native st)
      (castMembers (portClaims contracts ids st (drawOf contracts ids out.1.draws)
        (A.preceding st)) same)

/-- A true input makes every drawn host input true. -/
private theorem input_of_host (st : BytecodeStatement host) (d : O.Data)
    (h : ∀ draws, (BinaryJoltQed.Piop.Reduce.Ports.General.targetsAt contracts ids
      (A.preceding st) (nativeTargets st) st draws, d) ∈
        Hosted.hostInputLanguage (native st) (membersAt contracts ids (A.preceding st) st draws)) :
    (st, d) ∈ portBatchInput A contracts ids native nativeTargets := by
  have iff := BinaryJoltQed.Piop.Reduce.Ports.General.host_input_iff contracts ids (native st)
    (A.preceding st) (nativeTargets st) st
  exact ⟨((iff (fun _ => 0) d).mp (h _)).1, fun draws => ((iff draws d).mp (h draws)).2⟩

/-- **The batch is sound at one input.** If the input is false, the verifier accepts with a
true output with error at most `portBatchError` at each challenge.

Why each premise is there. `lawful` makes every port claim gap a low-degree polynomial in the
draws, as the draw certificate needs. `agree` is the host's condition that the native and
member terms agree.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/pipeline.rs::prepare_ports` -/
theorem portBatchScript_checked
    (lawful : ∀ st d, BatchLawful contracts ids st (A.preceding st).length d)
    (agree : ∀ st draws,
      Hosted.TermsAgree (native st) (membersAt contracts ids (A.preceding st) st draws))
    (st : BytecodeStatement host) (d : O.Data) :
    Checked (portBatchScript A contracts ids native nativeTargets st) d
      ((st, d) ∈ portBatchInput A contracts ids native nativeTargets)
      (fun b e => (b, e) ∈ portBatchOutput A contracts ids native)
      (portBatchError A contracts ids (shape := shape)) := by
  have port := BinaryJoltQed.Piop.Reduce.Ports.General.portProtocol_checked_lawful contracts ids
    (native st) (A.preceding st) (nativeTargets st) st d
    (post := batchOutputAt A contracts ids native st (claimShapes (A.preceding st)))
    (lawful st d) (agree st) fun _ _ _ _ h => h.2
  have cast := castPortScript_checked contracts ids (A.preceding_shapes st) _
    (batchOutputAt A contracts ids native st) (portErrorAt contracts ids) port
  refine Checked.bind (cast.weaken (input_of_host A contracts ids native nativeTargets st d)
    fun _ _ h => h) fun result e => ⟨.done fun bad accepted => bad ?_⟩
  exact ⟨_, accepted.2⟩

/-- **The batch is round-by-round sound** from its true inputs to its true outputs, with the
errors `portBatchError`. The premises are those of `portBatchScript_checked`.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/pipeline.rs::prepare_ports` -/
theorem portBatchScript_sound
    (lawful : ∀ st d, BatchLawful contracts ids st (A.preceding st).length d)
    (agree : ∀ st draws,
      Hosted.TermsAgree (native st) (membersAt contracts ids (A.preceding st) st draws)) :
    (Choreo.oracleVerifier (portBatchScript A contracts ids native nativeTargets)).rbrSoundness
      (portBatchInput A contracts ids native nativeTargets) (portBatchOutput A contracts ids native)
      (portBatchError A contracts ids (shape := shape)) := by
  rw [Choreo.rbrSoundness_iff_uniformDraw]
  exact Checked.sound
    (portBatchScript_checked A contracts ids native nativeTargets lawful agree)

/-- **The laws of the scheduled port batch.** The batch keeps its data, outputs its statement
and is round-by-round sound with the errors `portBatchError`.

Why each premise is there. `lawful` says each listed port family is lawful: its claim gaps are
low-degree polynomials in its draws. `agree` is the host's condition that the native and member
terms agree, at every statement and draw.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/pipeline.rs::prepare_ports` -/
theorem portBatchLaws (lawful : ∀ id ∈ ids, (contracts id).Lawful)
    (agree : ∀ st draws,
      Hosted.TermsAgree (native st) (membersAt contracts ids (A.preceding st) st draws)) :
    PortBatchLaws A contracts ids native nativeTargets (portBatchError A contracts ids) where
  keeps := portBatchScript_keeps A contracts ids native nativeTargets
  reports := portBatchScript_reports A contracts ids native nativeTargets
  sound := portBatchScript_sound A contracts ids native nativeTargets
    (fun st d => BinaryJoltQed.Piop.Reduce.Ports.General.batchLawful_of_lawful contracts ids
      lawful st (A.preceding st).length d) agree

end Batch

end BinaryJoltQed.Piop.Composition.Full.Schedule
