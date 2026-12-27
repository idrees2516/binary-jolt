import Batteries.Tactic.OpenPrivate
import BinaryJoltQed.Piop.Hosted.Proofs.Host
import BinaryJoltQed.Piop.Memory.Image.Defs.Protocol

/-!
# The check "no residual" never fails

The column draw `columnStep` checks that the host batch left no residual. Rust makes no such
check. A host batch without members never leaves a residual, on any transcript. So the check
always passes, and the image reduction accepts exactly when the reduction without it accepts.

## Main definitions

* `columnStepUnchecked`, `imageReductionUnchecked`: the column draw and the image reduction
  without the check, as Rust runs them.

## Main statements

* `hostProtocol_residual_eq_none`: a host batch without members outputs no residual.
* `imageReduction_eval_eq`: on every transcript, the image reduction and the reduction without
  the check have the same output, and both accept or both reject.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Memory.Image

open scoped Interactive.Choreo.ProtocolNotation
open Interactive Interaction PFunctor Hosted
open BinaryJoltQed.Verifier.Transcript

open private hostReports from BinaryJoltQed.Piop.Hosted.Proofs.Host

variable {O : OracleBundle} {shape : ImageShape}

/-- **The column draw without the check "no residual"**, as Rust runs it: the verifier draws the
column point and outputs the statement of `columnStep`.
`crates/binary-jolt-verifier/src/stages/memory/image/verify.rs::finish` -/
def columnStepUnchecked {O : OracleBundle} (shape : ImageShape)
    (input : ImagePoint shape × F128) :
    Choreo.OracleScript (HostOutput (imageNativeShape shape) []) O (ImageOutput shape) O
      columnProtocolSpec Unit Unit :=
  protocol
    input host, oracles data
    verifier sends challenge columnPoint : Fin 8 → F128
    output (⟨input.1.addressPoint, input.1.bitPoint, input.2,
        rowPoint (tailPoint (2 + shape.rowBits) host.1), host.2.2.1, columnPoint⟩ :
        ImageOutput shape), oracles data

/-- **The image reduction without the check "no residual"**: the host batch, then
`columnStepUnchecked`. Its messages, challenges and other checks are those of `imageReduction`.
`crates/binary-jolt-verifier/src/stages/memory/image/verify.rs::verify_stream` -/
def imageReductionUnchecked {O : OracleBundle} {shape : ImageShape} (view : ImageView O shape) :
    Choreo.OracleScript (ImagePoint shape × F128) O (ImageOutput shape) O
      (imageProtocolSpec shape) Unit Unit :=
  fun input =>
    (hostProtocol (imageNative view input.1) noMembers (fun _ => input.2)).bind
      (columnStepUnchecked shape input)

/-! ### Composition -/

/-- If every output of the second block has a property, so does every output of the
composition. -/
private theorem outputBind {X Y Z : Type} {p q : OracleProtocolSpec} {s : Step O X Y p}
    {t : Step O Y Z q} (P : Z → Prop) (h : ∀ y data tr, P ((t y).eval data tr).2.1)
    (x : X) (data : O.Data) (tr : OracleTranscript (p.append fun _ => q)) :
    P (((s x).bind t).eval data tr).2.1 := by
  rw [← Generic.Transcript.append_split p (fun _ => q) tr, Choreo.eval_bind]
  exact h _ _ _

/-- If the first block always outputs a statement on which two second blocks agree, the two
compositions agree. -/
private theorem bindAgree {X Y Z : Type} {p q : OracleProtocolSpec} {s : Step O X Y p}
    {t t' : Step O Y Z q} (P : Y → Prop) (hs : ∀ x data tr, P ((s x).eval data tr).2.1)
    (ht : ∀ y, P y → ∀ data tr, ((t y).eval data tr).2 = ((t' y).eval data tr).2 ∧
      ((t y).eval data tr).1.all Choreo.VerifierCheck.holds =
        ((t' y).eval data tr).1.all Choreo.VerifierCheck.holds)
    (x : X) (data : O.Data) (tr : OracleTranscript (p.append fun _ => q)) :
    (((s x).bind t).eval data tr).2 = (((s x).bind t').eval data tr).2 ∧
      (((s x).bind t).eval data tr).1.all Choreo.VerifierCheck.holds =
        (((s x).bind t').eval data tr).1.all Choreo.VerifierCheck.holds := by
  rw [← Generic.Transcript.append_split p (fun _ => q) tr, Choreo.eval_bind, Choreo.eval_bind]
  have hP := hs x data (Generic.Transcript.split p (fun _ => q) tr).1
  generalize (s x).eval data (Generic.Transcript.split p (fun _ => q) tr).1 = H at hP ⊢
  obtain ⟨cs, mid, midD⟩ := H
  obtain ⟨hout, hall⟩ := ht mid hP midD (Generic.Transcript.split p (fun _ => q) tr).2
  dsimp only
  generalize (t mid).eval midD (Generic.Transcript.split p (fun _ => q) tr).2 = A at hout hall ⊢
  generalize (t' mid).eval midD (Generic.Transcript.split p (fun _ => q) tr).2 = B at hout hall ⊢
  obtain ⟨c₁, o₁, d₁⟩ := A
  obtain ⟨c₂, o₂, d₂⟩ := B
  dsimp only at hout hall ⊢
  exact ⟨hout, by rw [List.all_append, List.all_append, hall]⟩

/-- The column draw and its unchecked form agree when the host left no residual. -/
private theorem columnStep_eval (input : ImagePoint shape × F128)
    (host : HostOutput (imageNativeShape shape) []) (hNone : host.2.2.2.2 = none)
    (data : O.Data) (tr : OracleTranscript columnProtocolSpec) :
    ((columnStep shape input host).eval data tr).2 =
        ((columnStepUnchecked shape input host).eval data tr).2 ∧
      ((columnStep shape input host).eval data tr).1.all Choreo.VerifierCheck.holds =
        ((columnStepUnchecked shape input host).eval data tr).1.all
          Choreo.VerifierCheck.holds := by
  obtain ⟨point, weights, values, outputs, residual⟩ := host
  dsimp only at hNone
  subst hNone
  obtain ⟨columnPoint, ⟨⟩⟩ := tr
  exact ⟨rfl, rfl⟩

/-! ### The residual -/

/-- **A host batch without members leaves no residual.** On every claim vector, oracle data and
transcript, the residual of its output is `none`. Only a deferring member makes a residual. -/
theorem hostProtocol_residual_eq_none {shape : NativeShape} (native : NativePart O shape)
    (claims : Fin (shape.claimCount + ([] : List MemberShape).length) → F128) (data : O.Data)
    (tr : OracleTranscript (hostProtocolSpec shape [])) :
    ((hostProtocol native noMembers claims).eval data tr).2.1.2.2.2.2 = none := by
  let rounds := fun c : Combined shape [] =>
    runRounds (O := O) (hostDegreeBound shape []) (degreeSchedule shape [])
      (hostPolynomial native noMembers c.2.1) c.1
  refine outputBind (s := drawWeights (O := O) shape [])
    (t := fun c => (rounds c).bind (hostReports native noMembers c.2.1))
    (fun out : HostOutput shape [] => out.2.2.2.2 = none) ?_ claims data tr
  intro c
  refine outputBind (s := fun _ : Unit => rounds c) (t := hostReports native noMembers c.2.1)
    (fun out : HostOutput shape [] => out.2.2.2.2 = none) ?_ ()
  rintro ⟨finalClaim, x, challenges⟩ d ⟨values, outputs, _⟩
  rfl

/-- **The check "no residual" never fails.** On every input, oracle data and transcript:
* the image reduction and the reduction without the check have the same output and output data;
* the checks of the image reduction all hold exactly when those of the reduction without the
  check do.

So the verifier of `imageReduction` accepts exactly the transcripts that Rust's verifier accepts. -/
theorem imageReduction_eval_eq (view : ImageView O shape) (input : ImagePoint shape × F128)
    (data : O.Data) (tr : OracleTranscript (imageProtocolSpec shape)) :
    ((imageReduction view input).eval data tr).2 =
        ((imageReductionUnchecked view input).eval data tr).2 ∧
      ((imageReduction view input).eval data tr).1.all Choreo.VerifierCheck.holds =
        ((imageReductionUnchecked view input).eval data tr).1.all Choreo.VerifierCheck.holds := by
  unfold imageReduction imageReductionUnchecked
  exact bindAgree (s := hostProtocol (imageNative view input.1) noMembers)
    (t := columnStep shape input) (t' := columnStepUnchecked shape input)
    (fun host => host.2.2.2.2 = none)
    (fun claims data tr => hostProtocol_residual_eq_none _ claims data tr)
    (fun host h data tr => columnStep_eval input host h data tr) (fun _ => input.2) data tr

end BinaryJoltQed.Piop.Memory.Image
