import BinaryJoltQed.Piop.Hosted.Defs.Protocol
import BinaryJoltQed.Piop.Binary.Proofs.HostSteps

/-!
# The output language of the bytecode batch with hosted members

Rust's `memory.bytecode` batch is a host batch. Its output is the native output of the bytecode
read-address check, then one endpoint per hosted member. The members come in a fixed order: the
Keccak record checks, the integer record member, the binary record members, the big-integer
record members, then the port members. The verifier appends the native values, then each
member's outputs, to the transcript.

`BinaryHost.BytecodeBatch` leaves its output language abstract.
`BinaryHost.BytecodeBatch.HostedOutput` says that it is the hosted one, `hostOutputLanguage`,
read through the batch's output. The member at one index reports the record reduction's reads.
That output equivalence is all it guarantees. It allows any member shapes and any record index.
The ordered member list and the record member's identity are facts of a concrete batch.
`ScheduledBytecodeOutput` (`Composition/Full/Defs/Schedule/BytecodeBatch.lean`) states them for
the scheduled batch. It takes the gather draws and the record draws as parameters. So it does
not say that they are the draws the transcript gives. That is a fact of the concrete schedule.

## Main definitions

* `BinaryHost.BytecodeBatch.HostedOutput`: the batch's output language is the hosted output
  language of a native part and a list of members, the record member among them.
* `BinaryHost.BytecodeBatch.HostedOutput.point`, `.values`: the record member's point and its
  reported reads, read from the hosted output.
* `BinaryHost.BytecodeBatch.HostedOutput.Rest`: the native claims, the other members' claims and
  the residual claim of the hosted output language.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Binary

open Interactive Verifier.Transcript Piop.Hosted

variable {O : OracleBundle} {view : BinaryView O}
  {outerSpec joinSpec bytecodeSpec : OracleProtocolSpec} [Choreo.HasUniformChallenges bytecodeSpec]
  {digits : DigitPointer O view.logT} {writes : Bool}
  {host : BinaryHost view (view.recordDrawCount digits writes) outerSpec joinSpec bytecodeSpec}

/-- **The bytecode batch's output language is the hosted one.** The output names a native part
and a list of hosted members. A true output has the true native values at the native point. It
has each member's true outputs at the member's point. Its residual is the one the hosted
language asks. The member at index `record` has the record reduction's reads as its outputs.

What this guarantees: the output equivalence `language_eq`, with the record outputs read at
`record`. Nothing more. Any member shapes and any index satisfy the fields when the outputs
agree. So this structure does not say which list the batch hosts or in what order. It does not
say that the member at `record` is the record member itself, or that `draws w` are the draws
the batch actually used. `ScheduledBytecodeOutput` states the member list and the record
member's identity for the scheduled `memory.bytecode` batch. It does so at given `sigma`,
`lambdas` and `draws`. Equality to a member built from them does not say where they come from.

How to read it: `hosted w` is the host output named by the batch's output `w`. `native w` and
`members w` are the native part and the members built from the statement that `w` reports.
The shapes do not depend on `w`. At `w`, the record member is `view.records digits writes` at
the outer endpoint and the gather draw `sigma w`, `lambdas w`, with the record draw `draws w`.

Why each field is there.
* `language_eq`: the batch's output language is the hosted output language.
* `window_eq`, `count_eq`: the record member's shape has the record cube as its window and one
  output per read. Rust's shape has these lengths.
* `record_outputs`: the record member's outputs are the record reduction's reads. Rust's record
  member's output claims are its span, the read values that the batch reads for it and passes
  to its terminal.

Rust's members come in a fixed order: Keccak, integer, binary, big integer, then ports. A
concrete batch that follows Rust puts the binary record member at `record` in that order. This
structure does not check the order.
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::Bytecode::outputs`,
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::Shape`,
`crates/binary-jolt-verifier/src/stages/engine.rs::verify`,
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::ProductReduction::terminal` -/
structure BinaryHost.BytecodeBatch.HostedOutput
    (batch : host.BytecodeBatch digits writes)
    (sigma : host.Output → Fin view.logRecords → F128) (lambdas : host.Output → Fin 5 → F128)
    (draws : (w : host.Output) → Fin (view.records digits writes
      (host.endpoint (batch.report w).1) (sigma w) (lambdas w)).drawCount → F128) where
  /-- The shape of the native part. -/
  shape : NativeShape
  /-- The shapes of the hosted members, in Rust's member order. -/
  shapes : List MemberShape
  /-- The native part at each output. -/
  native : host.Output → NativePart O shape
  /-- The hosted members at each output. -/
  members : host.Output → HostedMembers O shapes
  /-- The host output named by the batch's output. -/
  hosted : host.Output → HostOutput shape shapes
  /-- The position of the binary record member among the members. -/
  record : Fin shapes.length
  /-- The record member's window is the record cube. -/
  window_eq : (shapes.get record).windowLength = view.logRecords
  /-- The record member has one output per read. -/
  count_eq : ∀ w, (shapes.get record).outputCount =
    (view.records digits writes (host.endpoint (batch.report w).1) (sigma w) (lambdas w)).readCount
  /-- The record member's outputs are the record reduction's reads. -/
  record_outputs : ∀ w (data : O.Data) (point : Fin (shapes.get record).windowLength → F128)
    (read : Fin (shapes.get record).outputCount),
    (members w record).outputs data point read =
      ((view.records digits writes (host.endpoint (batch.report w).1) (sigma w)
        (lambdas w)).member (host.bitPoint (batch.report w).2)
        (host.cyclePoint (batch.report w).2) (host.writePoint (batch.report w).2) (draws w)).outputs
        data
        (fun j => point (Fin.cast window_eq.symm j)) (Fin.cast (count_eq w) read)
  /-- The batch's output language is the hosted output language. -/
  language_eq : ∀ w (data : O.Data),
    (w, data) ∈ batch.outputLanguage ↔
      (hosted w, data) ∈ hostOutputLanguage (native w) (members w)

namespace BinaryHost.BytecodeBatch.HostedOutput

variable {batch : host.BytecodeBatch digits writes}
  {sigma : host.Output → Fin view.logRecords → F128} {lambdas : host.Output → Fin 5 → F128}
  {draws : (w : host.Output) → Fin (view.records digits writes (host.endpoint (batch.report w).1)
    (sigma w) (lambdas w)).drawCount → F128}
  (H : batch.HostedOutput sigma lambdas draws)

/-- **The record member's point**: the tail of the host's final point over the record member's
window, which is the record cube. -/
def point (w : host.Output) : Fin view.logRecords → F128 :=
  fun j =>
    tailPoint (H.shapes.get H.record).windowLength (H.hosted w).1 (Fin.cast H.window_eq.symm j)

/-- **The record member's reported reads**: its output claims in the hosted output, indexed by
read position. -/
def values (w : host.Output) :
    Fin (view.records digits writes (host.endpoint (batch.report w).1) (sigma w)
      (lambdas w)).readCount → F128 :=
  fun read => (H.hosted w).2.2.2.1 H.record (Fin.cast (H.count_eq w).symm read)

/-- **The hosted output claims other than the record member's.** The native values are the
true native values at the native point. Each other member's outputs are its true outputs at its
point. The residual is the one the hosted output language asks. -/
def Rest (w : host.Output) (data : O.Data) : Prop :=
  (H.hosted w).2.2.1 = (H.native w).values data (tailPoint H.shape.rounds (H.hosted w).1) ∧
  (∀ member, member ≠ H.record → (H.hosted w).2.2.2.1 member =
    (H.members w member).outputs data
      (tailPoint (H.shapes.get member).windowLength (H.hosted w).1)) ∧
  (H.hosted w).2.2.2.2 = (deferredMember H.shapes).map fun member =>
    memberWeight (H.hosted w).2.1 member *
      idleScale (hostRounds H.shape H.shapes - (H.shapes.get member).windowLength)
        (H.hosted w).1 *
      MvPolynomial.eval (tailPoint (H.shapes.get member).windowLength (H.hosted w).1)
        ((H.members w member).summand data)

end BinaryHost.BytecodeBatch.HostedOutput

end BinaryJoltQed.Piop.Binary
