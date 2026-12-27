import BinaryJoltQed.Piop.Binary.Defs.Component
import BinaryJoltQed.Piop.Binary.Defs.Typed

/-!
# The canonical record reduction of a binary view

`RecordReduction` takes its sources, weights, word, live count, write flag and digits as
fields. A caller could fill them in any way. The verifier fills them in one way only, from the
product's registration. This file names that one reduction.

* The sources are the kind's gather sources, in wire order (`BinaryKind.sources`).
* The weight of each source is its gather weight (`BinaryView.gatherWeight`). It is built from
  the kind's role tables and the two membership claims.
* The record dimension, the live count and the committed word are the view's.
* The write term is on for Xgf128 and off for Zbc (`BinaryKind.writes`).
* The digits are the committed digits of the record pointers. The proof's descriptor declares
  their layout. The component's relation (`BinaryView.Relation`) asks that they encode the
  view's pointers.

The reduced claims come from two stages. The cycle join reports the pushed weights and the
advice count. For Xgf128, the register value evaluation of `memory.value` reports the high
increment. `BinaryView.recordClaims` takes all three as inputs and drops the high increment for
Zbc, as Rust does.

## Main definitions

* `BinaryKind.writes`: whether the kind's reduction has the write term.
* `BinaryView.canonicalRecords`: the record reduction the verifier runs.
* `BinaryView.canonicalDrawCount`: the length of its record draw.
* `BinaryView.recordClaims`: the reduced claims, with the high increment as an explicit input.
* `BinaryView.honestClaims`: the claims an honest prover reports, through the view's pointers.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Binary

open Interactive Verifier.Transcript
open Integer (cubeWeight)
open Integer.Bridge (wordBits)

variable {O : OracleBundle}

/-- **Whether a kind's record reduction has the write term.** Xgf128 has it, Zbc does not.

The write term opens the high increment of an Xgf128 destination pair through the record
pointers. Zbc writes one register only, so it has no such claim.
`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::RegisteredProduct::prepare`,
`crates/binary-jolt-verifier/src/stages/link/binary/descriptor.rs::BinaryRecordShape::is_gf` -/
def BinaryKind.writes : BinaryKind → Bool
  | .carryless => false
  | .gf128 => true

namespace BinaryView

variable (view : BinaryView O)

/-- **The record reduction that the verifier runs** for a view, with committed digits `digits`
and the gather draw $(\rho, \sigma, \lambda)$.

It fixes every field from the view and the kind.
* The sources are `view.kind.sources`, in wire order. Rust rejects a registration in any
  other order.
* The weight of each source is `view.gatherWeight rho sigma lambdas`. Its product claims read
  the kind's role tables.
* The record dimension, the live count and the word are the view's.
* The write flag is `view.kind.writes`.

How to read the premises: `digits` is the commitment to the record pointers. Its layout is the
descriptor's, so it stays an argument. The component's relation ties it to the view's pointers.
`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::RegisteredProduct::prepare`,
`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::RegisteredProduct::prepare`
(`Omega::add_scaled`),
`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::RegisteredProduct::register`,
`crates/binary-jolt-verifier/src/bitz/bridge/gf.rs::sources` -/
def canonicalRecords (digits : DigitPointer O view.logT) (rho sigma : Fin view.logRecords → F128)
    (lambdas : Fin 5 → F128) : RecordReduction O :=
  view.records digits view.kind.writes rho sigma lambdas

/-- **The length of the canonical record draw**: the source coefficients, the count
coefficient, the write coefficient for Xgf128, the record point and the mirror draws.
`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::RegisteredProduct::prepare` -/
abbrev canonicalDrawCount (digits : DigitPointer O view.logT) : ℕ :=
  view.recordDrawCount digits view.kind.writes

/-- **The reduced claims of the canonical reduction**: the pushed weights $P_s$ in wire order,
the advice count $C$ and the high increment $I$.

Who supplies each input. The cycle join reports `pushed` and `count` at $(r_{\mathrm{bit}}, r_3)$.
For Xgf128, the register value evaluation of `memory.value` reports `highIncrement` at
$(r_{\mathrm{bit}}, r_5)$. For Zbc no stage reports it, and the claim is zero.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` (`inc_hi`),
`crates/binary-jolt-verifier/src/stages/memory/value/verify.rs::verify_stream` -/
def recordClaims (pushed : Fin view.kind.sources.length → F128) (count highIncrement : F128) :
    RecordInput view.kind.sources.length where
  pushed := pushed
  count := count
  highIncrement := if view.kind.writes then highIncrement else 0

/-- **The claims an honest prover reports**, through the view's pointers $p_i$.

* The cycle join reports $P_s = \sum_i \Omega_s(i)\, \mathrm{eq}(r_3, p_i)$, with $\Omega_s$
  the gather weight of source $s$ read at $r_{\mathrm{bit}}$.
* The cycle join reports $C = \sum_{i < \mathit{live}} \mathrm{eq}(r_3, p_i)$.
* For Xgf128, `memory.value` reports $I = \sum_i \mathrm{eq}(r_5, p_i) W(i)$, with $W$ the
  committed word read at $r_{\mathrm{bit}}$.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` (the `prepare` call),
`crates/binary-jolt-verifier/src/stages/memory/value/verify.rs::verify_stream` -/
def honestClaims (rho sigma : Fin view.logRecords → F128) (lambdas : Fin 5 → F128)
    (bitPoint : Fin wordBits → F128) (cyclePoint writePoint : Fin view.logT → F128)
    (data : O.Data) : RecordInput view.kind.sources.length :=
  view.recordClaims
    (fun source => ∑ record : Fin (2 ^ view.logRecords),
      RecordReduction.bitWeight (view.gatherWeight rho sigma lambdas view.kind.sources[source])
        bitPoint record * cubeWeight cyclePoint (view.pointer data record))
    (∑ record ∈ Finset.range view.live, cubeWeight cyclePoint (view.pointer data record))
    (∑ record : Fin (2 ^ view.logRecords), cubeWeight writePoint (view.pointer data record) *
      RecordReduction.bitWeight (view.committed data) bitPoint record)

end BinaryView

end BinaryJoltQed.Piop.Binary
