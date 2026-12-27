import BinaryJoltQed.Piop.Composition.Full.Interface.Pricing
import BinaryJoltQed.Piop.Composition.Full.Spine.Bigint.Contents

/-!
# The certificate of the Xbigint front's tail

The front's head carries the integer equations on the committed bits to a true bit query
(`bitzFrontHead_checked`): if the equations fail, the head returns a bit query whose claims are
the committed bits' values only after a bad draw. The tail then commits the auxiliary payload and
runs the exponent forest (`crates/binary-jolt-verifier/src/bitz/front.rs:439` and `:388`), which
tests those claims against the committed bits.

## What stays unproved

The tail is an exchange that the slots take as a parameter (`BigintParts.tail`): its spec is
`FrontTail.spec`. The library certifies the lone exponent argument on its own bundle
(`Integer.exponentFront_round_by_round_sound`) and has no certificate of the forest in shared
ticks with the Keccak GKR. So the tail's certificate is the one named premise
`BigintParts.TailChecked`, and that it keeps the host's data the premise
`BigintParts.TailKeeps`.

Where the forest shares no tick with the Keccak GKR (`FrontTail.Lone`), the tail's script is
`FrontTail.loneExchange`: the library's `Integer.exponentFront` on the configured bits, run on the
host's bundle by `Integer.onHost`, which hands the host's bundle on. It keeps the host's data, so
a tail built from it has `TailKeeps` (`tailKeeps_of_hosted`), and `Integer.onHost_checked` moves
the library's certificate to the host's data at the same errors. Of the four parts that
`TailChecked` needs, only the second, the error where the forest runs alone, is proved:

1. The tail's result. `Fronted` and `endpoints` are fields of the parts, and the certificate
   needs the tail's end claim to imply the library's (`Integer.exponentClaimsLanguage`): a true
   `tailPost` must make every pending claim hold. Two facts block this where the forest runs
   alone.
   * The library's leaves are the M-extension leaves only: a class is an `MOpcode` with a
     record word, a flag or a decoded part (`Integer.PieceClass`, `Integer.LeafSources`). The
     verifier's Xbigint front also binds `PieceClass::BigintAdvice` and
     `PieceClass::BigintNative` pieces
     (`bitz/leaves.rs::PieceClass::BigintAdvice` to `bitz/leaves.rs::PieceClass::BigintNative`), and
     turns each `BigintNative` piece into one native endpoint
     (`bitz/leaves.rs::BoundLeaves::normalize_endpoints`, in `normalize_endpoints`). So no
     library claim is a native Xbigint endpoint, and `Fronted` cannot be
     `Integer.ExponentClaims` with `endpoints` their native endpoints. The library's leaf sources
     need the two Xbigint classes, with offset weights, before `FrontTail.loneExchange` runs the
     verifier's forest; the split vector's length (`Integer.pieceCount`) counts them.
   * `Integer.onHost` hands on the host's bundle and drops the auxiliary payload. An end claim
     on the host's data then cannot name the payload, and the auxiliary claims
     (`Integer.AuxiliaryClaim.Holds`) read it. `FrontTail.loneJoinExchange` keeps the payload
     (`Integer.onHostJoin`) and is certified at the ledger's error with an end claim that reads
     it (`BigintParts.loneJoin_checked`); `BigintParts.tail` still has the host's bundle as its
     output bundle.
2. The error: the ledger's error of the tail's rows must bound
   `Integer.exponentFrontRoundError` at each challenge. The two agree in transcript order on
   every transcript (`Integer.prices_ledger`): the column point at $C/2^{128}$, the slot point at
   $s/2^{128}$, $4/2^{128}$ per layer round, $2/2^{128}$ per selector and $1/2^{128}$ for the
   combination. Where the forest runs alone the bound holds at every challenge
   (`BigintParts.loneTail_chargedBelow`, by `ChargedBelow.append` over the payload, the terminal
   partials, the two points, the roots, the layers and the leaf step).
3. The certificate at a lone shape follows from parts 1 and 2: the library's certificate
   (`Integer.exponentFront_round_by_round_sound`) through `Router.Slots.Checked.of_sound`, then
   `Integer.onHost_checked`, then `Router.Slots.Checked.mono_errors`. The lone exchange draws
   with the library's uniform challenges (`FrontTail.loneUniform_heq`), but the certificate
   reads `BigintParts.tailUniform`, a field of the parts. The cast along `FrontTail.loneSpec_eq`
   needs it to be `FrontTail.loneUniform` at a lone shape, as in
   `Transport.knowledgeSound_cast_uniform`: both are samplers, data that equal specs need not
   share.
4. With shared ticks, a script and certificate of the forest interleaved with the Keccak layers.
   The merged ticks (`mergedTicks`) have a spec and prices, no script. The missing script runs,
   after the payload, the terminal partials, the two points and the roots of
   `Integer.exponentArgument`, the layers as merged ticks: tick `l` runs BitZ layer `l`
   (`Integer.bitzLayer` on the steps `FrontTail.steps`) with Keccak layer `FrontTail.index l`
   (`Piop.Keccak.chainLayer`, opened by `Piop.Keccak.layerSplitOpening`, through
   `FrontTail.route`), then the leaf step
   (`crates/binary-jolt-verifier/src/bitz/exponent/gkr.rs::Tick::verify`). Its
   certificate would come from `Chains.mergedChains_round_by_round_sound` for the merged layers,
   `Integer.taggedLayer_sound` for each BitZ layer, and the library's leaf-step soundness, joined
   by `Router.Slots.Checked.bind`; the Keccak half's end claim is the GKR's, which the Keccak
   link checks.

## What the tail hands on

The tail reduces the bit query to its leaves: the primitive and advice endpoints, the auxiliary
endpoints and the native Xbigint endpoints
(`crates/binary-jolt-verifier/src/bitz/leaves.rs::NormalizedLeaves`). A false query
leaves some leaf false, but not always a native Xbigint endpoint: with no native endpoint, their
truth holds on every run. So the tail's end claim is the native endpoints' truth
(`BigintParts.EndpointsTrue`) together with the claim `deferred` of the other leaves, which
later stages check. The native endpoints' truth is the start claim of the registration on its
endpoints (`BigintParts.endpointResiduals_eq_zero`).

## Main definitions

* `BigintParts.EndpointsTrue`: every native endpoint of the front's result is true on the data.
* `BigintParts.endpointResiduals`: the native endpoints' residuals, as the registration reads
  them.
* `BigintParts.tailPost`: the tail's end claim, the native endpoints' truth and `deferred`.
* `BigintParts.TailChecked`: the tail carries a true bit query to `tailPost`, at the error of
  its ledger rows.

## Main results

* `BigintParts.endpointResiduals_eq_zero`: true native endpoints have zero residuals.
* `BigintParts.front_checked`: the front carries the integer equations to `tailPost`, at the
  head's error and then the tail's ledger error.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Spine.BigintParts

open Interactive Interaction
open Spec.Full.Epoch1 (Shape)
open Router.Slots (Checked)
open Verifier.Transcript (F128)
open Integer (IntegerEquationsHold bitQueryLanguage bitzFrontProtocolSpec bitzFrontRoundError)

variable {H : HostObjects} (C : BigintParts H)

/-- **The front's native Xbigint endpoints are true on the data.** Each native endpoint of the
front's result claims a value for a weighted sum of RAM words; it is true when its residual,
the RAM pairing of its weights minus its value, vanishes. The registration adds each endpoint,
at its own coefficient, to the `RamPre` or `RamPost` gather.
`crates/binary-jolt-verifier/src/bitz/leaves.rs::BigintNativeEndpoint`,
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::RegisteredBigint::register` -/
def EndpointsTrue (s : Shape) (i : H.Instance s) (f : C.Fronted s) (d : (H.Bundle s).Data) :
    Prop :=
  ∀ e ∈ C.endpoints s i f, e.residual (C.sources s) d = 0

/-- **The residuals of the front's native endpoints**, in endpoint order: the `residuals` that
the registration's certificate reads (`registration_checkedAt_rows`). -/
def endpointResiduals (s : Shape) (i : H.Instance s) (f : C.Fronted s) (d : (H.Bundle s).Data) :
    Fin (C.endpoints s i f).length → F128 :=
  fun e => (C.endpoints s i f)[e].residual (C.sources s) d

/-- **True native endpoints give the registration's start claim on the endpoints**: every
residual vanishes. -/
theorem endpointResiduals_eq_zero {s : Shape} {i : H.Instance s} {f : C.Fronted s}
    {d : (H.Bundle s).Data} (h : C.EndpointsTrue s i f d) :
    ∀ e, C.endpointResiduals s i f d e = 0 :=
  fun e => h _ (List.getElem_mem e.2)

/-- **The tail's end claim**: the native Xbigint endpoints of its result are true, and so is the
claim `deferred` of the tail's other leaves, which later stages check. -/
def tailPost (deferred : (s : Shape) → H.Instance s → C.Fronted s → (H.Bundle s).Data → Prop)
    (s : Shape) (i : H.Instance s) (out : C.Fronted s × H.Transcript s)
    (d : (H.Bundle s).Data) : Prop :=
  C.EndpointsTrue s i out.1 d ∧ deferred s i out.1 d

/-- **The tail's certificate.** This is unproved. Where the shape has an Xbigint front, the tail
at a bit query `q` accepts with a result that meets `tailPost` only after a bad draw unless `q`
is true on the committed bits: its claims are the committed bits' values at its points. The
error is the one the ledger charges the tail's rows (`BigintParts.tailEvents`).

`deferred` is the claim of the leaves other than the native Xbigint endpoints: the primitive,
advice and auxiliary endpoints. Without it the statement is false: at a front with no native
endpoint, `EndpointsTrue` holds on every run, and the tail would have to reject a false query on
its own.
`crates/binary-jolt-verifier/src/bitz/front.rs:439` (`auxiliary::commit_stream`),
`crates/binary-jolt-verifier/src/bitz/front.rs::verify_exponent` -/
def TailChecked
    (deferred : (s : Shape) → H.Instance s → C.Fronted s → (H.Bundle s).Data → Prop) : Prop :=
  ∀ s, frontRuns s = true → ∀ (i : H.Instance s) (q : Integer.BitQuery (C.system s))
    (t : H.Transcript s) (v : H.Draws s .beforeOuter) (r : H.Route s) (d : (H.Bundle s).Data),
    letI := C.tailUniform s
    Checked ((C.tail s i q t v).protocol r) d ((q, C.bits s d) ∈ bitQueryLanguage (C.system s))
      (C.tailPost deferred s i) (ledgerError (C.tailEvents s) (C.tailSpec s))

/-- **The front is certified, given its tail's certificate.** Where the shape has an Xbigint
front, if the integer equations fail on the committed bits, the front accepts with a result
that meets `tailPost` only after a bad draw: the head's (`bitzFrontHead_checked`), then the tail's
(`TailChecked`). `large` asks that a fixed prime is at least $2^D$, as the head's soundness does.
`crates/binary-jolt-verifier/src/bitz/front.rs::verify_arithmetic_stream` -/
theorem front_checked
    {deferred : (s : Shape) → H.Instance s → C.Fronted s → (H.Bundle s).Data → Prop}
    (tail : C.TailChecked deferred) {s : Shape} (runs : frontRuns s = true)
    (large : ∀ prime hPrime hLarge hFits, C.source s = .fixed prime hPrime hLarge hFits →
      2 ^ (C.system s).logBound ≤ prime)
    (i : H.Instance s) (t : H.Transcript s) (v : H.Draws s .beforeOuter) (r : H.Route s)
    (d : (H.Bundle s).Data) :
    letI := C.frontUniform s
    Checked ((C.front s i t v).protocol r) d (IntegerEquationsHold (C.system s) (C.bits s d))
      (C.tailPost deferred s i)
      (combineDraw (m := fun _ => ENNReal) oracleRoles (bitzFrontProtocolSpec (C.source s)
        (C.system s)) (fun _ => C.tailSpec s) (bitzFrontRoundError (C.source s) (C.system s))
        fun _ => ledgerError (C.tailEvents s) (C.tailSpec s)) :=
  @bitzFrontExchange_checked (H.Bundle s) _ _ (C.system s) (C.bits s) (C.source s) (C.tailSpec s)
    (C.tailUniform s) (fun q => C.tail s i q (C.afterHead s t q) v) large r d _ _
    fun q d' => tail s runs i q (C.afterHead s t q) v r d'

end BinaryJoltQed.Piop.Composition.Full.Spine.BigintParts
