import BinaryJoltQed.Piop.Composition.Full.Spine.Bigint.OuterCertificate
import BinaryJoltQed.Piop.Integer.Exponent.Defs.Protocol
import BinaryJoltQed.Piop.Integer.Proofs.Bigint.OnHost

/-!
# The Xbigint front's tail where the forest runs alone

After its head, the BitZ front commits the auxiliary payload and runs the exponent forest
(`crates/binary-jolt-verifier/src/bitz/front.rs:463` and `:391`). Where the Keccak GKR is off or
the forest has no layer, no tick is shared
(`crates/binary-jolt-verifier/src/bitz/front.rs::verify_exponent`, in `verify_exponent`), and the
tail is the library's exponent front (`Integer.exponentFront`) on the configured bits. On the host
it reads those bits through the host's commitments and hands the host's commitments on
(`Integer.onHost`); the auxiliary payload stays an oracle of the tail's own scope.

## Main definitions

* `FrontTail.Lone`: the forest shares no tick with the Keccak GKR.
* `FrontTail.loneUniform`: the library's uniform challenges on the tail's protocol.
* `FrontTail.loneExchange`: the tail's exchange there, the library's exponent front on the
  host's bundle, with the library's uniform challenges.
* `BigintParts.TailHosted`: where the shape has an Xbigint front, the tail runs a script on a
  projection of the host's bundle and hands that bundle on.

## Main statements

* `FrontTail.spec_of_lone`: where the forest runs alone, the tail's protocol is the library's.
* `FrontTail.loneUniform_heq`: the lone tail's uniform challenges are the library's.
* `FrontTail.loneExchange_keepsData`: the lone tail keeps the host's data.
* `BigintParts.tailKeeps_of_hosted`: a hosted tail keeps the host's data (`TailKeeps`).
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Spine

open Interactive Interaction
open Ledger.Full (FullShape)
open Ledger.Epoch1 (FrontShape)
open Integer (BitQuery ExponentClaims ExponentSchedule KeepsData exponentFront
  exponentFrontProtocolSpec onHost onHost_keepsData)

/-- Moving the forest to an equal bit width does not change the exponent front's protocol. -/
theorem exponentFrontProtocolSpec_cast {a b : ℕ} (h : a = b) (schedule : ExponentSchedule a)
    (sources : Integer.LeafSources) :
    exponentFrontProtocolSpec (h ▸ schedule) sources =
      exponentFrontProtocolSpec schedule sources := by
  subst h
  rfl

namespace FrontTail

variable {J : OracleBundle} {full : FullShape} {front : FrontShape} (T : FrontTail J full front)

/-- **The forest shares no tick with the Keccak GKR**: Keccak is off, or the forest has no
layer. The verifier runs the forest in shared ticks only with the Keccak chains
(`crates/binary-jolt-verifier/src/bitz/front.rs::verify_exponent`, in `verify_exponent`). -/
def Lone : Prop :=
  full.keccak = none ∨ T.schedule.layerCount = 0

/-- **Where the forest runs alone, the tail's protocol is the library's exponent front.** -/
theorem spec_of_lone {T : FrontTail J full front} (lone : T.Lone) :
    T.spec = exponentFrontProtocolSpec T.schedule T.sources := by
  unfold FrontTail.spec frontForestProtocolSpec
  rcases lone with h | h
  · rw [h]
  · split
    · simp only [h, lt_self_iff_false, ↓reduceIte]
    · rfl

/-- The forest at the leaf sources' bit width, which the plan's width equals. -/
def loneSchedule (bits : front.plan.logBits = T.sources.system.logBits) :
    ExponentSchedule T.sources.system.logBits :=
  bits ▸ T.schedule

/-- Where the forest runs alone, the library's front at `loneSchedule` has the tail's
protocol. -/
theorem loneSpec_eq {T : FrontTail J full front} (lone : T.Lone)
    (bits : front.plan.logBits = T.sources.system.logBits) :
    exponentFrontProtocolSpec (T.loneSchedule bits) T.sources = T.spec :=
  (exponentFrontProtocolSpec_cast bits T.schedule T.sources).trans (spec_of_lone lone).symm

/-- **The library's uniform challenges, on the tail's protocol**: the library's instance for its
exponent front at `loneSchedule` (`Integer.exponentFrontUniformChallenges`), moved along
`loneSpec_eq`. -/
@[reducible] def loneUniform (lone : T.Lone)
    (bits : front.plan.logBits = T.sources.system.logBits) :
    Choreo.HasUniformChallenges T.spec :=
  cast (congrArg Choreo.HasUniformChallenges (loneSpec_eq lone bits))
    (Integer.exponentFrontUniformChallenges (T.loneSchedule bits) T.sources)

/-- The lone tail's uniform challenges are the library's, up to the equation of protocols. -/
theorem loneUniform_heq (lone : T.Lone) (bits : front.plan.logBits = T.sources.system.logBits) :
    HEq (T.loneUniform lone bits)
      (Integer.exponentFrontUniformChallenges (T.loneSchedule bits) T.sources) :=
  cast_heq _ _

/-- **The tail's exchange where the forest runs alone.** It runs the library's exponent front
(`Integer.exponentFront`) at the bit query `query` on the configured bits, which it reads from
the host's bundle through `configured`, maps the claims it returns with `result`, and hands the
host's bundle on. Its challenges are the library's uniform draws (`loneUniform`). It commits the
auxiliary payload (`crates/binary-jolt-verifier/src/bitz/front.rs:463`) and runs the forest
(`crates/binary-jolt-verifier/src/bitz/front.rs::verify_exponent`). The route does not change it. -/
def loneExchange {R Out : Type} (lone : T.Lone)
    (bits : front.plan.logBits = T.sources.system.logBits)
    (configured : OracleMap J T.sources.bundle) (query : BitQuery T.sources.system)
    (result : ExponentClaims T.sources (T.loneSchedule bits) → Out) :
    StageExchange J R Out T.spec where
  uniform := T.loneUniform lone bits
  protocol _ := onHost configured
    (loneSpec_eq lone bits ▸ (exponentFront T.sources (T.loneSchedule bits) query).mapStmt result)
  public_eq _ _ := rfl

/-- **The lone tail keeps the host's data**: on every route, data and transcript its run ends
with the host's data it started from. -/
theorem loneExchange_keepsData {R Out : Type} (lone : T.Lone)
    (bits : front.plan.logBits = T.sources.system.logBits)
    (configured : OracleMap J T.sources.bundle) (query : BitQuery T.sources.system)
    (result : ExponentClaims T.sources (T.loneSchedule bits) → Out) (r : R) :
    KeepsData ((T.loneExchange (R := R) lone bits configured query result).protocol r) :=
  onHost_keepsData _ _

end FrontTail

namespace BigintParts

variable {H : HostObjects} (C : BigintParts H)

/-- **The front's tail runs on a projection of the host's bundle.** Where the shape has an
Xbigint front, at every bit query, transcript and route the tail is a script that reads its
input oracles through a map from the host's bundle and hands the host's bundle on
(`Integer.onHost`). The lone tail is one (`FrontTail.loneExchange`), by definition. -/
def TailHosted : Prop :=
  ∀ s, frontRuns s = true → ∀ (i : H.Instance s) (q : BitQuery (C.system s))
    (t : H.Transcript s) (v : H.Draws s .beforeOuter) (r : H.Route s),
    ∃ (In Out : OracleBundle) (proj : OracleMap (H.Bundle s) In)
      (inner : Choreo .oracle (.base In) Out Unit Unit (C.Fronted s × H.Transcript s)
        (C.tailParts s).spec),
      (C.tail s i q t v).protocol r = onHost proj inner

/-- **A hosted tail keeps the host's data.** -/
theorem tailKeeps_of_hosted (hosted : C.TailHosted) : C.TailKeeps := fun s hs i q t v r => by
  obtain ⟨_, _, proj, inner, h⟩ := hosted s hs i q t v r
  rw [h]
  exact onHost_keepsData proj inner

end BigintParts

end BinaryJoltQed.Piop.Composition.Full.Spine
