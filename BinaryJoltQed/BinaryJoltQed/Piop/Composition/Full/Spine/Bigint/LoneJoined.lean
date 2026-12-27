import BinaryJoltQed.Piop.Composition.Full.Spine.Bigint.ForestError
import BinaryJoltQed.Piop.Composition.Full.Spine.SegmentLift

/-!
# The lone Xbigint tail on the joined bundle

After its head, the BitZ front commits the auxiliary payload and runs the exponent forest
(`crates/binary-jolt-verifier/src/bitz/front.rs:439` and `:388`). The payload is committed after
the head's prime and bit query, so it is not among the commitments the host supplies; the later
openings read it beside them. So the tail hands on more than it reads: the host's bundle joined
with the payload's oracles. `FrontTail.loneExchange` drops the payload (`Integer.onHost`); this
file runs the same library front with `Integer.onHostJoin`, which keeps it.

The exchange takes the bundle `Post` that the later stages read and the map `glue` that builds it
from the host's bundle and the library front's output oracles (the configured bits, with the
payload when the forest has a nonterminal level). A map `strip` that reads the host's part back
with `strip (glue x) = x.1` shows that the tail keeps the host's data.

## Main definitions

* `FrontTail.loneJoinExchange`: the lone tail's exchange from the host's bundle to `Post`.

## Main statements

* `checked_castSpec`: a certificate moves along an equation of protocols.
* `FrontTail.loneJoinExchange_keepsBase`: the host's part of the output data is the input data.
* `FrontTail.loneJoinExchange_uniform`: the exchange draws with the library's uniform challenges.
* `BigintParts.loneJoin_checked`: where the forest runs alone, the exchange carries a true bit
  query to the library's exponent claims, read on the output bundle, at the ledger's error of
  the tail's rows.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Spine

open Interactive Interaction
open Router.Slots (Checked Errors)
open Spec.Full.Epoch1 (Shape)
open Integer (BitQuery ExponentClaims bitQueryLanguage exponentClaimsLanguage exponentFront
  exponentOracles onHostJoin)

/-- **A certificate moves along an equation of protocols**, with the uniform draws and the errors
moved along the same equation. -/
theorem checked_castSpec {O M : OracleBundle} {A : Type} {p q : OracleProtocolSpec} (h : p = q)
    [inst : Choreo.HasUniformChallenges p] {s : Choreo .oracle (.base O) M Unit Unit A p}
    {d : O.Data} {state : Prop} {post : A → M.Data → Prop} {err : Errors p}
    (cert : Checked s d state post err) :
    letI := cast (congrArg Choreo.HasUniformChallenges h) inst
    Checked (h ▸ s : Choreo .oracle (.base O) M Unit Unit A q) d state post
      (cast (congrArg Errors h) err) := by
  subst h
  exact cert

/-- A certificate survives a map of the output statement. -/
private theorem checked_mapStmt {O M : OracleBundle} {A A' : Type} {p : OracleProtocolSpec}
    [Choreo.HasUniformChallenges p] {s : Choreo .oracle (.base O) M Unit Unit A p}
    {f : A → A'} {d : O.Data} {state : Prop} {post : A' → M.Data → Prop} {err : Errors p}
    (cert : Checked s d state (fun a data => post (f a) data) err) :
    Checked (s.mapStmt f) d state post err := by
  unfold Checked at cert ⊢
  simpa only [Choreo.eval_mapStmt] using cert

namespace FrontTail

variable {J : OracleBundle} {full : Ledger.Full.FullShape} {front : Ledger.Epoch1.FrontShape}
  (T : FrontTail J full front)

/-- **The lone tail's exchange on the joined bundle.** It runs the library's exponent front
(`Integer.exponentFront`) at the bit query `query` on the configured bits, which it reads from
the host's bundle through `configured`, and maps the claims it returns with `result`, as
`loneExchange` does. Unlike `loneExchange` it ends with `glue` of the host's bundle and the
front's output oracles, so the auxiliary payload it commits
(`crates/binary-jolt-verifier/src/bitz/front.rs:439`) stays for the later openings. Its
challenges are the library's uniform draws (`loneUniform`). The route does not change it. -/
def loneJoinExchange {R Out : Type} {Post : OracleBundle} (lone : T.Lone)
    (bits : front.plan.logBits = T.sources.system.logBits)
    (configured : OracleMap J T.sources.bundle)
    (glue : OracleMap (J.sum (exponentOracles T.sources (T.loneSchedule bits))) Post)
    (query : BitQuery T.sources.system)
    (result : ExponentClaims T.sources (T.loneSchedule bits) → Out) :
    BundleExchange J Post R Out T.spec where
  uniform := T.loneUniform lone bits
  protocol _ := onHostJoin configured glue
    (loneSpec_eq lone bits ▸ (exponentFront T.sources (T.loneSchedule bits) query).mapStmt result)
  public_eq _ _ := rfl

variable {R Out : Type} {Post : OracleBundle} (lone : T.Lone)
  (bits : front.plan.logBits = T.sources.system.logBits)
  (configured : OracleMap J T.sources.bundle)
  (glue : OracleMap (J.sum (exponentOracles T.sources (T.loneSchedule bits))) Post)
  (query : BitQuery T.sources.system)
  (result : ExponentClaims T.sources (T.loneSchedule bits) → Out)

/-- **The joined lone tail keeps the host's data.** If `strip` reads the host's part back from
`glue`, then on every route, data and transcript the host's part of the output data is the data
the run started from. -/
theorem loneJoinExchange_keepsBase {strip : OracleMap Post J}
    (law : ∀ x, strip.f (glue.f x) = x.1) (r : R) (d : J.Data)
    (tr : Generic.Transcript oracleRoles T.spec) :
    strip.f (((T.loneJoinExchange lone bits configured glue query result).protocol r).eval d
      tr).2.2 = d :=
  Integer.onHostJoin_keepsBase _ law _ d tr

/-- **The joined lone tail draws with the library's uniform challenges**
(`Integer.exponentFrontUniformChallenges`), up to the equation of protocols. -/
theorem loneJoinExchange_uniform :
    HEq (T.loneJoinExchange (R := R) lone bits configured glue query result).uniform
      (Integer.exponentFrontUniformChallenges (T.loneSchedule bits) T.sources) :=
  T.loneUniform_heq lone bits

end FrontTail

namespace BigintParts

variable {H : HostObjects} (C : BigintParts H)

/-- **Where the forest runs alone, the joined tail is certified at the ledger's error.** At a
shape with an Xbigint front whose forest shares no tick with the Keccak GKR, the joined lone
tail at the bit query `query`, on the host's data `d`, accepts with an output that meets `post`
only after a bad draw unless `query` is true on the configured bits. The end claim `post` may
read the output bundle, and so the payload: `finish` asks that it imply the library's exponent
claims (`Integer.exponentClaimsLanguage`) on the front's output oracles. The draws are the
library's (`FrontTail.loneUniform`), and the error is the one the ledger charges the tail's rows.

The proof chains the library's soundness (`Integer.exponentFront_round_by_round_sound`), the lift
to the host (`Integer.onHostJoin_checked`) and the price bound
(`BigintParts.loneTail_chargedBelow`).
`crates/binary-jolt-verifier/src/bitz/front.rs:439` (`auxiliary::commit_stream`),
`crates/binary-jolt-verifier/src/bitz/front.rs::verify_exponent` -/
theorem loneJoin_checked {s : Shape} (runs : frontRuns s = true) (lone : (C.tailParts s).Lone)
    (bits : (xbigintArithmeticFront s).front.plan.logBits =
      (C.tailParts s).sources.system.logBits)
    (configured : OracleMap (H.Bundle s) (C.tailParts s).sources.bundle) {Post : OracleBundle}
    (glue : OracleMap ((H.Bundle s).sum
      (exponentOracles (C.tailParts s).sources ((C.tailParts s).loneSchedule bits))) Post)
    (query : BitQuery (C.tailParts s).sources.system) {R Out : Type}
    (result : ExponentClaims (C.tailParts s).sources ((C.tailParts s).loneSchedule bits) → Out)
    (r : R) (d : (H.Bundle s).Data) {post : Out → Post.Data → Prop}
    (finish : ∀ c o, post (result c) (glue.f (d, o)) → (c, o) ∈
      exponentClaimsLanguage (C.tailParts s).sources ((C.tailParts s).loneSchedule bits)) :
    letI := (C.tailParts s).loneUniform lone bits
    Checked (((C.tailParts s).loneJoinExchange lone bits configured glue query result).protocol r)
      d ((query, (C.tailParts s).sources.bitsOf (configured.f d)) ∈
        bitQueryLanguage (C.tailParts s).sources.system)
      post (ledgerError (C.tailEvents s) (C.tailSpec s)) :=
  letI := (C.tailParts s).loneUniform lone bits
  Router.Slots.Checked.mono_errors
    (Integer.onHostJoin_checked (checked_castSpec (FrontTail.loneSpec_eq lone bits)
      (checked_mapStmt (Router.Slots.Checked.of_sound
        (Integer.exponentFront_round_by_round_sound _ _) id fun _ h => finish _ _ h))))
    (C.loneTail_chargedBelow runs lone bits)

end BigintParts

end BinaryJoltQed.Piop.Composition.Full.Spine
