import BinaryJoltQed.Piop.Composition.Full.Interface.Offsets
import BinaryJoltQed.Piop.Integer.Bridge.Defs.Coverage
import BinaryJoltQed.Piop.Ledger.Defs.Full.Schedule

/-!
# Exact pricing of a fixed exchange

A segment of the verifier is exactly priced by its rows when every priced draw has a row and
every path uses all of them (`ExactlyPricedBy`). This file proves that for real exchanges, as a
pattern for the others.

A vector draw of the ledger (`Ledger.Full.draw`) is one challenge move of the protocol: a vector
of field elements. The ledger leaves the draw out when it has no coordinate. The protocol's move
is then a vector of length zero, which has one value and needs no row. So the two agree in both
cases (`exactlyPricedBy_vectorDraw`).

The example is the registration of M's coverage (`coverageProtocolSpec`). The verifier draws the
membership point, then the gather coefficients. Its rows are the membership draw and one plain
draw of the coefficients (`coverage_exactlyPricedBy`).

## Main results

* `exactlyPricedBy_done`, `ExactlyPricedBy.challenge`: the empty protocol, and a challenge in
  front of an exactly priced protocol.
* `exactlyPricedBy_vectorDraw`: a vector draw of the ledger prices one vector challenge.
* `coverage_exactlyPricedBy`: the coverage registration is exactly priced by its two draws.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive Interaction PFunctor Interaction.TwoParty.Lens
open Verifier.Transcript (F128)
open Ledger (ChallengeGroup GroupKind group)
open Ledger.Epoch1 (coordinates)

/-- **The empty protocol is exactly priced by no rows.** -/
theorem exactlyPricedBy_done : ExactlyPricedBy [] OracleProtocolSpec.done where
  priced := pricedBy_done []
  exact _ := rfl

open Classical in
/-- **A challenge takes a row exactly when it has more than one value.** -/
theorem drawWidth_challenge (C : Type) :
    drawWidth oracleRoles (OraclePos.challenge C) = if Subsingleton C then 0 else 1 := by
  by_cases h : Subsingleton C
  · rw [ite_eq_left h, drawWidth, ite_eq_right]
    exact fun hc => hc.2 h
  · rw [ite_eq_right h, drawWidth, ite_eq_left]
    exact ⟨rfl, h⟩

/-- **A challenge in front of an exactly priced protocol.** The rows `e₁` have as many nodes as
the challenge takes: one if it has more than one value, none otherwise. Then `e₁` followed by the
rows of the rest exactly price the whole protocol. -/
theorem ExactlyPricedBy.challenge {C : Type} {e₁ es : List Ledger.Full.Event}
    {rest : OracleProtocolSpec}
    (width : (ledgerNodes e₁).length = drawWidth oracleRoles (OraclePos.challenge C))
    (h : ExactlyPricedBy es rest) :
    ExactlyPricedBy (e₁ ++ es) (OracleProtocolSpec.challenge C rest) where
  priced := by
    rintro ⟨n, own⟩ draw
    rw [ledgerNodes_append, List.length_append, width]
    rcases n with root | ⟨b, m⟩
    · have one : drawWidth oracleRoles (OraclePos.challenge C) = 1 := by
        rw [drawWidth, ite_eq_left]
        exact ⟨rfl, draw⟩
      change 0 < _
      omega
    · have bound : challengeIndex oracleRoles rest m < _ := h.priced ⟨m, own⟩ draw
      change drawWidth oracleRoles (OraclePos.challenge C) + challengeIndex oracleRoles rest m < _
      omega
  exact := by
    rintro ⟨b, path⟩
    change drawWidth oracleRoles (OraclePos.challenge C) + drawsOn oracleRoles rest path = _
    rw [h.exact path, ledgerNodes_append, List.length_append, width]

/-- **A vector of `n` values from a set with two points has one value exactly when `n = 0`.** -/
theorem subsingleton_vector_iff (X : Type) [Nontrivial X] (n : ℕ) :
    Subsingleton (Fin n → X) ↔ n = 0 := by
  constructor
  · intro single
    by_contra pos
    obtain ⟨x, y, ne⟩ := exists_pair_ne X
    exact ne (congrFun (single.elim (fun _ => x) (fun _ => y)) ⟨0, Nat.pos_of_ne_zero pos⟩)
  · rintro rfl
    infer_instance

/-- A group draws the coordinates of its kind. -/
theorem coordinates_group (kind : GroupKind) (relation : ℕ) :
    coordinates (group kind relation) = kind.len := by
  unfold group
  split_ifs with h
  · simp [coordinates, h]
  · simp [coordinates]

/-- **A priced vector draw has one node, or none when it draws nothing.** -/
theorem ledgerNodes_draw_length (site : Ledger.Full.Site) {guard : Ledger.Epoch1.Guard}
    (groups : List ChallengeGroup) (priced : guard.priced = true) :
    (ledgerNodes (Ledger.Full.draw site guard groups)).length =
      if coordinates groups = 0 then 0 else 1 := by
  unfold Ledger.Full.draw
  split_ifs <;>
    simp [ledgerNodes, Ledger.Full.Event.nodes, Ledger.Full.Squeeze.nodes, priced]

/-- **A vector draw of the ledger prices one vector challenge.** The draw at `site` under a
priced `guard` draws the coordinates of `groups`. The protocol's challenge is a vector of that
many field elements. When there is no coordinate, the ledger has no row and the challenge has
one value, so both sides are empty.

`guard` must be priced: an unpriced draw, such as a WHIR query, has no ledger node.
`crates/binary-jolt-verifier/src/grinding/phase.rs::PhaseSite` -/
theorem exactlyPricedBy_vectorDraw (site : Ledger.Full.Site) {guard : Ledger.Epoch1.Guard}
    (groups : List ChallengeGroup) (priced : guard.priced = true) {es : List Ledger.Full.Event}
    {rest : OracleProtocolSpec} (h : ExactlyPricedBy es rest) :
    ExactlyPricedBy (Ledger.Full.draw site guard groups ++ es)
      (OracleProtocolSpec.challenge (Fin (coordinates groups) → F128) rest) := by
  refine ExactlyPricedBy.challenge ?_ h
  rw [ledgerNodes_draw_length site groups priced, drawWidth_challenge]
  by_cases zero : coordinates groups = 0
  · rw [ite_eq_left zero, ite_eq_left ((subsingleton_vector_iff F128 _).2 zero)]
  · rw [ite_eq_right zero,
      ite_eq_right fun single => zero ((subsingleton_vector_iff F128 _).1 single)]

/-- **The coverage registration is exactly priced by its two draws.** The membership draw has the
coordinates of the membership point. The plain draw has one coefficient per endpoint and per
membership claim.

* `points` says that the membership groups draw `logRecords` coordinates, as Rust's
  `membership_groups` does.
* `priced` says that the membership guard is priced. With no coordinate, the ledger has no
  membership row, and the challenge has one value.

`crates/binary-jolt-verifier/src/bitz/bridge/coverage.rs::RegisteredCoverage::register` -/
theorem coverage_exactlyPricedBy (logRecords endpointCount : ℕ)
    (membership gathers : Ledger.Full.Site)
    {guard : Ledger.Epoch1.Guard} (groups : List ChallengeGroup) (priced : guard.priced = true)
    (points : coordinates groups = logRecords) :
    ExactlyPricedBy
      (Ledger.Full.draw membership guard groups ++
        Ledger.Full.plainLinear gathers (endpointCount + 2))
      (Integer.Bridge.coverageProtocolSpec logRecords endpointCount) := by
  subst points
  have last := exactlyPricedBy_vectorDraw gathers (guard := .plain)
    (group (.linear (endpointCount + 2)) 0) rfl exactlyPricedBy_done
  rw [coordinates_group, List.append_nil] at last
  exact exactlyPricedBy_vectorDraw membership groups priced last

end BinaryJoltQed.Piop.Composition.Full
