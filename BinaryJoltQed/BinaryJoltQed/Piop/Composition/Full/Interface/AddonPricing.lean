import BinaryJoltQed.Piop.Composition.Full.Interface.PricedExchange

/-!
# Exact pricing of add-on exchanges

An add-on exchange is a short protocol between the host's stages. Its ledger rows must price it
exactly (`ExactlyPricedBy`): every priced draw has a row, and every path uses all of them. This
file proves that for add-on exchanges, one at a time.

A prover message draws nothing, so it needs no row (`ExactlyPricedBy.message`). Absorbs and checks
of the ledger have no node, so they may stand anywhere in the rows (`ExactlyPricedBy.of_nodes_eq`).
A plain draw of the epoch-1 ledger has one node, or none when it draws nothing
(`length_ledgerNodes_plainLinear`).

Rust draws some coefficient vectors one element at a time. The spec draws each such vector as one
challenge, as the ledger does. `runDuplexFrom_drawScalars_bind` shows the two give the same wire
when the vector fits one draw (`drawFits`).

## Main definitions

* `productReadsProtocolSpec`, `productReadsEvents`: the product's count and read coefficients
  after the cycle stage, and their ledger rows.
* `bigintPointGroups`, `bigintRegistrationProtocolSpec`: the Xbigint registration, its class
  points and its gather coefficients.
* `bigintRecordsProtocolSpec`: the Xbigint record phase and increment after the cycle stage.

## Main results

* `ExactlyPricedBy.of_nodes_eq`: rows with the same nodes price the same protocols.
* `ExactlyPricedBy.message`: a prover message in front adds no row.
* `productReads_exactlyPricedBy`: the product reads are exactly priced by their rows.
* `bigintRegistration_exactlyPricedBy`: the Xbigint registration is exactly priced by its rows.
* `bigintRecords_exactlyPricedBy`: the Xbigint records are exactly priced by their rows.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive Interaction PFunctor Interaction.TwoParty.Lens
open Verifier.Transcript (F128)
open Ledger (ChallengeGroup GroupKind group)
open Ledger.Epoch1 (coordinates)

/-! ### Moves that take no row -/

/-- **Rows with the same nodes price the same protocols.** Exact pricing reads only the ledger
nodes of the rows. So absorbs and checks, which have no node, change nothing. -/
theorem ExactlyPricedBy.of_nodes_eq {e e' : List Ledger.Full.Event} {p : OracleProtocolSpec}
    (same : ledgerNodes e = ledgerNodes e') (h : ExactlyPricedBy e p) : ExactlyPricedBy e' p where
  priced := by
    intro n draw
    rw [← same]
    exact h.priced n draw
  exact path := by
    rw [← same]
    exact h.exact path

/-- **A prover message takes no row.** The prover moves, so the verifier draws nothing. -/
theorem drawWidth_message (X : Type) : drawWidth oracleRoles (OraclePos.message X) = 0 := by
  unfold drawWidth
  rw [ite_eq_right]
  rintro ⟨sender, -⟩
  cases sender

/-- **A prover message in front is free.** Every continuation of the message is exactly priced by
the same rows `es`. Then the message followed by its continuation is exactly priced by `es`.

The message has width zero and no ledger node. Its value may choose the continuation. -/
theorem ExactlyPricedBy.message {X : Type} {es : List Ledger.Full.Event}
    {rest : X → OracleProtocolSpec} (h : ∀ x, ExactlyPricedBy es (rest x)) :
    ExactlyPricedBy es (OracleProtocolSpec.message X rest) where
  priced := by
    rintro ⟨n, own⟩ draw
    rcases n with root | ⟨x, m⟩
    · cases own
    · change drawWidth oracleRoles (OraclePos.message X) + challengeIndex oracleRoles (rest x) m < _
      rw [drawWidth_message, Nat.zero_add]
      exact (h x).priced ⟨m, own⟩ draw
  exact := by
    rintro ⟨x, path⟩
    change drawWidth oracleRoles (OraclePos.message X) + drawsOn oracleRoles (rest x) path = _
    rw [drawWidth_message, Nat.zero_add, (h x).exact path]

/-- **A plain draw of the epoch-1 ledger has one node, or none.** A plain draw of `n`
coefficients is left out of the ledger when `n` is zero. Otherwise it is one priced squeeze with
one part, so it has one node. -/
theorem length_ledgerNodes_plainLinear (site : Ledger.Epoch1.Site) (n : ℕ) :
    (ledgerNodes (Ledger.Full.lift (Ledger.Epoch1.plainLinear site n))).length =
      if n = 0 then 0 else 1 := by
  cases n with
  | zero => rfl
  | succ m => rfl

/-- **A plain draw of the epoch-1 ledger prices one vector challenge.** The draw of `n`
coefficients at `site` prices a challenge of `n` field elements. When `n` is zero, the ledger has
no row and the challenge has one value. -/
theorem exactlyPricedBy_plainLinear (site : Ledger.Epoch1.Site) (n : ℕ)
    {es : List Ledger.Full.Event} {rest : OracleProtocolSpec} (h : ExactlyPricedBy es rest) :
    ExactlyPricedBy (Ledger.Full.lift (Ledger.Epoch1.plainLinear site n) ++ es)
      (OracleProtocolSpec.challenge (Fin n → F128) rest) := by
  refine ExactlyPricedBy.challenge ?_ h
  rw [length_ledgerNodes_plainLinear, drawWidth_challenge]
  by_cases zero : n = 0
  · rw [ite_eq_left zero, ite_eq_left ((subsingleton_vector_iff F128 _).2 zero)]
  · rw [ite_eq_right zero,
      ite_eq_right fun single => zero ((subsingleton_vector_iff F128 _).1 single)]

/-! ### The product reads after the cycle stage -/

/-- **The product's exchange after the cycle stage.** The prover sends the product's count, one
field element. The verifier then draws one coefficient per column read, `reads` in all.

Read it as a message of `F128`, then a challenge of a vector of `reads` field elements. Rust draws
the coefficients one at a time, with nothing between them. `runDuplexFrom_drawScalars_bind` shows
that this is one vector draw on the wire when `reads` fits one draw (`drawFits`).
`crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::read_cycles`,
`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::RegisteredProduct::residual`,
`crates/binary-jolt-verifier/src/bitz/bridge/reads.rs::ReadPlan::column_claim` -/
abbrev productReadsProtocolSpec (reads : ℕ) : OracleProtocolSpec :=
  OracleProtocolSpec.message F128 fun _ =>
    OracleProtocolSpec.challenge (Fin reads → F128) OracleProtocolSpec.done

/-- **The ledger rows of the product's exchange.** The absorb of the count, the advice check, then
one plain draw of `reads` coefficients. These are the rows of one product in the cycle stage.
`crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::read_cycles` -/
def productReadsEvents (product : Ledger.Epoch1.Product) (reads : ℕ) : List Ledger.Full.Event :=
  Ledger.Full.lift ([.absorb (.productCount product), .check (.productAdvice product)] ++
    Ledger.Epoch1.plainLinear (.productReads product) reads)

/-- **The product reads are exactly priced by their rows.** The count is a prover message, so it
needs no row. The absorb and the advice check have no node. The plain draw prices the vector of
read coefficients, or is left out with it when there is no read.
`crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::read_cycles` -/
theorem productReads_exactlyPricedBy (product : Ledger.Epoch1.Product) (reads : ℕ) :
    ExactlyPricedBy (productReadsEvents product reads) (productReadsProtocolSpec reads) := by
  have draw := exactlyPricedBy_plainLinear (.productReads product) reads exactlyPricedBy_done
  rw [List.append_nil] at draw
  refine ExactlyPricedBy.message fun _ => ExactlyPricedBy.of_nodes_eq ?_ draw
  simp [productReadsEvents]
  rfl

/-! ### The Xbigint registration -/

/-- **The class points of the Xbigint registration.** Each occupied class draws a point of its
`logRecords` coordinates, in its own relation. These are the groups of the registration phase.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::RegisteredBigint::register` -/
def bigintPointGroups (records : Ledger.Full.BigintRecords) : List ChallengeGroup :=
  records.classes.zipIdx.flatMap fun (bigint, relation) =>
    group (.point bigint.logRecords) relation

/-- **The Xbigint registration exchange.** The verifier draws the class points in one phase,
`points` field elements in all. It then draws `gathers` gather coefficients: one per native
endpoint, then two per class.

Rust draws the gather coefficients one at a time, with nothing between them. The spec draws them
as one vector, as the ledger does. `runDuplexFrom_drawScalars_bind` shows that the two give the
same wire when `gathers` fits one draw (`drawFits`).
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs:302` (`RegisteredBigint::register`),
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs:350` (`RegisteredBigint::register`),
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs:367` (`RegisteredBigint::register`) -/
abbrev bigintRegistrationProtocolSpec (points gathers : ℕ) : OracleProtocolSpec :=
  OracleProtocolSpec.challenge (Fin points → F128)
    (OracleProtocolSpec.challenge (Fin gathers → F128) OracleProtocolSpec.done)

/-- **The Xbigint registration is exactly priced by its rows.** The rows are the registration
phase over the class points, then one plain draw of the gather coefficients. Each prices one
vector challenge, or is left out with it when the vector is empty.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::RegisteredBigint::register` -/
theorem bigintRegistration_exactlyPricedBy (records : Ledger.Full.BigintRecords) :
    ExactlyPricedBy records.registrationEvents
      (bigintRegistrationProtocolSpec (coordinates (bigintPointGroups records))
        (records.endpoints + 2 * records.classes.length)) := by
  have last := exactlyPricedBy_vectorDraw .bigintGathers (guard := .plain)
    (group (.linear (records.endpoints + 2 * records.classes.length)) 0) rfl exactlyPricedBy_done
  rw [coordinates_group, List.append_nil] at last
  exact exactlyPricedBy_vectorDraw .bigintRegistration (bigintPointGroups records) rfl last

/-! ### The Xbigint records after the cycle stage -/

/-- **The Xbigint records exchange after the cycle stage.** The verifier draws the record phase,
`coefficients` field elements in all. It then draws the column-read coefficient of the Xbigint
increment, which the cycle stage always sends.

Read it as two vector challenges and no prover message; the second has one coordinate. Rust draws
that coefficient as one scalar (`FieldTranscript::challenge`), which is the configured join's
`Integer.Bridge.bigintSpec`; this spec draws a vector of one coordinate in its place, and the
ledger's rows price both (`bigintRecords_exactlyPricedBy`, `bigintSpec_exactlyPricedBy`).
`crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::read_cycles`,
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::RegisteredBigint::prepare`,
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::increment_claim`,
`crates/binary-jolt-verifier/src/bitz/bridge/reads.rs:155`,
`crates/binary-jolt-verifier/src/bitz/bridge/mod.rs::draw` -/
abbrev bigintRecordsProtocolSpec (coefficients : ℕ) : OracleProtocolSpec :=
  OracleProtocolSpec.challenge (Fin coefficients → F128)
    (OracleProtocolSpec.challenge (Fin 1 → F128) OracleProtocolSpec.done)

/-- **The Xbigint records are exactly priced by their rows.** The rows are the record phase,
then the increment's plain draw of one coefficient. Each prices one vector challenge; the record
phase is left out with its vector when that vector is empty.
`crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::read_cycles` -/
theorem bigintRecords_exactlyPricedBy (records : Ledger.Full.BigintRecords) :
    ExactlyPricedBy records.recordEvents
      (bigintRecordsProtocolSpec (coordinates records.recordGroups)) := by
  have last := exactlyPricedBy_vectorDraw .bigintIncrement (guard := .plain)
    (group (.linear 1) 0) rfl exactlyPricedBy_done
  rw [coordinates_group, List.append_nil] at last
  exact exactlyPricedBy_vectorDraw .bigintRecord records.recordGroups rfl last

end BinaryJoltQed.Piop.Composition.Full
