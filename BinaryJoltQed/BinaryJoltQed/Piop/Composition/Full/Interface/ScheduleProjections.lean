import BinaryJoltQed.Piop.Composition.Full.Defs.Schedule.Addons
import BinaryJoltQed.Piop.Composition.Full.Interface.WireChain

/-!
# The schedule's stage tables as projections of the decomposition

The schedule keeps several tables over its stages: their order, the body, the ledger sections,
which stages the add-ons cover, which are extensions, which exchanges run at each, and the
stages of each exchange. The decomposition `hostSegments` records the order, the parts and the
sections in one list. This file says how each table reads off that list.

## The tables and their lemmas

* `Stage.all` is the list's stages (`hostSegments_stages`).
* `Stage.body` is the stages of the list without its last segment (`body_eq_hostSegments`).
* `Stage.ledgerSection` is each segment's section (`hostSegments_ledgerSection`).
* `Stage.addonOwned` is whether a segment's part belongs to an add-on (`addonOwned_eq_isAddon`).
* `Stage.isExtension` adds the image of a committed program and the advice to the add-ons'
  stages (`isExtension_eq_isAddon_or`). The decomposition marks those three as the host's, so
  this table is not a projection alone.
* `Stage.exchanges` names the position of each segment's part (`exchanges_position`). Every
  add-on segment but `keccakFinish` has an exchange (`exchanges_ne_nil`). Some exchange of each
  position may run at its anchor (`ExchangePosition.segmentStage_exchanges`). Which add-ons run
  there is not recorded in the decomposition.
* `Addon.stagesAt` is the stages of the list whose exchanges include the add-on at the position
  (`stagesAt_eq_filter`). Each lies at that position (`stagesAt_position`).

All of these hold by evaluation over the fixed list.

## Main definitions

* `StagePart.position?`: the position of an add-on part, whether it anchors or is carried.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Schedule

/-- **The position of an add-on part.** An anchor and a carried stage both name their position.
A host part has none. -/
def StagePart.position? : StagePart → Option ExchangePosition
  | .host => none
  | .exchanges p => some p
  | .carried p => some p

/-- **The add-ons cover exactly the stages whose part is theirs.** -/
theorem addonOwned_eq_isAddon : ∀ e ∈ hostSegments, e.stage.addonOwned = e.part.isAddon := by
  decide

/-- **The extension stages are the add-ons' stages, the image and the advice.** The image of a
committed program and the two advice stages are host parts in the decomposition. -/
theorem isExtension_eq_isAddon_or : ∀ e ∈ hostSegments,
    e.stage.isExtension =
      (e.part.isAddon || [Stage.memoryImage, .adviceReduction, .adviceOpening].contains e.stage) := by
  decide

/-- **Each exchange at a stage runs at the position of the stage's part.** -/
theorem exchanges_position :
    ∀ e ∈ hostSegments, ∀ x ∈ e.stage.exchanges, e.part.position? = some x.2 := by
  decide

/-- **Some exchange of each position may run at its anchor stage.** -/
theorem ExchangePosition.segmentStage_exchanges (p : ExchangePosition) :
    p ∈ p.segmentStage.exchanges.map Prod.snd := by
  cases p <;> decide

/-- **Every add-on stage but `keccakFinish` has an exchange.** `keccakFinish` makes no draw. -/
theorem exchanges_ne_nil : ∀ e ∈ hostSegments, e.part.isAddon = true →
    e.stage ≠ .keccakFinish → e.stage.exchanges ≠ [] := by
  decide

/-- **The stages of an add-on's exchange are the stages that list it**, in the decomposition's
order. -/
theorem stagesAt_eq_filter (a : Addon) (p : ExchangePosition) :
    a.stagesAt p =
      (hostSegments.map HostSegment.stage).filter fun st => st.exchanges.contains (a, p) := by
  cases a <;> cases p <;> decide

/-- **The stages of an add-on's exchange lie at its position.** -/
theorem stagesAt_position (a : Addon) (p : ExchangePosition) :
    ∀ e ∈ hostSegments, e.stage ∈ a.stagesAt p → e.part.position? = some p := by
  cases a <;> cases p <;> decide

end BinaryJoltQed.Piop.Composition.Full
