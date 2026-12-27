import BinaryJoltQed.Piop.Composition.Proofs.Reduction.AdaptiveClosing
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.StagedBind
import BinaryJoltQed.Piop.Router.Slots.Proofs.Virtual.Algebra
import BinaryJoltQed.Piop.Router.Slots.Proofs.Virtual.Security

/-!
# The earlier residual sum through the grouped slot exchange

The earlier provider registers its gathers before any crossing reply. Every
branch of the exchange tests their summed residual. The bare branch uses the
configured slot batch. A lone reply or a load and store pair uses the adaptive
closing certificates. The callback then receives the actual slot output.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedExtraction.SlotExchange

open Interactive Interaction OracleComp PFunctor FreeM Verifier Verifier.Transcript
open CrossingRegistration Router.Cycles
open Router.Slots (Checked Errors)
open Router.Slots.Virtual (RoutedGather)
open ActualGather (Decoded Five Triple exitOf triple)
open FinalGather (History)
open Commitment (Closing decodedReply closingReply bothReplies)
open BudgetSlots (closingPrice earlierPrice along)
open Straddle (Family)
open Memory.Bytecode.HostComposition (errors)
open GroupedSlots (Gs)

attribute [local instance] SpartanOuter.fieldComparison SpartanOuter.lawfulFieldComparison

variable {a : Admitted} {B : OracleBundle} {view : Reduce.Cycles.TableView a B}
    {s : Spec.Epoch1.Shape} {q : OracleProtocolSpec} [Choreo.HasUniformChallenges q]
    (p : Placement view) (n : Memory.Bytecode.NativeConfiguration a) (d : B.Data)
    (c : Closing p) (cost : Errors q)

/-- The summed residual of the gathers that the earlier provider registers. -/
abbrev earlierResidual : F128 :=
  ((c.first.provider.toList.flatMap Join.Provider.gathers).map fun g => g.residual a.logT d).sum

/-- The slot input is in the native language and the earlier gathers have zero summed
residual. -/
def Earlier : Prop :=
  (c.input, d) ∈ Router.Slots.inputLanguage c.routing ∧ earlierResidual p d c = 0

/-- Every decoded store reply with the same crossings opens its sent fields on the cells. -/
def StoreOpens (xs : Selections p.frame) : Prop :=
  ∀ (u : Decoded p .store) (coeff : Triple),
    (register c.first (Placed.fixed p n c.route) xs).crossings =
      (register u.first (Placed.fixed p u.prog u.route) (u.selections coeff)).crossings →
    StoreOpening p d u.x u.sent

/-- The callback holds the virtual output language and any assertion implied by store openings. -/
def Callback (k : ∀ xs : Selections p.frame, SlotResult a p.frame (Gs p n c xs) →
    Script B .empty Unit q) : Prop :=
  ∀ (xs : Selections p.frame) (pack : ActualGather.Result p = SlotResult a p.frame (Gs p n c xs))
    (y : ActualGather.Result p) (prior : Prop), (StoreOpens p n d c xs → prior) →
    Checked (k xs (cast pack y)) d
      ((y, d) ∈ Router.Slots.Virtual.outputLanguage c.routing (Gs p n c xs) (exitOf p) ∧ prior)
      (fun _ _ => True) cost

variable {p n d c cost}
variable {k : ∀ xs : Selections p.frame, SlotResult a p.frame (Gs p n c xs) →
    Script B .empty Unit q}

/-- Transport a script and its local prices along a schedule equality. -/
private theorem aligned {u v : OracleProtocolSpec} [hu : Choreo.HasUniformChallenges u]
    [hv : Choreo.HasUniformChallenges v] (eq : u = v) (script : Script B .empty Unit v)
    {state : Prop} (rate : Errors v)
    (ok : Checked script d state (fun _ _ => True) rate) :
    Checked (GroupedSlots.align eq script) d state (fun _ _ => True) (along eq rate) := by
  subst v
  exact CrossingRegistration.rbrTree_change_sampler (u := hv) (v := hu) ok

omit [Choreo.HasUniformChallenges q] in
/-- Reindexing the bare slot prefix leaves the continuation price unchanged. -/
private theorem bare_price {u v w : OracleProtocolSpec} (eq : u = v)
    (left : w = FreeM.append u (fun _ => q)) (right : w = FreeM.append v (fun _ => q))
    (rate : Errors v) (later : Errors q) :
    along right (errors rate later) = along left (errors (along eq rate) later) := by
  subst v
  rfl

/-- With M present the bare slot price is the configured batch price. -/
private theorem bare_rate (e : VirtualOperands.ExitShape) (gs : List (RoutedGather B))
    (ne : gs ≠ []) (hasM : Bool) (flag : hasM = true)
    (eq : Router.Slots.Virtual.configuredProtocolSpec e gs =
      if hasM then Router.Slots.Virtual.batchProtocolSpec e
      else Router.Slots.Virtual.nilProtocolSpec) :
    along eq (BudgetSlots.plainPrice e hasM) = Router.Slots.Virtual.configuredRoundError e gs := by
  subst flag
  cases gs with
  | nil => exact (ne rfl).elim
  | cons => exact cast_eq _ _

/-- The provider of a present M registers at least one gather. -/
private theorem earlier_nonempty (present : c.first.provider.isSome = true)
    (active : ∀ u ∈ c.first.provider, u.gathers ≠ []) :
    c.first.provider.toList.flatMap Join.Provider.gathers ≠ [] := by
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp present
  rw [hu, Option.toList_some, List.flatMap_singleton]
  exact active u (Option.mem_def.mpr hu)

/-- A nonempty configured input language is the slot input language with a zero summed
residual of its gathers. -/
private theorem registered_of_input (routing : Router.Slots.NativeRouting ⟨a.logT⟩ B)
    (input : Router.Slots.Input ⟨a.logT⟩) (gs : List (RoutedGather B)) (ne : gs ≠ [])
    (h : (input, d) ∈ Router.Slots.Virtual.configuredInputLanguage routing gs) :
    (input, d) ∈ Router.Slots.inputLanguage routing ∧
      (gs.map fun g => g.residual a.logT d).sum = 0 := by
  cases gs with
  | nil => exact (ne rfl).elim
  | cons g rest => exact ⟨h.1, (Router.Slots.Virtual.registeredSum_iff a.logT (g :: rest) d).mp h.2⟩

/-- A callback on virtual outputs is a callback on the configured outputs of a nonempty list. -/
private theorem configured_callback (routing : Router.Slots.NativeRouting ⟨a.logT⟩ B)
    (e : VirtualOperands.ExitShape) (gs : List (RoutedGather B)) (ne : gs ≠ [])
    (next : Router.Slots.Virtual.ConfiguredOutput ⟨a.logT⟩ e gs → Script B .empty Unit q)
    (later : ∀ (pack : Router.Slots.Virtual.VirtualOutput ⟨a.logT⟩ e =
        Router.Slots.Virtual.ConfiguredOutput ⟨a.logT⟩ e gs) y,
      Checked (next (cast pack y)) d ((y, d) ∈ Router.Slots.Virtual.outputLanguage routing gs e)
        (fun _ _ => True) cost) :
    ∀ out, Checked (next out) d
      ((out, d) ∈ Router.Slots.Virtual.configuredOutputLanguage routing e gs)
      (fun _ _ => True) cost := by
  cases gs with
  | nil => exact (ne rfl).elim
  | cons g rest => exact fun out => later rfl out

/-- A configured slot batch with a gather tests the summed residual of its gathers. -/
private theorem configured_bind (routing : Router.Slots.NativeRouting ⟨a.logT⟩ B)
    (input : Router.Slots.Input ⟨a.logT⟩) (e : VirtualOperands.ExitShape)
    (gs : List (RoutedGather B)) (ne : gs ≠ [])
    (sums : routing.SumsToClaim) (terms : routing.FinalValueMatches)
    (next : Router.Slots.Virtual.ConfiguredOutput ⟨a.logT⟩ e gs → Script B .empty Unit q)
    (later : ∀ out, Checked (next out) d
      ((out, d) ∈ Router.Slots.Virtual.configuredOutputLanguage routing e gs)
      (fun _ _ => True) cost) :
    Checked ((Router.Slots.Virtual.configuredProtocol ⟨a.logT⟩ routing e gs input).bind next) d
      ((input, d) ∈ Router.Slots.inputLanguage routing ∧
        (gs.map fun g => g.residual a.logT d).sum = 0) (fun _ _ => True)
      (errors (Router.Slots.Virtual.configuredRoundError e gs) cost) := by
  have first : Checked (Router.Slots.Virtual.configuredProtocol ⟨a.logT⟩ routing e gs input) d
      ((input, d) ∈ Router.Slots.inputLanguage routing ∧
        (gs.map fun g => g.residual a.logT d).sum = 0)
      (fun out data => (out, data) ∈ Router.Slots.Virtual.configuredOutputLanguage routing e gs)
      (Router.Slots.Virtual.configuredRoundError e gs) :=
    Checked.of_sound
      (Router.Slots.Virtual.configured_rbr_sound ⟨a.logT⟩ B routing e gs sums terms)
      (registered_of_input routing input gs ne) (fun _ h => h)
  refine Router.Slots.Checked.bind_evaluated (k := next) (cost := cost) first ?_
  intro tr _
  have kept : ((Router.Slots.Virtual.configuredProtocol ⟨a.logT⟩ routing e gs input).eval d
      tr).2.2 = d := (Native.eval_slots routing e gs input d tr).1
  rw [kept]
  exact later _

/-- With no crossing the slot batch registers only the earlier gathers. -/
private theorem bare_checked (l : p.frame.ranks .load = 0) (st : p.frame.ranks .store = 0)
    (sums : c.routing.SumsToClaim) (terms : c.routing.FinalValueMatches)
    (present : c.first.provider.isSome = true)
    (active : ∀ u ∈ c.first.provider, u.gathers ≠ [])
    (later : Callback p n d c cost k) :
    let xs := GroupedSlots.absentSelections p.frame l st
    Checked ((GroupedSlots.slots p n c xs).bind (k xs)) d (Earlier p d c)
      (fun _ _ => True)
      (errors (Router.Slots.Virtual.configuredRoundError (exitOf p) (Gs p n c xs)) cost) := by
  intro xs
  have gathers : Gs p n c xs = c.first.provider.toList.flatMap Join.Provider.gathers :=
    GroupedSlots.bare_gathers p n c l st
  have ne : Gs p n c xs ≠ [] := by
    rw [gathers]
    exact earlier_nonempty present active
  have cert := configured_bind c.routing c.input (exitOf p) (Gs p n c xs) ne sums terms (k xs)
    (configured_callback c.routing (exitOf p) (Gs p n c xs) ne (k xs) fun pack y =>
      (later xs pack y True (fun _ => trivial)).weaken (fun h => h.1) (fun _ _ ok => ok))
  refine cert.weaken ?_ (fun _ _ ok => ok)
  intro zero
  rw [gathers] at zero
  exact ⟨zero.1, zero.2⟩

/-- A certificate at every returned value applies to the actual slot evaluation. -/
private theorem at_slot {f : Family} (u : Decoded p f)
    (next : Selections p.frame → ActualGather.Result p → Script B .empty Unit q)
    (later : ∀ (z : Five) (r : ActualGather.Result p), Checked (next (u.selections (triple z)) r)
      d (AdaptiveClosing.Mid d u (z, r) d) (fun _ _ => True) cost) :
    AdaptiveClosing.AtSlot d next (fun _ _ => True) cost u := by
  intro z t last run _ kept _ _
  rw [kept]
  exact later z run.2.1

/-- A store opening for matching crossings gives the extra assertion of any decoded reply. -/
private theorem extra_of_opens {f : Family} (u : Decoded p f) (xs : Selections p.frame)
    (coeff : Triple)
    (match_ : (register c.first (Placed.fixed p n c.route) xs).crossings =
      (register u.first (Placed.fixed p u.prog u.route) (u.selections coeff)).crossings)
    (opens : StoreOpens p n d c xs) : AdaptiveClosing.Extra d u := by
  cases f with
  | load => trivial
  | store => exact opens u coeff match_

/-- The decoded reply registers the selections of the closing context. -/
private theorem continuation (occ : p.frame.ranks .load ≠ 0 ∨ p.frame.ranks .store ≠ 0)
    (later : Callback p n d c cost k) {f : Family} (h : History p.frame f) :
    AdaptiveClosing.Continuation n d (GroupedSlots.resume p n c occ k) (fun _ _ => True)
      cost c h := by
  refine fun x m sent ok => at_slot (decodedReply p n c h x m sent ok) _ fun z r => ?_
  exact later ((decodedReply p n c h x m sent ok).selections (triple z))
    (GroupedSlots.result_eq p n c occ _) r _
    (extra_of_opens (decodedReply p n c h x m sent ok) _ (triple z) rfl)

/-- A lone reply keeps the earlier gathers alone in its prior sum. -/
private theorem lone {f : Family} (h : History p.frame f)
    (alone : h.previous (Placed.fixed p n c.route) = [])
    (state : AdaptiveClosing.Prior p n d c h ∧ AdaptiveClosing.Truth p n d f) :
    Earlier p d c := by
  have sum := state.1.2
  rw [FinalGather.History.earlier, alone, List.append_nil] at sum
  exact ⟨state.1.1, sum⟩

/-- **Every grouped exchange tests the slot input and the earlier residual sum.** The run tests
`Earlier`. If it fails, the verifier accepts with at most the wire price of the slot rounds.

The callback premise is `later`. On each slot output, the callback must test the virtual output
language. It must also test any assertion `prior` that follows from matching store openings.
The first provider must be present (`present`), and each of its providers must gather
(`active`). A failed crossing decode rejects before the callback. -/
theorem input_through_exchange (i : Spec.Epoch1.Instance s) (aux : AdmittedShape.Auxiliary)
    (same : p.frame = i.frame) (active : ∀ u ∈ c.first.provider, u.gathers ≠ [])
    (present : c.first.provider.isSome = true)
    (stop : Script B .empty Unit OracleProtocolSpec.done)
    (sums : c.routing.SumsToClaim) (terms : c.routing.FinalValueMatches)
    (live : ∀ f, ∀ j < (p.frame.census f).live,
      c.route f j = ((Placed.table p d f).row j).cycle)
    (binary : ∀ j k, view.cells d j k = 0 ∨ view.cells d j k = 1)
    (later : Callback p n d c cost k) :
    Checked (GroupedSlots.run p n c active stop k) d (Earlier p d c)
      (fun _ _ => True) (BudgetSlots.wirePrice p.frame cost) := by
  unfold GroupedSlots.run BudgetSlots.wirePrice
  by_cases l : p.frame.ranks .load = 0
  · rw [dite_eq_left l, dite_eq_left l]
    by_cases st : p.frame.ranks .store = 0
    · rw [dite_eq_left st, dite_eq_left st]
      have eq := GroupedSlots.bare_spec p n c active l st
      have wired := GroupedSlots.wire_configured (q := q) p n c active l st
      have flag : p.frame.placement.integer.isSome = true := c.first.present.symm.trans present
      have ne : Gs p n c (GroupedSlots.absentSelections p.frame l st) ≠ [] := by
        rw [GroupedSlots.bare_gathers p n c l st]
        exact earlier_nonempty present active
      have price : along (GroupedSlots.wire_neither p.frame q l st)
          (errors (p := GroupedSlots.bare p.frame)
            (BudgetSlots.plainPrice (families p.frame).exitShape
              p.frame.placement.integer.isSome) cost) =
          along wired (errors (Router.Slots.Virtual.configuredRoundError (exitOf p)
            (Gs p n c (GroupedSlots.absentSelections p.frame l st))) cost) :=
        (bare_price eq wired (GroupedSlots.wire_neither p.frame q l st) _ cost).trans
          (congrArg (fun r => along wired (errors r cost)) (bare_rate _ _ ne _ flag eq))
      rw [price]
      exact aligned wired _ _ (bare_checked l st sums terms present active later)
    · rw [dite_eq_right st, dite_eq_right st]
      have cert := AdaptiveClosing.closing_checked n d (GroupedSlots.resume p n c (.inr st) k)
        (fun _ _ => True) cost stop i aux same c (.storeOnly l st) sums terms (live .store)
        (fun _ => binary) (continuation (.inr st) later (.storeOnly l st))
      exact aligned (GroupedSlots.wire_store p.frame q l st) _ _
        (cert.weaken (lone (.storeOnly l st) rfl) (fun _ _ ok => ok))
  · rw [dite_eq_right l, dite_eq_right l]
    by_cases st : p.frame.ranks .store = 0
    · rw [dite_eq_left st, dite_eq_left st]
      have cert := AdaptiveClosing.closing_checked n d (GroupedSlots.resume p n c (.inl l) k)
        (fun _ _ => True) cost stop i aux same c (.loadOnly l st) sums terms (live .load)
        (fun _ => binary) (continuation (.inl l) later (.loadOnly l st))
      exact aligned (GroupedSlots.wire_load p.frame q l st) _ _
        (cert.weaken (lone (.loadOnly l st) rfl) (fun _ _ ok => ok))
    · rw [dite_eq_right st, dite_eq_right st]
      have cert := AdaptiveClosing.both_checked n d (GroupedSlots.resume p n c (.inl l) k)
        (fun _ _ => True) cost stop c l st i aux same sums terms live binary
        (fun sample => continuation (.inl l) later (.both l st sample))
      exact aligned (GroupedSlots.wire_both p.frame q l st) _ _
        (cert.weaken (fun state => ⟨state.1.1.1, state.1.1.2⟩) (fun _ _ ok => ok))

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedExtraction.SlotExchange
