import BinaryJoltQed.Piop.Binary.Defs.Gather
import BinaryJoltQed.Piop.Binary.Proofs.Product
import BinaryJoltQed.Piop.VirtualOperands.Proofs.Claim
import BinaryJoltQed.Piop.VirtualOperands.Proofs.Discrepancy

/-!
# The binary gather: provider contract, honest claims and soundness

This file proves what the cycle join and the product argument need from the binary gather.

* The binary provider has the fixed sources of its kind (`binaryProvider_fixed`). Its source
  values agree with the trace tables when the native openings do
  (`binaryProvider_sourcesAgree`).
* The gather residual is $\sum_c \lambda_c (t_c - v_c)$, where $t_c$ is the true total of claim
  $c$ and $v_c$ its value (`gatherResidual_eq`).
* With honest pointers, the true totals of the three product claims are the record tables'
  extensions at $\rho$ (`claimTrace_product`). With the membership relation as well, the two
  membership claims are true (`claimTrace_advice`, `claimTrace_imm`).
* If some claim is false, at most $|\mathbb{F}|^4$ of the $|\mathbb{F}|^5$ coefficient vectors
  make the gather residual match any fixed value (`card_gatherBad_le`).
-/

noncomputable section

namespace BinaryJoltQed.Piop.Binary

open Interactive Verifier.Transcript
open Integer (cubeWeight multilinearAt)
open Integer.Bridge (rawField wordBits liveMass)
open VirtualOperands (SourceId Weight RecordTable Route)
open Router.Slots.Virtual (Product RoutedGather)
open Router.Cycles.Join (Provider ProviderKind CycleSource atBit traceProducts)

variable {O : OracleBundle} (view : BinaryView O)

/-! ## List and sum helpers -/

/-- The wire sources of a kind are distinct. -/
theorem BinaryKind.sources_nodup (kind : BinaryKind) : kind.sources.Nodup := by
  cases kind <;> decide

/-- Every role term of every class reads a wire source of its kind. -/
theorem BinaryKind.roles_sources (kind : BinaryKind) (c : Fin 3) (k : Fin 3) :
    ∀ term ∈ productRole k (kind.roles c), term.source ∈ kind.sources := by
  cases kind <;> fin_cases c <;> fin_cases k <;> decide

/-- The first source of every registered claim is a wire source of the kind. -/
theorem BinaryKind.claimSource_mem (kind : BinaryKind) (claim : Fin 5) :
    claimSource claim ∈ kind.sources := by
  cases kind <;> fin_cases claim <;> decide

/-- A sum over distinct sources that picks one source. -/
theorem sum_sources_ite {L : List SourceId} (hL : L.Nodup) {x : SourceId} (hx : x ∈ L)
    (f : SourceId → F128) :
    (L.map fun s => if x = s then f s else 0).sum = f x := by
  rw [← List.sum_toFinset _ hL, Finset.sum_ite_eq]
  exact ite_eq_left (List.mem_toFinset.mpr hx)

/-- Summing the source coefficients of a role against the source words gives the role value. -/
theorem sum_sources_roleValue {L : List SourceId} (hL : L.Nodup) (terms : List RoleTerm)
    (hTerms : ∀ term ∈ terms, term.source ∈ L) (word : SourceId → F128) :
    (L.map fun s => ((terms.filter (·.source == s)).map
        fun term => rawField (2 ^ term.shift)).sum * word s).sum = roleValue terms word := by
  induction terms with
  | nil => simp [roleValue]
  | cons t ts ih =>
    have hRest := ih fun term h => hTerms term (List.mem_cons_of_mem t h)
    have hSplit : ∀ s, (((t :: ts).filter (·.source == s)).map
        fun term => rawField (2 ^ term.shift)).sum =
          (if t.source = s then rawField (2 ^ t.shift) else 0) +
            ((ts.filter (·.source == s)).map fun term => rawField (2 ^ term.shift)).sum := by
      intro s
      by_cases h : t.source = s <;> simp [h]
    simp only [hSplit, add_mul, List.sum_map_add, ite_mul, zero_mul, hRest,
      sum_sources_ite hL (hTerms t List.mem_cons_self)]
    simp [roleValue, RoleTerm.value]

/-- A list sum of finite sums is the finite sum of list sums. -/
theorem list_sum_finset_sum {α : Type} (L : List α) (s : Finset ℕ) (f : α → ℕ → F128) :
    (L.map fun a => ∑ i ∈ s, f a i).sum = ∑ i ∈ s, (L.map fun a => f a i).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [ih, Finset.sum_add_distrib]

/-- The pairing of a pushed sum of weights is the sum of the pairings. -/
theorem pair_push_sum {ι : Type} (T : RecordTable) (logT : ℕ) (s : Finset ι) (W : ι → Weight F128)
    (S : Weight F128) :
    VirtualOperands.pair logT (T.push (∑ c ∈ s, W c)) S =
      ∑ c ∈ s, VirtualOperands.pair logT (T.push (W c)) S := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp [VirtualOperands.pair, RecordTable.push]
  · intro a s ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, RecordTable.push_add,
      VirtualOperands.pair_add, ih]

/-- The pairing of the push of the zero weight is zero. -/
theorem pair_push_zero (T : RecordTable) (logT : ℕ) (S : Weight F128) :
    VirtualOperands.pair logT (T.push 0) S = 0 := by
  simp [VirtualOperands.pair, RecordTable.push]

/-- The trace products of single-product gathers. -/
theorem flatMap_traceProducts {α : Type} (L : List α) (v : α → F128) (p : α → Product O)
    (hp : ∀ a, (p a).route = Route.trace) :
    (L.map fun a => (⟨v a, [p a]⟩ : RoutedGather O)).flatMap traceProducts = L.map p := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [traceProducts, hp a, ih]

/-- The fixed sources of single-product gathers. -/
theorem flatMap_termSources {α : Type} (L : List α) (v : α → F128) (p : α → Product O)
    (g : α → CycleSource) (hp : ∀ a, (p a).route = Route.trace) :
    ((L.map fun a => (⟨v a, [p a]⟩ : RoutedGather O)).zip (L.map g)).flatMap
      (fun gs => (traceProducts gs.1).map fun _ => gs.2) = L.map g := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.map_cons, List.map_cons, List.zip_cons_cons, List.flatMap_cons, ih]
    simp [traceProducts, hp a]

namespace BinaryView

/-- The join's fixed sources of a binary kind are its wire sources, mapped to the terminal's
sources. -/
theorem providerKind_sources :
    view.kind.providerKind.sources = view.kind.sources.map BinaryKind.cycleSource := by
  cases view.kind <;> rfl

/-- The trace products of the binary provider: one per wire source, in wire order. -/
theorem binaryProvider_products (load store : Bool) (rho tau : Fin view.logRecords → F128)
    (values : Fin 3 → F128) (lambdas : Fin 5 → F128) (pointer : ℕ → ℕ) :
    (view.binaryProvider load store rho tau values lambdas pointer).products =
      view.kind.sources.map fun source =>
        (⟨Route.trace, view.binaryTable pointer, view.gatherWeight rho tau lambdas source,
          fun data => view.source data source, .cycles⟩ : Product O) :=
  flatMap_traceProducts _ _ _ fun _ => rfl

/-- The fixed sources of the binary provider's trace products. -/
theorem binaryProvider_termSources (load store : Bool) (rho tau : Fin view.logRecords → F128)
    (values : Fin 3 → F128) (lambdas : Fin 5 → F128) (pointer : ℕ → ℕ) :
    (view.binaryProvider load store rho tau values lambdas pointer).termSources =
      view.termSources := by
  unfold Provider.termSources
  rw [show (view.binaryProvider load store rho tau values lambdas pointer).kind.sources =
    view.kind.sources.map BinaryKind.cycleSource from view.providerKind_sources]
  exact flatMap_termSources _ _ _ _ fun _ => rfl

/-- **One gather source at the common points**: with the native openings of the trace tables
and the true trailing values, the terminal's value of a wire source is its trace table there. -/
theorem cycleSource_value (load store : Bool) (data : O.Data) (bitPoint : Fin wordBits → F128)
    (cyclePoint : Fin view.logT → F128) (native : List F128)
    (hNative :
      let openings := Integer.Bridge.GatherSources.ofExpanded load store native
      let at_ := view.traceAt data bitPoint cyclePoint
      openings.rs1 = at_ .rs1Value ∧ openings.rs2 = at_ .rs2Value ∧
        openings.rdPre = at_ .rdPreValue ∧ openings.imm = at_ .imm ∧
        openings.advice = at_ .advice)
    (source : SourceId) (hSource : source ∈ view.kind.sources) :
    CycleSource.value (Integer.Bridge.GatherSources.ofExpanded load store native)
        (fun index => if _ : index < view.kind.providerKind.readCount then
          (view.binaryReads data bitPoint cyclePoint).getD index 0 else 0) bitPoint
        (BinaryKind.cycleSource source) = view.traceAt data bitPoint cyclePoint source := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hNative
  have hOut : view.traceAt data bitPoint cyclePoint .rdPreValue +
      (view.traceAt data bitPoint cyclePoint .rdOut +
        view.traceAt data bitPoint cyclePoint .rdPreValue) =
      view.traceAt data bitPoint cyclePoint .rdOut := by
    rw [add_comm, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  cases hKind : view.kind <;> rw [hKind] at hSource <;>
    simp only [BinaryKind.sources, List.mem_cons, List.not_mem_nil, or_false] at hSource
  · obtain rfl | rfl | rfl | rfl | rfl := hSource <;>
      simp [BinaryKind.cycleSource, CycleSource.value, Integer.Bridge.SourceId.nativeClaim,
        binaryReads, hKind, BinaryKind.providerKind, ProviderKind.readCount, ProviderKind.plan,
        ProviderKind.tailCount, h1, h2, h3, h4, h5, hOut]
  · obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl := hSource <;>
      simp [BinaryKind.cycleSource, CycleSource.value, Integer.Bridge.SourceId.nativeClaim,
        binaryReads, hKind, BinaryKind.providerKind, ProviderKind.readCount, ProviderKind.plan,
        ProviderKind.tailCount, h1, h2, h3, h4, h5, hOut]

/-- **The provider has the fixed sources of its kind**: each gather pushes one trace product,
and each product's source value is its gather's fixed source.
`crates/binary-jolt-verifier/src/bitz/bridge/gather.rs::cycle_pairs` -/
theorem binaryProvider_fixed (load store : Bool) (rho tau : Fin view.logRecords → F128)
    (values : Fin 3 → F128) (lambdas : Fin 5 → F128) (pointer : ℕ → ℕ) :
    (view.binaryProvider load store rho tau values lambdas pointer).Fixed load store := by
  refine ⟨?_, fun bitPoint native reads term => ?_⟩
  · have hLength : (view.binaryProvider load store rho tau values lambdas pointer).gathers.map
        (fun g => (traceProducts g).length) = view.kind.sources.map fun _ => 1 := by
      simp [binaryProvider, binaryGathers, traceProducts, Function.comp_def]
    rw [hLength]
    show _ = view.kind.providerKind.traceCounts
    cases view.kind <;> rfl
  · rw [binaryProvider_termSources]
    rfl

/-- **The provider contract on source values**: when the native openings are the trace
tables at the common points, every trace product's source value is its source table there.

How to read it: `native` is the host's list of native openings. The premise reads the five
openings that a binary product uses from that list, in the straddle layout `load`, `store`.
`RdOut` and the reflected words come from the true trailing values (`binaryReads`). The premise
is the source connection: the caller proves it from the openings. For `Advice` it needs the
native scalar to agree at every word-bit point, since the table is constant in the bit.
`crates/binary-jolt-verifier/src/bitz/bridge/claims.rs::SourceId::native_value` -/
theorem binaryProvider_sourcesAgree (load store : Bool) (rho tau : Fin view.logRecords → F128)
    (values : Fin 3 → F128) (lambdas : Fin 5 → F128) (pointer : ℕ → ℕ) (data : O.Data)
    (bitPoint : Fin wordBits → F128) (cyclePoint : Fin view.logT → F128) (native : List F128)
    (hNative :
      let openings := Integer.Bridge.GatherSources.ofExpanded load store native
      let at_ := view.traceAt data bitPoint cyclePoint
      openings.rs1 = at_ .rs1Value ∧ openings.rs2 = at_ .rs2Value ∧
        openings.rdPre = at_ .rdPreValue ∧ openings.imm = at_ .imm ∧
        openings.advice = at_ .advice) :
    (view.binaryProvider load store rho tau values lambdas pointer).SourcesAgree data bitPoint
      cyclePoint native := by
  intro term
  have hProducts := view.binaryProvider_products load store rho tau values lambdas pointer
  have hLength : term.val < view.kind.sources.length := by
    have h := term.isLt
    change term.val < (view.binaryProvider load store rho tau values lambdas pointer).products.length
      at h
    rwa [hProducts, List.length_map] at h
  rw [List.get_of_eq hProducts term]
  simp only [List.get_eq_getElem, List.getElem_map]
  show ((view.termSources[term.val]?).map _).getD 0 = _
  rw [termSources, List.getElem?_map, List.getElem?_eq_getElem hLength]
  exact view.cycleSource_value load store data bitPoint cyclePoint native hNative _
    (List.getElem_mem hLength)

/-- The pairing of a gather's single product splits over the five claims. -/
theorem pairing_gather (rho tau : Fin view.logRecords → F128) (lambdas : Fin 5 → F128)
    (pointer : ℕ → ℕ) (data : O.Data) (source : SourceId) :
    Product.pairing view.logT (⟨Route.trace, view.binaryTable pointer,
        view.gatherWeight rho tau lambdas source, fun data => view.source data source, .cycles⟩ :
        Product O) data =
      ∑ claim, lambdas claim * VirtualOperands.pair view.logT
        ((view.binaryTable pointer).push (view.claimWeight rho tau claim source))
        (view.source data source) := by
  show VirtualOperands.pair view.logT ((view.binaryTable pointer).push
    (view.gatherWeight rho tau lambdas source)) (view.source data source) = _
  rw [show view.gatherWeight rho tau lambdas source =
      ∑ claim, fun record bit => lambdas claim * view.claimWeight rho tau claim source record bit by
    funext record bit
    simp [gatherWeight, Finset.sum_apply], pair_push_sum]
  refine Finset.sum_congr rfl fun claim _ => ?_
  rw [RecordTable.push_smul]
  exact VirtualOperands.pair_smul _ _ _ _

/-- **The gather residual** of the binary provider, $\sum_g (\text{pairing}_g - v_g)$ over its
gathers, is $\sum_c \lambda_c (t_c - v_c)$ over the five registered claims.

Each claim's value goes to exactly one gather, the gather of its first source. Each claim's
weight on a source goes to that source's gather.
`crates/binary-jolt-verifier/src/bitz/bridge/verify.rs::register_claim` -/
theorem gatherResidual_eq (rho tau : Fin view.logRecords → F128) (values : Fin 3 → F128)
    (lambdas : Fin 5 → F128) (pointer : ℕ → ℕ) (data : O.Data) :
    ((view.binaryGathers rho tau values lambdas pointer).map fun g =>
        (g.products.map fun p => p.pairing view.logT data).sum - g.value).sum =
      ∑ claim, lambdas claim *
        (view.claimTrace rho tau pointer data claim - view.claimValue tau values claim) := by
  have hL := view.kind.sources_nodup
  have hTrace : ∀ claim, view.claimTrace rho tau pointer data claim =
      ∑ source ∈ view.kind.sources.toFinset, VirtualOperands.pair view.logT
        ((view.binaryTable pointer).push (view.claimWeight rho tau claim source))
        (view.source data source) := fun _ => (List.sum_toFinset _ hL).symm
  simp only [binaryGathers, List.map_map, Function.comp_def, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero, pairing_gather, gatherValue]
  rw [← List.sum_toFinset _ hL, Finset.sum_sub_distrib]
  simp only [hTrace, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  · exact Finset.sum_comm
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun claim _ => ?_
    rw [Finset.sum_ite_eq, ite_eq_left (List.mem_toFinset.mpr (view.kind.claimSource_mem claim))]

/-- **The true totals of the product claims**: with honest pointers, the total of product claim
`k` is the extension at $\rho$ of the record table of role `k`: $\tilde A(\rho)$, $\tilde B(\rho)$
or $\tilde V(\rho)$. These are the honest output values of the product zero-check. -/
theorem claimTrace_product (rho tau : Fin view.logRecords → F128) (pointer : ℕ → ℕ)
    (data : O.Data) (hPointers : view.PointersAgree data pointer) (k : Fin 3) :
    view.claimTrace rho tau pointer data (Fin.castLE (by decide) k) =
      multilinearAt rho (view.recordTable (view.roleTable (productRole k) data)) := by
  have hL := view.kind.sources_nodup
  have hInside : ∀ i < view.live, pointer i < 2 ^ view.logT := fun i hi => (hPointers i hi).2
  have hWeight : ∀ source, view.claimWeight rho tau (Fin.castLE (by decide) k) source =
      view.roleWeight rho (productRole k) source := fun source => by
    simp [claimWeight, k.isLt]
  simp only [claimTrace, hWeight,
    RecordTable.pair_push (T := ⟨view.logRecords, view.live, pointer⟩) hInside]
  rw [list_sum_finset_sum, multilinearAt]
  simp only [recordTable]
  rw [Fin.sum_univ_eq_sum_range
    (fun i => cubeWeight rho i * view.roleTable (productRole k) data i) (2 ^ view.logRecords)]
  have hZero : ∀ i ∈ Finset.range (2 ^ view.logRecords), i ∉ Finset.range view.live →
      cubeWeight rho i * view.roleTable (productRole k) data i = 0 := by
    intro i _ hi
    have hNone : view.classOf i = none := Option.not_isSome_iff_eq_none.mp
      fun h => hi (Finset.mem_range.mpr ((view.classOf_isSome i).mp h))
    simp [roleTable, hNone]
  rw [← Finset.sum_subset (Finset.range_mono view.live_le) hZero]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp ((view.classOf_isSome i).mpr hi')
  have hRecord : ∀ source, ∑ bit ∈ Finset.range 64,
      view.roleWeight rho (productRole k) source i bit * view.source data source (pointer i) bit =
      cubeWeight rho i * ((((productRole k (view.kind.roles c)).filter (·.source == source)).map
        fun term => rawField (2 ^ term.shift)).sum * view.sourceWord data source i) := by
    intro source
    simp only [roleWeight, hc, sourceWord, wordValue, (hPointers i hi').1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun bit hb => ?_
    rw [ite_eq_left (Finset.mem_range.mp hb)]
    ring
  simp only [hRecord, List.sum_map_mul_left,
    sum_sources_roleValue hL _ (view.kind.roles_sources c k)]
  simp [roleTable, hc]

/-- **The `Advice` membership claim is true** with honest pointers and the membership relation:
its total is the live mass at $\tau$. -/
theorem claimTrace_advice (rho tau : Fin view.logRecords → F128) (pointer : ℕ → ℕ)
    (data : O.Data) (hPointers : view.PointersAgree data pointer)
    (hMembership : view.MembershipHolds data) :
    view.claimTrace rho tau pointer data 3 = liveMass tau view.live := by
  have hL := view.kind.sources_nodup
  have hInside : ∀ i < view.live, pointer i < 2 ^ view.logT := fun i hi => (hPointers i hi).2
  have hWeight : ∀ source, view.claimWeight rho tau 3 source =
      if source = .advice then view.adviceWeight tau else 0 := fun _ => by simp [claimWeight]
  simp only [claimTrace, hWeight]
  rw [← List.sum_toFinset _ hL, Finset.sum_eq_single SourceId.advice
    (fun s _ hs => by rw [ite_eq_right hs, pair_push_zero])
    (fun h => absurd (List.mem_toFinset.mpr (view.kind.claimSource_mem 3)) h), ite_eq_left rfl,
    RecordTable.pair_push (T := ⟨view.logRecords, view.live, pointer⟩) hInside]
  unfold liveMass
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  rw [Finset.sum_eq_single 0 (fun b _ hb => by simp [adviceWeight, hb]) (by simp)]
  simp [adviceWeight, hi', (hPointers i hi').1, (hMembership i hi').1]

/-- **The `Imm` membership claim is true** with honest pointers and the membership relation:
its total is the code mass at $\tau$. -/
theorem claimTrace_imm (rho tau : Fin view.logRecords → F128) (pointer : ℕ → ℕ)
    (data : O.Data) (hPointers : view.PointersAgree data pointer)
    (hMembership : view.MembershipHolds data) :
    view.claimTrace rho tau pointer data 4 = view.immValue tau := by
  have hL := view.kind.sources_nodup
  have hInside : ∀ i < view.live, pointer i < 2 ^ view.logT := fun i hi => (hPointers i hi).2
  have hWeight : ∀ source, view.claimWeight rho tau 4 source =
      if source = .imm then view.immWeight tau else 0 := fun _ => by simp [claimWeight]
  simp only [claimTrace, hWeight]
  rw [← List.sum_toFinset _ hL, Finset.sum_eq_single SourceId.imm
    (fun s _ hs => by rw [ite_eq_right hs, pair_push_zero])
    (fun h => absurd (List.mem_toFinset.mpr (view.kind.claimSource_mem 4)) h), ite_eq_left rfl,
    RecordTable.pair_push (T := ⟨view.logRecords, view.live, pointer⟩) hInside]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  have hWord := (hMembership i hi').2
  simp only [sourceWord, wordValue] at hWord
  rw [← hWord, ← (hPointers i hi').1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun bit hb => ?_
  simp [immWeight, hi', Finset.mem_range.mp hb, mul_assoc]

/-- **Completeness of the gather**: with honest pointers, the membership relation and the honest
product outputs at $\rho$, the gather residual is zero for every coefficient vector. -/
theorem gatherResidual_honest (rho tau : Fin view.logRecords → F128) (lambdas : Fin 5 → F128)
    (pointer : ℕ → ℕ) (data : O.Data) (hPointers : view.PointersAgree data pointer)
    (hMembership : view.MembershipHolds data) :
    ((view.binaryGathers rho tau (fun k => (productOutputs view data rho) (Fin.castLE (by decide) k))
        lambdas pointer).map fun g =>
        (g.products.map fun p => p.pairing view.logT data).sum - g.value).sum = 0 := by
  rw [gatherResidual_eq]
  refine Finset.sum_eq_zero fun claim _ => mul_eq_zero_of_right _ (sub_eq_zero.mpr ?_)
  fin_cases claim
  · exact view.claimTrace_product rho tau pointer data hPointers 0
  · exact view.claimTrace_product rho tau pointer data hPointers 1
  · exact view.claimTrace_product rho tau pointer data hPointers 2
  · exact view.claimTrace_advice rho tau pointer data hPointers hMembership
  · exact view.claimTrace_imm rho tau pointer data hPointers hMembership

open Classical in
/-- **Soundness of the gather coefficients**: if some registered claim is false, at most
$|\mathbb{F}|^4$ coefficient vectors make `prior` plus the gather residual vanish. A uniform
vector does so with probability at most $1 / |\mathbb{F}|$.

How to read it: `prior` is the rest of the join's input claim, fixed before the coefficients.
The premise names one claim whose value differs from its true total.
`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::RegisteredProduct::register` -/
theorem card_gatherBad_le (rho tau : Fin view.logRecords → F128) (values : Fin 3 → F128)
    (pointer : ℕ → ℕ) (data : O.Data) (prior : F128)
    (hFalse : ∃ claim, view.claimTrace rho tau pointer data claim ≠
      view.claimValue tau values claim) :
    (Finset.univ.filter fun lambdas : Fin 5 → F128 =>
      prior + ((view.binaryGathers rho tau values lambdas pointer).map fun g =>
        (g.products.map fun p => p.pairing view.logT data).sum - g.value).sum = 0).card ≤
      Fintype.card F128 ^ 4 := by
  classical
  have hBound := VirtualOperands.card_badChallenges_le prior
    (fun claim => view.claimTrace rho tau pointer data claim - view.claimValue tau values claim)
    (by obtain ⟨claim, h⟩ := hFalse; exact ⟨claim, sub_ne_zero.mpr h⟩)
  refine le_trans (Finset.card_le_card fun lambdas hl => ?_) hBound
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, VirtualOperands.badChallenges] at hl ⊢
  rwa [gatherResidual_eq] at hl

end BinaryView

end BinaryJoltQed.Piop.Binary
