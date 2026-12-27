import BinaryJoltQed.Piop.Bigint.Proofs.CycleMember
import BinaryJoltQed.Piop.Bigint.Proofs.PhaseDraws
import BinaryJoltQed.Piop.Composition.Full.Interface.Slots
import BinaryJoltQed.Piop.Keccak.Link.Proofs.Ram

/-!
# The Xbigint slot gathers and their provider

The Xbigint registration leaves four gathers, in this order
(`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs:335-377`, `RegisteredBigint::register`):

1. the `RamPre` gather and 2. the `RamPost` gather, where each native endpoint adds its value
   and its port weights, scaled by its own coefficient, to the gather of its source;
3. the `Advice` gather and 4. the `Imm` gather, where each class adds its membership weight
   scaled by its gather coefficient.

The verifier hands all four to `router.slots` after the binary products' gathers and before
Keccak's (`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body`, `:221-223`,
`OffsetGather::prefix_claim`). One provider of `router.cycles`, the Xbigint cycle member, reads all four: it
requires one coefficient per gather
(`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::RegisteredBigint::cycle_pairs`). The RAM
gathers push no weight to the cycles; the `Advice` and `Imm` gathers push one weight per class.

The RAM pair is built as Keccak's RAM pair (`Keccak.Link.registerGathers`): Rust's loop over
the native endpoints at `bigint.rs:345-360` is the same as Keccak's
`crates/binary-jolt-verifier/src/bitz/bridge/ports.rs::register_port_gathers_with`.

## Main definitions

* `BigintGathers`: the registration's outputs that the gathers read.
* `BigintGathers.gathers`: the four gathers in Rust's order.
* `BigintGathers.provider`: the Xbigint cycle member as a provider of the join.
* `BigintGathers.registrations`: the Xbigint entry of `router.slots` and `router.cycles`.
* `BigintGathers.ofDraws`: the gathers at the registration's coefficient vector.

## Main statements

* `BigintGathers.gathers_residual`: the registered sum, the weighted endpoint residual plus the
  two membership residuals.
* `BigintGathers.gathersClose_iff`: the registration's end claim `Bigint.GathersClose` is the
  statement that the four gathers' residuals close the router's sum.
* `BigintGathers.provider_fixed`: the provider has the fixed sources of its kind.
* `BigintGathers.provider_sourcesAgree`: the provider contract on source values.
* `BigintGathers.provider_terminal`: the provider's terminal is the sum of Rust's `cycle_pairs`
  products.

The degree bound needs no Xbigint statement: every trace product has degree two in each cycle
variable (`Router.Cycles.Join.joinSummand_bounded`), which is Rust's `CYCLE_DEGREE`
(`crates/binary-jolt-verifier/src/bitz/bridge/gather.rs::CYCLE_DEGREE`).
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Spine.BigintParts

open Interactive Verifier.Transcript
open Integer (multilinearAt)
open Integer.Bridge (wordBits)
open VirtualOperands (Weight)
open Router.Slots.Virtual (RoutedGather RamSources)
open Router.Cycles.Join (Provider ProviderKind CycleSource atBit traceProducts)
open BinaryJoltQed.Piop.Bigint (MemberClass ClassRecords adviceGather immGather gatherTerm
  traceProducts_adviceGather traceProducts_immGather GathersClose MembershipGathersClose
  drawnClasses splitGammas)

variable {O : OracleBundle}

/-- **The registration's outputs that the Xbigint gathers read.**

How to read the fields: `endpoints` are the native endpoints, each with its source side, claimed
value and port weights, and `coefficients` their coefficients, one per endpoint in Rust's draw
order. `classes` are the classes in placement order with their record point and two gather
coefficients. `advice` and `imm` are the source tables on the trace.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::RegisteredBigint::register` -/
structure BigintGathers (O : OracleBundle) where
  /-- The RAM words that the port weights read. -/
  sources : RamSources O
  /-- The native endpoints. -/
  endpoints : List Keccak.Link.Endpoint
  /-- One coefficient per native endpoint. -/
  coefficients : Fin endpoints.length → F128
  /-- The classes with their registration draws. -/
  classes : List (MemberClass O)
  /-- The `Advice` table. -/
  advice : O.Data → Weight F128
  /-- The `Imm` table. -/
  imm : O.Data → Weight F128

namespace BigintGathers

variable (g : BigintGathers O)

/-- **The four Xbigint gathers, in Rust's order**: `RamPre`, `RamPost`, `Advice`, `Imm`.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::RegisteredBigint::register` -/
def gathers : List (RoutedGather O) :=
  Keccak.Link.registerGathers g.sources g.endpoints g.coefficients ++
    [adviceGather g.classes g.advice, immGather g.classes g.imm]

/-- **The registered sum**: the four gathers' residuals add up to the coefficient-weighted
residual of the native endpoints plus the residuals of the two membership gathers. -/
theorem gathers_residual (logT : ℕ) (data : O.Data) :
    (g.gathers.map fun x => x.residual logT data).sum =
      Keccak.Link.weightedResidual g.sources data g.endpoints g.coefficients +
        ((adviceGather g.classes g.advice).residual logT data +
          (immGather g.classes g.imm).residual logT data) := by
  rw [gathers, List.map_append, List.sum_append, Keccak.Link.registerGathers_residual]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]

/-- The trace products of the four gathers: one per class for `Advice`, then one per class for
`Imm`. The RAM gathers push nothing to the cycles. -/
theorem traceProducts_gathers :
    g.gathers.flatMap traceProducts =
      (adviceGather g.classes g.advice).products ++ (immGather g.classes g.imm).products := by
  have off := Keccak.Link.registerGathers_offTrace g.sources g.endpoints g.coefficients
  rw [gathers, List.flatMap_append, List.flatMap_eq_nil_iff.mpr off, List.nil_append]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, traceProducts_adviceGather,
    traceProducts_immGather]

/-- **The source of each trace product**: `Advice` for the first `n` products, `Imm` for the
next `n`, for `n` classes.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::RegisteredBigint::cycle_pairs` -/
def termSources (n : ℕ) : List CycleSource :=
  List.replicate n (.native .advice) ++ List.replicate n (.native .imm)

/-- **The Xbigint cycle member as a provider of the join**, for a straddle configuration
`load`, `store` that fixes the layout of the native openings.

How to read it: its kind is `bigint n` for `n` classes, which fixes the trailing values: the
increment read, then one coverage count per class. `reads` gives their true values; the record
phase and the coverage stage check them. Each trace product's source value is its gather's
source, read from the native openings.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::RegisteredBigint::cycle_pairs` -/
def provider {logT : ℕ} (load store : Bool)
    (reads : O.Data → (Fin wordBits → F128) → (Fin logT → F128) →
      Fin (ProviderKind.bigint g.classes.length).readCount → F128) : Provider O logT where
  kind := .bigint g.classes.length
  gathers := g.gathers
  reads := reads
  sourceValue bitPoint native r term :=
    (((termSources g.classes.length)[term.val]?).map
      (CycleSource.value (Integer.Bridge.GatherSources.ofExpanded load store native)
        (fun index => if h : index < (ProviderKind.bigint g.classes.length).readCount then
          r ⟨index, h⟩ else 0) bitPoint)).getD 0
  onCycles p hp := by
    rw [traceProducts_gathers, List.mem_append] at hp
    rcases hp with hp | hp <;>
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
      rfl

/-- **The Xbigint entry of the slot registrations**: one provider that reads all four gathers,
next to each other in slot order.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body`, `:221-223`
(`OffsetGather::prefix_claim`),
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::RegisteredBigint::cycle_pairs` -/
def registrations {logT : ℕ} (load store : Bool)
    (reads : O.Data → (Fin wordBits → F128) → (Fin logT → F128) →
      Fin (ProviderKind.bigint g.classes.length).readCount → F128) :
    GatherRegistrations O logT :=
  .provider (g.provider load store reads)

/-- **`router.slots` reads the four gathers and `router.cycles` the one provider.** -/
theorem registrations_views {logT : ℕ} (load store : Bool)
    (reads : O.Data → (Fin wordBits → F128) → (Fin logT → F128) →
      Fin (ProviderKind.bigint g.classes.length).readCount → F128) :
    registeredGathers (g.registrations load store reads) = g.gathers ∧
      registeredProviders (g.registrations load store reads) = [g.provider load store reads] ∧
      freeGathers (g.registrations load store reads) = [] := by
  refine ⟨?_, rfl, ?_⟩ <;>
    simp [registrations, registeredGathers, freeGathers, GatherRegistrations.provider,
      Function.comp_def, provider]

/-- **The gathers at the registration's coefficient vector**: the endpoint coefficients are the
first entries of the vector, and each class takes its two gather coefficients after them, in
class order (`Bigint.splitGammas`).
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs:350` and `:367`
(`RegisteredBigint::register`) -/
def ofDraws {n : ℕ} (sources : RamSources O) (endpoints : List Keccak.Link.Endpoint)
    (classes : Fin n → ClassRecords O)
    (taus : ∀ j, Fin (classes j).reduction.logRecords → F128) (advice imm : O.Data → Weight F128)
    (v : Fin (endpoints.length + 2 * n) → F128) : BigintGathers O where
  sources := sources
  endpoints := endpoints
  coefficients := (splitGammas endpoints.length n v).1
  classes := drawnClasses classes taus (splitGammas endpoints.length n v).2
  advice := advice
  imm := imm

/-- **The registration's end claim is the registered sum of the slot gathers.** With each
native endpoint's residual its RAM residual, `Bigint.GathersClose` (the end claim of the
registration's certificate `BigintParts.registration_checkedAt_rows`) says exactly that the four
Xbigint gathers' residuals close the router's sum with the residual `other` of the rest of the
router. -/
theorem gathersClose_iff {n : ℕ} (logT : ℕ) (sources : RamSources O)
    (endpoints : List Keccak.Link.Endpoint) (classes : Fin n → ClassRecords O)
    (taus : ∀ j, Fin (classes j).reduction.logRecords → F128) (advice imm : O.Data → Weight F128)
    (data : O.Data) (other : F128) (v : Fin (endpoints.length + 2 * n) → F128) :
    GathersClose logT classes taus advice imm data (fun e => endpoints[e].residual sources data)
        other v ↔
      (((ofDraws sources endpoints classes taus advice imm v).gathers.map fun x =>
        x.residual logT data).sum + other = 0) := by
  rw [gathers_residual]
  refine iff_of_eq (congrArg (· = (0 : F128)) ?_)
  dsimp only [GathersClose, MembershipGathersClose, ofDraws, Keccak.Link.weightedResidual]
  ring

/-- The off-trace RAM gathers, one at a time. -/
theorem traceProducts_ram :
    traceProducts (Keccak.Link.sideGather g.sources .pre
        (Keccak.Link.coefficientPairs g.endpoints g.coefficients)) = [] ∧
      traceProducts (Keccak.Link.sideGather g.sources .post
        (Keccak.Link.coefficientPairs g.endpoints g.coefficients)) = [] :=
  have off := Keccak.Link.registerGathers_offTrace g.sources g.endpoints g.coefficients
  ⟨off _ (by simp [Keccak.Link.registerGathers]), off _ (by simp [Keccak.Link.registerGathers])⟩

/-- The two membership gathers push one weight per class. -/
theorem traceProducts_members_length :
    (traceProducts (adviceGather g.classes g.advice)).length = g.classes.length ∧
      (traceProducts (immGather g.classes g.imm)).length = g.classes.length := by
  rw [traceProducts_adviceGather, traceProducts_immGather]
  exact ⟨by rw [adviceGather, List.length_map], by rw [immGather, List.length_map]⟩

/-- The two membership gathers push one weight per class, each with one value `c`. -/
theorem traceProducts_members_const {α : Type} (c d : α) :
    (traceProducts (adviceGather g.classes g.advice)).map (fun _ => c) ++
        (traceProducts (immGather g.classes g.imm)).map (fun _ => d) =
      List.replicate g.classes.length c ++ List.replicate g.classes.length d := by
  rw [List.map_const', List.map_const', g.traceProducts_members_length.1,
    g.traceProducts_members_length.2]

/-- The provider's trace products have the sources `termSources`. -/
theorem provider_termSources {logT : ℕ} (load store : Bool)
    (reads : O.Data → (Fin wordBits → F128) → (Fin logT → F128) →
      Fin (ProviderKind.bigint g.classes.length).readCount → F128) :
    (g.provider load store reads).termSources = termSources g.classes.length := by
  simp only [Provider.termSources, provider, gathers, Keccak.Link.registerGathers,
    ProviderKind.sources, List.cons_append, List.nil_append, List.zip_cons_cons, List.zip_nil_left,
    List.flatMap_cons, List.flatMap_nil, g.traceProducts_ram.1, g.traceProducts_ram.2,
    List.map_nil, List.append_nil, termSources]
  exact g.traceProducts_members_const _ _

/-- The coefficient of each trace product: $\alpha_{\mathrm{Advice}}$ for the first `n`,
$\alpha_{\mathrm{Imm}}$ for the next `n`. -/
theorem provider_termAlphas {logT : ℕ} (load store : Bool)
    (reads : O.Data → (Fin wordBits → F128) → (Fin logT → F128) →
      Fin (ProviderKind.bigint g.classes.length).readCount → F128) (a₀ a₁ a₂ a₃ : F128) :
    (g.provider load store reads).termAlphas [a₀, a₁, a₂, a₃] =
      List.replicate g.classes.length a₂ ++ List.replicate g.classes.length a₃ := by
  simp only [Provider.termAlphas, provider, gathers, Keccak.Link.registerGathers,
    List.cons_append, List.nil_append, List.zip_cons_cons, List.zip_nil_left,
    List.flatMap_cons, List.flatMap_nil, g.traceProducts_ram.1, g.traceProducts_ram.2,
    List.map_nil, List.append_nil]
  exact g.traceProducts_members_const _ _

/-- The provider has two trace products per class. -/
theorem provider_products_length {logT : ℕ} (load store : Bool)
    (reads : O.Data → (Fin wordBits → F128) → (Fin logT → F128) →
      Fin (ProviderKind.bigint g.classes.length).readCount → F128) :
    (g.provider load store reads).products.length = g.classes.length + g.classes.length := by
  simp only [Provider.products, provider, traceProducts_gathers, List.length_append, adviceGather,
    immGather, List.length_map]

/-- **The provider has the fixed sources of its kind**: the RAM gathers push no weight, the
`Advice` and `Imm` gathers push one per class, and each trace product's source value is its
gather's source.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::RegisteredBigint::cycle_pairs` -/
theorem provider_fixed {logT : ℕ} (load store : Bool)
    (reads : O.Data → (Fin wordBits → F128) → (Fin logT → F128) →
      Fin (ProviderKind.bigint g.classes.length).readCount → F128) :
    (g.provider load store reads).Fixed load store := by
  refine ⟨?_, fun bitPoint native r term => ?_⟩
  · simp only [provider, gathers, Keccak.Link.registerGathers, List.cons_append, List.nil_append,
      List.map_cons, List.map_nil, g.traceProducts_ram.1, g.traceProducts_ram.2,
      List.length_nil, ProviderKind.traceCounts, g.traceProducts_members_length.1,
      g.traceProducts_members_length.2]
  · rw [provider_termSources]
    rfl

/-- The source value of trace product `i` of `n + n`: `Advice` below `n`, `Imm` from `n`. -/
theorem termSources_value (n : ℕ) (native : Integer.Bridge.GatherSources) (read : ℕ → F128)
    (bitPoint : Fin wordBits → F128) (i : ℕ) (hi : i < n + n) :
    (((termSources n)[i]?).map (CycleSource.value native read bitPoint)).getD 0 =
      if i < n then native.advice else native.imm := by
  by_cases h : i < n
  · rw [termSources, List.getElem?_append_left (by rw [List.length_replicate]; exact h),
      List.getElem?_replicate_of_lt h]
    simp only [Option.map_some, Option.getD_some, CycleSource.value,
      Integer.Bridge.SourceId.nativeClaim, h, ↓reduceIte]
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp h)
    have hLe : (List.replicate n (CycleSource.native .advice)).length ≤ n + j := by
      rw [List.length_replicate]; omega
    rw [termSources, List.getElem?_append_right hLe,
      List.length_replicate, Nat.add_sub_cancel_left, List.getElem?_replicate_of_lt (by omega)]
    simp only [Option.map_some, Option.getD_some, CycleSource.value,
      Integer.Bridge.SourceId.nativeClaim, h, ↓reduceIte]

/-- **The provider contract on source values**: when the native `Advice` and `Imm` openings are
the two tables at the common points, every trace product's source value is its source table
there.

How to read it: the two premises are the source connection, which the caller proves from the
openings, as for the binary products (`Binary.BinaryView.binaryProvider_sourcesAgree`).
`crates/binary-jolt-verifier/src/bitz/bridge/claims.rs::SourceId::native_value`
-/
theorem provider_sourcesAgree {logT : ℕ} (load store : Bool)
    (reads : O.Data → (Fin wordBits → F128) → (Fin logT → F128) →
      Fin (ProviderKind.bigint g.classes.length).readCount → F128) (data : O.Data)
    (bitPoint : Fin wordBits → F128) (cyclePoint : Fin logT → F128) (native : List F128)
    (hAdvice : (Integer.Bridge.GatherSources.ofExpanded load store native).advice =
      multilinearAt cyclePoint (atBit logT bitPoint (g.advice data)))
    (hImm : (Integer.Bridge.GatherSources.ofExpanded load store native).imm =
      multilinearAt cyclePoint (atBit logT bitPoint (g.imm data))) :
    (g.provider load store reads).SourcesAgree data bitPoint cyclePoint native := by
  intro term
  have hTerm : term.val < g.classes.length + g.classes.length :=
    g.provider_products_length load store reads ▸ term.isLt
  have hProducts : (g.provider load store reads).products =
      (adviceGather g.classes g.advice).products ++ (immGather g.classes g.imm).products :=
    g.traceProducts_gathers
  have hA : (adviceGather g.classes g.advice).products.length = g.classes.length := by
    rw [adviceGather, List.length_map]
  show (((termSources g.classes.length)[term.val]?).map _).getD 0 = _
  rw [termSources_value _ _ _ _ _ hTerm, List.get_of_eq hProducts term, List.get_eq_getElem]
  by_cases h : term.val < g.classes.length
  · rw [List.getElem_append_left (hA ▸ h)]
    simp only [h, ↓reduceIte, hAdvice, adviceGather, List.getElem_map, MemberClass.product]
  · rw [List.getElem_append_right (by rw [hA]; exact not_lt.mp h)]
    simp only [h, ↓reduceIte, hImm, immGather, List.getElem_map, MemberClass.product]

/-- **A sum over two groups of `n` terms**: the first `n` terms take coefficient `a` and source
`A`, the next `n` take `b` and `B`. -/
theorem sum_two_groups (n N : ℕ) (hN : N = n + n) (a b A B : F128) (o src : ℕ → F128)
    (hsrc : ∀ i < n + n, src i = if i < n then A else B) :
    ∑ t : Fin N, (List.replicate n a ++ List.replicate n b).getD t 0 * o t * src t =
      a * (∑ i : Fin n, o i) * A + b * (∑ i : Fin n, o (n + i)) * B := by
  subst hN
  rw [Fin.sum_univ_eq_sum_range (fun i => (List.replicate n a ++ List.replicate n b).getD i 0 *
      o i * src i), Fin.sum_univ_eq_sum_range o, Fin.sum_univ_eq_sum_range (fun i => o (n + i)),
    Finset.sum_range_add, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i hi => ?_)
    (Finset.sum_congr rfl fun i hi => ?_) <;> have hi' := Finset.mem_range.mp hi
  · have hLt : i < (List.replicate n a).length := by rw [List.length_replicate]; exact hi'
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hLt,
      List.getElem?_replicate_of_lt hi', Option.getD_some, hsrc i (by omega)]
    simp only [hi', ↓reduceIte]
  · have hLe : (List.replicate n a).length ≤ n + i := by rw [List.length_replicate]; omega
    have hNot : ¬ n + i < n := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hLe, List.length_replicate,
      Nat.add_sub_cancel_left, List.getElem?_replicate_of_lt hi', Option.getD_some,
      hsrc (n + i) (by omega)]
    simp only [hNot, ↓reduceIte]

/-- **The provider's terminal is the sum of Rust's `cycle_pairs` products.** For the four gather
coefficients $\alpha_0, \dots, \alpha_3$, the terminal is
$\alpha_2 (\sum_k P_{A,k})\, A + \alpha_3 (\sum_k P_{I,k})\, I$: the `Advice` group of pushed
weights times the native `Advice` opening, plus the `Imm` group times the native `Imm` opening.
The two RAM gathers have empty groups, so their terms `gatherTerm α [] s` vanish. Rust's loop
takes the `Advice` group as the first `n` pushed weights and the `Imm` group as the next `n`.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::RegisteredBigint::cycle_pairs` -/
theorem provider_terminal {logT : ℕ} (load store : Bool)
    (reads : O.Data → (Fin wordBits → F128) → (Fin logT → F128) →
      Fin (ProviderKind.bigint g.classes.length).readCount → F128)
    (part : VirtualOperands.Part F128) (native outputs : List F128) {a₀ a₁ a₂ a₃ : F128}
    (alphas : part.alphas = [a₀, a₁, a₂, a₃]) :
    (g.provider load store reads).terminal part native outputs =
      gatherTerm a₂ (List.ofFn fun i : Fin g.classes.length => outputs.getD i 0)
          (Integer.Bridge.GatherSources.ofExpanded load store native).advice +
        gatherTerm a₃ (List.ofFn fun i : Fin g.classes.length =>
          outputs.getD (g.classes.length + i) 0)
          (Integer.Bridge.GatherSources.ofExpanded load store native).imm := by
  unfold Provider.terminal
  rw [alphas, provider_termAlphas]
  simp only [gatherTerm, List.sum_ofFn]
  exact sum_two_groups g.classes.length _ (g.provider_products_length load store reads) a₂ a₃
    (Integer.Bridge.GatherSources.ofExpanded load store native).advice
    (Integer.Bridge.GatherSources.ofExpanded load store native).imm (fun i => outputs.getD i 0)
    (fun i => (((termSources g.classes.length)[i]?).map (CycleSource.value
      (Integer.Bridge.GatherSources.ofExpanded load store native)
      (fun index => if h : index < (ProviderKind.bigint g.classes.length).readCount then
        outputs.getD ((g.provider load store reads).products.length + index) 0 else 0)
      part.bitPoint)).getD 0)
    fun i hi => termSources_value _ _ _ _ i hi

end BigintGathers

end BinaryJoltQed.Piop.Composition.Full.Spine.BigintParts
