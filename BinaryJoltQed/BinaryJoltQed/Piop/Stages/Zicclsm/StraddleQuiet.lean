import BinaryJoltQed.Piop.Stages.Zicclsm.Admitted
import BinaryJoltQed.Piop.Stages.Ports.Memory
import BinaryJoltQed.Records.PublicTiles.Proofs.Rank

/-!
# The overlap and the write cycles of the straddle ports on the cube

Two claims about the port tables of `memory.read` hold on the Boolean cube for every witness that
meets the input claims of the `RV64I_Zicclsm` PIOP (`ZicclsmPre`) and whose port tables are
supported on the cycles of live records (`PortReadsAtRecords` for the first claim,
`PortWritesAtStores` for the second):

* **No overlap.** The port reads of a cycle meet no native protected store change:
  `portOverlapResidual` vanishes at every bit and cycle, so its weighted sum `E(p)`
  (`portOverlapValue`), the coefficient of `γ_p γ_mem` in the RAM read equation of `memory.read`,
  is zero at every bit point. Rust checks the overlap in no stage before `memory.read`; only
  `memory.read` tests `E(p) = 0` (`port_output`,
  `crates/binary-jolt-verifier/src/claims/ram/read_checking.rs:72-90`). So no stage carries an
  overlap claim to `memory.read`: the claim enters its input claims through the forward direction
  of `Stage.Cert.seq_with_pre`, which only completeness uses.
* **Disjoint write cycles.** At every cycle either the native protected-write residual or the
  summed port write vanishes (`WriteCyclesDisjoint`), which splits the combined protection
  residual on the cube (`combinedProtection_splits_of_disjoint`).

Both follow from one fact: every port read or write falls on the cycle of a live record, and at
such a cycle the native store does not change RAM. A live record names a cycle whose access kind
and byte offset are its class's (`StraddleKeyLinkHolds`); at a load the bytecode store flag is
zero, and at a straddling store the lane relation forces the native increment to zero.

## Main definitions

* `RecordCycle`, `StoreRecordCycle`: the cycles that a live record names.
* `PortReadsAtRecords`, `PortWritesAtStores`: every port read, and every port write, falls on
  such a cycle (open hypotheses about the port tables, which are parameters).
* `StraddleCyclesQuiet`: no native store change at a straddling cycle (a hypothesis here,
  proved under `ZicclsmPre` by `straddleCyclesQuiet_of_zicclsmPre` in
  `Zicclsm/RoutedColumns.lean`).
* `zicclsmProtectedResidual`: the native protected-write residual under mask 2.

## Main statements

* `portOverlapResidual_eq_zero_of_quiet`, `writeCyclesDisjoint_of_quiet`: the two claims from
  port tables supported on cycles without native store changes.
* `recordCycle_quiet`: a live record's cycle has no native store change.
* `portOverlapResidual_eq_zero_of_pre`, `portOverlapValue_eq_zero_of_pre`: no overlap.
* `writeCyclesDisjoint_of_pre`, `combinedProtection_splits_of_pre`: disjoint write cycles, and
  the split they give.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive (OracleBundle)
open BinaryJoltQed.Protocol
open BinaryJoltQed.Protocol.EvalContext (mleAt)
open BinaryJoltQed.Verifier.Transcript (F128)
open BinaryJoltQed.Piop.Straddle (Family)

variable {O : OracleBundle} {a t : ℕ}

/-! ## Port tables supported on quiet cycles -/

/-- **No overlap on the cube when the port reads fall on quiet cycles**: if every port read falls
on a cycle of `quietCycle`, and no such cycle changes RAM by a native store
(`Store(j) Inc[b, j] = 0`), the overlap residual vanishes at every bit and cycle. -/
theorem portOverlapResidual_eq_zero_of_quiet (H : PortMemoryHooks O a t)
    (mask : Fin (2 ^ a) → F128) (store : Fin (2 ^ t) → F128) (inc : Fin 64 → Fin (2 ^ t) → F128)
    (d : O.Data) (quietCycle : Fin (2 ^ t) → Prop)
    (reads : ∀ i k cycle, H.portRa i d k cycle ≠ 0 → quietCycle cycle)
    (quiet : ∀ cycle, quietCycle cycle → ∀ bit, store cycle * inc bit cycle = 0) :
    ∀ bit cycle, portOverlapResidual H mask store inc d bit cycle = 0 := by
  intro bit cycle
  unfold portOverlapResidual
  by_cases held : quietCycle cycle
  · rw [mul_assoc, quiet cycle held bit, mul_zero]
  · have none : ∑ i, ∑ k, H.portRa i d k cycle * mask k = 0 :=
      Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun k _ => by
        rw [not_not.mp (mt (reads i k cycle) held), zero_mul]
    rw [none, zero_mul, zero_mul]

/-- **Disjoint write cycles when the port writes fall on quiet cycles**: if every port write
falls on a cycle of `quietCycle`, and the native residual vanishes at every such cycle, then at
every cycle the native residual or the summed port write vanishes. -/
theorem writeCyclesDisjoint_of_quiet (H : PortMemoryHooks O a t)
    (native : Fin 64 → Fin (2 ^ t) → F128) (d : O.Data) (quietCycle : Fin (2 ^ t) → Prop)
    (writes : ∀ w k bit cycle, H.portWa w d k bit cycle ≠ 0 → quietCycle cycle)
    (quiet : ∀ cycle, quietCycle cycle → ∀ bit, native bit cycle = 0) :
    WriteCyclesDisjoint H native d := by
  intro cycle
  by_cases held : quietCycle cycle
  · exact Or.inl (quiet cycle held)
  · exact Or.inr fun k bit => Finset.sum_eq_zero fun w _ =>
      not_not.mp (mt (writes w k bit cycle) held)

/-! ## The cycles of the live records -/

variable (adm : ZicclsmAdmitted)

/-- **A cycle that a live record names**: some live rank of a declared family has cycle `j`. -/
def RecordCycle (rows : StraddleRows) (j : Fin (2 ^ adm.layout.logT)) : Prop :=
  ∃ family m, adm.occupancy.records family = some m ∧
    ∃ g < (adm.census family).live, (rows family g).cycle = j.val

/-- **A cycle that a live store record names.** -/
def StoreRecordCycle (rows : StraddleRows) (j : Fin (2 ^ adm.layout.logT)) : Prop :=
  ∃ m, adm.occupancy.records .store = some m ∧
    ∃ g < (adm.census .store).live, (rows .store g).cycle = j.val

/-- **No native store change at a straddling cycle**: at a cycle whose access kind and byte
offset are a pair of the load family the bytecode store flag `Store(j)` is zero, and at a cycle
whose access kind and byte offset are a pair of the store family the native increment
`Inc[b, j]` is zero at every bit. The statements of this file take it as a hypothesis, and
`straddleCyclesQuiet_of_zicclsmPre` (`Zicclsm/RoutedColumns.lean`) proves it under `ZicclsmPre`.
Public bytecode clears the store flag of every load kind
(`crates/binary-jolt-verifier/src/public/bytecode.rs:471-473`), which bytecode read checking
binds. The lane block `RamResidual = Store·Inc + StoreInc`
(`crates/binary-jolt-arith/src/words/lane.rs:18`) has the empty store form at a straddling
store (`crates/binary-jolt-arith/src/decode.rs::store_form_for`, lines 509-520), so the lane
relation of `spartan.outer`, the first conjunct of `ZicclsmNativePre`, forces `Inc = 0` there. -/
def StraddleCyclesQuiet (bits : adm.layout.BitTable) : Prop :=
  ∀ family : Family, ∀ pair ∈ family.pairs, ∀ j : Fin (2 ^ adm.layout.logT),
    (Constraints.Run.laneRow zicclsmConfiguration bits adm.widths adm.pub j).accessKind
        zicclsmConfiguration = some pair.kind →
      (laneParts bits adm.widths j).pos.toNat % 8 = pair.offset →
      (family = .load → Tables.store adm.widths (bitsField bits) adm.pub j = 0) ∧
        (family = .store → ∀ bit, Tables.incTable (bitsField bits) bit j = 0)

variable {O : OracleBundle} (view : TableView adm.layout O)
  (H : PortMemoryHooks O adm.layout.logKRam adm.layout.logT)

/-- **Every port read falls on a cycle that a live record names**: the read-address table of each
accessor is zero off the cycles of the live records. This premise is unproved here: the port
tables are parameters, and their tie to the decoded records is the cycle-pointer one-hot relation
of `reduce.ports` (`RecordRelation::OneHot`,
`crates/binary-jolt-verifier/src/stages/reduce/ports/straddle/members.rs:96-141`). -/
def PortReadsAtRecords (d : O.Data) : Prop :=
  ∀ i k j, H.portRa i d k j ≠ 0 → RecordCycle adm (adm.straddleRowsOf view d) j

/-- **Every port write falls on a cycle that a live store record names**: only the store family
writes, at its records' cycles. This premise is unproved here.
`crates/binary-jolt-verifier/src/stages/reduce/ports/direction/straddle.rs::StraddlePort::delta`
(lines 20-27) -/
def PortWritesAtStores (d : O.Data) : Prop :=
  ∀ w k bit j, H.portWa w d k bit j ≠ 0 → StoreRecordCycle adm (adm.straddleRowsOf view d) j

variable {adm}

/-- **A live record's cycle has no native store change**: by the key link the cycle has the
access kind and byte offset of the record's class, a pair of its family; so the store flag is
zero for a load record and the native increment is zero for a store record. -/
theorem recordCycle_quiet {bits : adm.layout.BitTable} {rows : StraddleRows}
    (link : StraddleKeyLinkHolds adm bits rows) (quiet : StraddleCyclesQuiet adm bits)
    {family : Family} {m : ℕ} (hm : adm.occupancy.records family = some m) {g : ℕ}
    (hg : g < (adm.census family).live) (hj : (rows family g).cycle < 2 ^ adm.layout.logT) :
    (family = .load →
        Tables.store adm.widths (bitsField bits) adm.pub ⟨(rows family g).cycle, hj⟩ = 0) ∧
      (family = .store →
        ∀ bit, Tables.incTable (bitsField bits) bit ⟨(rows family g).cycle, hj⟩ = 0) := by
  obtain ⟨p, hp⟩ :=
    Option.isSome_iff_exists.mp ((Records.PublicTiles.Census.unrank_isSome_iff _ g).mpr hg)
  have pair : Zicclsm.tablePair (adm.table family (rows family)) g = some (family.pair p.1) := by
    simp only [Zicclsm.tablePair, ZicclsmAdmitted.table, Straddle.Table.pairAt, hp, Option.map_some]
  obtain ⟨kind, -, offset⟩ := link family m hm g _ pair hj
  exact quiet family _ (List.get_mem _ _) _ kind offset

variable (adm)

/-- **The native protected-write residual under mask 2**:
`(Σ_k RamRa[k, j] C(k)) Store(j) Inc[b, j]`, zero at every bit and cycle exactly when no native
store changes a protected word (`ProtectedStoresKeep`).
`crates/binary-jolt-kernels/src/ram/protection.rs::Protection` (lines 11-17) -/
def zicclsmProtectedResidual (bits : adm.layout.BitTable) (bit : Fin 64)
    (j : Fin (2 ^ adm.layout.logT)) : F128 :=
  (∑ k, Tables.ramRa adm.widths (bitsField bits) k j *
      Tables.protectedMask (R := F128) adm.protectedWords k) *
    Tables.store adm.widths (bitsField bits) adm.pub j * Tables.incTable (bitsField bits) bit j

variable {adm}

/-! ## From the input claims -/

variable (bitsOf : O.Data → adm.layout.BitTable)

/-- **No overlap on the cube under the input claims of the Zicclsm PIOP**: when every port read
falls on a record's cycle (`PortReadsAtRecords`) and straddling cycles change no RAM natively
(`StraddleCyclesQuiet`), the overlap of the port reads with the native protected stores vanishes
at every bit and cycle. A record names a cycle of the trace (`StraddleTablesValid`) whose kind and
offset are its class's (`StraddleKeyLinkHolds`): a load, whose store flag is zero, or a
straddling store, whose native increment is zero. -/
theorem portOverlapResidual_eq_zero_of_pre (d : O.Data) (pre : ZicclsmPre adm view bitsOf d)
    (reads : PortReadsAtRecords adm view H d) (quiet : StraddleCyclesQuiet adm (bitsOf d)) :
    ∀ bit cycle, portOverlapResidual H (Tables.protectedMask adm.protectedWords)
      (Tables.store adm.widths (bitsField (bitsOf d)) adm.pub)
      (Tables.incTable (bitsField (bitsOf d))) d bit cycle = 0 := by
  refine portOverlapResidual_eq_zero_of_quiet H _ _ _ d _ reads ?_
  rintro j ⟨family, m, hm, g, hg, onCycle⟩ bit
  have hj : _ < 2 ^ adm.layout.logT := onCycle ▸ j.isLt
  obtain rfl : j = ⟨_, hj⟩ := Fin.ext onCycle.symm
  have facts := recordCycle_quiet pre.2.1.2.1 quiet hm hg hj
  cases family
  · rw [facts.1 rfl, zero_mul]
  · rw [facts.2 rfl bit, mul_zero]

/-- **The overlap `E(p)` is zero at every bit point** under the input claims of the Zicclsm PIOP
and the two premises of `portOverlapResidual_eq_zero_of_pre`: the claim that `memory.read` reads
and tests as the coefficient of `γ_p γ_mem`, though no earlier stage checks it. -/
theorem portOverlapValue_eq_zero_of_pre (d : O.Data) (pre : ZicclsmPre adm view bitsOf d)
    (reads : PortReadsAtRecords adm view H d) (quiet : StraddleCyclesQuiet adm (bitsOf d))
    (p : Fin 6 → F128) :
    portOverlapValue H (Tables.protectedMask adm.protectedWords)
      (Tables.store adm.widths (bitsField (bitsOf d)) adm.pub)
      (Tables.incTable (bitsField (bitsOf d))) d p = 0 :=
  portOverlapValue_eq_zero _ _ _ _ _ (portOverlapResidual_eq_zero_of_pre view H bitsOf d pre reads
    quiet) p

/-- **Native and port writes fall on disjoint cycles under the input claims of the Zicclsm
PIOP**: every port write falls on a store record's cycle (`PortWritesAtStores`), a straddling
store cycle by the key link, at which the native increment, and so the native protected-write
residual, is zero (`StraddleCyclesQuiet`). -/
theorem writeCyclesDisjoint_of_pre (d : O.Data) (pre : ZicclsmPre adm view bitsOf d)
    (writes : PortWritesAtStores adm view H d) (quiet : StraddleCyclesQuiet adm (bitsOf d)) :
    WriteCyclesDisjoint H (zicclsmProtectedResidual adm (bitsOf d)) d := by
  refine writeCyclesDisjoint_of_quiet H _ d _ writes ?_
  rintro j ⟨m, hm, g, hg, onCycle⟩ bit
  have hj : _ < 2 ^ adm.layout.logT := onCycle ▸ j.isLt
  obtain rfl : j = ⟨_, hj⟩ := Fin.ext onCycle.symm
  have facts := recordCycle_quiet pre.2.1.2.1 quiet hm hg hj
  rw [zicclsmProtectedResidual, facts.2 rfl bit, mul_zero]

/-- **The combined protection residual splits on the cube under the input claims of the Zicclsm
PIOP**: `combinedProtection_splits_of_disjoint` with its disjointness premise discharged by
`writeCyclesDisjoint_of_pre`. -/
theorem combinedProtection_splits_of_pre (d : O.Data) (pre : ZicclsmPre adm view bitsOf d)
    (writes : PortWritesAtStores adm view H d) (quiet : StraddleCyclesQuiet adm (bitsOf d)) :
    (∀ k (bit : Fin 64) (cycle : Fin (2 ^ adm.layout.logT)),
        combinedProtectionResidual H (zicclsmProtectedResidual adm (bitsOf d))
          (Tables.protectedMask adm.protectedWords) d (bits bit) (bits cycle) k = 0) ↔
      (∀ bit cycle, zicclsmProtectedResidual adm (bitsOf d) bit cycle = 0) ∧
        ∀ k bit cycle, Tables.protectedMask adm.protectedWords k * H.portWrites d k bit cycle = 0 :=
  combinedProtection_splits_of_disjoint H _ _ d (writeCyclesDisjoint_of_pre view H bitsOf d pre
    writes quiet)

end BinaryJoltQed.Piop.Stages
