import BinaryJoltQed.Hart.Run
import BinaryJoltQed.Refinement.Relation

/-!
# Fetching a word in Sail

The state part of `Rv64i.Represents` names no instruction. `StateAgrees` is that part, and
`FetchesWord` says which word Sail fetches. The laws of an instruction set are stated over these two,
so they do not depend on `Rv64i.Instr`. `StateAgrees.fetchesWord` gives the fetched word from its four bytes in memory.
`fetch_same` shows that two agreeing states with the same memory fetch the same word.
-/

open Sail Sail.ConcurrencyInterfaceV1 LeanRV64D LeanRV64D.Functions
open BinaryJoltQed.Rv64i

noncomputable section

namespace BinaryJoltQed.Full

variable {K : ℕ}

/-- Sail's `fetch` at the PC `pc` returns the 32-bit word `bits` and changes no state. -/
def FetchesWord (s : SailState) (pc : Word) (bits : BitVec 32) : Prop :=
  s.regs.get? Register.PC = some pc ∧ fetch () s = .ok (.F_Base bits) s

/-- Sail fetches at most one word. -/
theorem FetchesWord.unique {s : SailState} {pc pc' : Word} {bits bits' : BitVec 32}
    (first : FetchesWord s pc bits) (second : FetchesWord s pc' bits') : bits = bits' := by
  have same := first.2.symm.trans second.2
  injection same with same
  injection same

/-- The state part of `Rv64i.Represents`, without its two code fields. -/
structure StateAgrees (w : Window K) (σ : State K) (s : SailState) : Prop where
  pc : s.regs.get? Register.PC = some σ.pc
  regs : ∀ r : Reg, r ≠ 0 → rX_bits (.Regidx r) s = .ok (σ.read r) s
  ram : ∀ k : Fin K, ∀ b < 8, s.mem.get? (w.lowestAddress.toNat + 8 * k.val + b) =
    some (((σ.ram k) >>> (8 * b)).setWidth 8)
  inv : Step.StepInvariant s
  misa : s.regs.get? Register.misa = some Decode.resetMisa
  htif : s.regs.get? Register.htif_tohost_base = some none
  pma : s.regs.get? Register.pma_regions = some WholeRun.platformPma
  window : WholeRun.ioRegion.base.toNat ≤ w.lowestAddress.toNat
  mprv : Assumptions.MstatusMprvZero s

/-- `Rv64i.Represents` is `StateAgrees` with the two conditions on the code. -/
theorem represents_iff_stateAgrees {prog : Rv64i.Program} {image : ℕ → Option (BitVec 8)}
    {w : Window K} {σ : State K} {s : SailState} :
    Rv64i.Represents prog image w σ s ↔
      StateAgrees w σ s ∧ (∀ pc i, prog pc = some i → CodeAt image pc i) ∧
        CodeIntact prog image s :=
  ⟨fun h => ⟨⟨h.pc, h.regs, h.ram, h.inv, h.misa, h.htif, h.pma, h.window, h.mprv⟩, h.code,
      h.intact⟩,
    fun ⟨h, code, intact⟩ => { h with code, intact }⟩

/-- Sail fetches the word whose four bytes lie at an aligned PC, if it is not a compressed
instruction. -/
theorem StateAgrees.fetchesWord {w : Window K} {σ : State K} {s : SailState}
    (agrees : StateAgrees w σ s) (aligned : σ.pc.toNat % 4 = 0) {b0 b1 b2 b3 : BitVec 8}
    (m0 : s.mem.get? σ.pc.toNat = some b0) (m1 : s.mem.get? (σ.pc.toNat + 1) = some b1)
    (m2 : s.mem.get? (σ.pc.toNat + 2) = some b2) (m3 : s.mem.get? (σ.pc.toNat + 3) = some b3)
    (base : (b1 ++ b0 : BitVec 16).extractLsb 1 0 = 0b11#2)
    (low : JoltISA.RAM_START_ADDRESS ≤ σ.pc.toNat) (high : σ.pc.toNat + 4 ≤ 2 ^ 64) :
    FetchesWord s σ.pc (b3 ++ b2 ++ (b1 ++ b0)) := by
  refine ⟨agrees.pc, ?_⟩
  have even : σ.pc.getLsbD 0 = false := by
    have : σ.pc.toNat % 2 = 0 := by omega
    simp [BitVec.getLsbD, Nat.testBit_zero, this]
  have lower := WholeRun.memParcel_eq_of_bytes s σ.pc.toNat b0 b1 m0 m1
  have upper := WholeRun.memParcel_eq_of_bytes s (σ.pc.toNat + 2) b2 b3 m2 m3
  have next : (σ.pc + 2#64).toNat = σ.pc.toNat + 2 := by
    apply BitVec.toNat_add_of_lt
    change σ.pc.toNat + 2 < 2 ^ 64
    omega
  have inRam (pc : Word) (above : JoltISA.RAM_START_ADDRESS ≤ pc.toNat)
      (below : pc.toNat + 2 ≤ 2 ^ 64) :=
    WholeRun.matching_platform_ram pc 2 above (by decide) (by decide) below
  have fetched := WholeRun.fetch_regions s agrees.inv σ.pc agrees.pc even WholeRun.platformPma
    WholeRun.ramRegion agrees.pma rfl rfl low (by omega) (inRam _ low (by omega)) agrees.htif
    (by
      intro b inside
      interval_cases b
      · exact ⟨b0, m0⟩
      · exact ⟨b1, m1⟩)
    (by
      intro _
      refine ⟨inRam _ (by rw [next]; omega) (by rw [next]; omega), high, ?_⟩
      intro b inside
      interval_cases b
      · exact ⟨b2, m2⟩
      · exact ⟨b3, m3⟩)
  simpa only [WholeRun.fetchedAt, lower, upper, base, ↓reduceIte] using fetched

open WholeRun (ramRegion ioRegion platformPma memParcel)
open private WholeRun.mem_read_fetch_parcel WholeRun.not_mmio_ram from BinaryJoltQed.Hart.Run

private theorem regions (a : Word) :
    let region := matching_pma platformPma (.Physaddr a) 2
    region = some ioRegion ∨ region = none ∨
      (region = some ramRegion ∧ JoltISA.RAM_START_ADDRESS ≤ a.toNat) := by
  have zero : zero_extend (m := 64) a = a := by
    simpa only [zero_extend, Sail.BitVec.zeroExtend, BitVec.zeroExtend_eq_setWidth]
      using BitVec.setWidth_eq a
  simp only [platformPma, matching_pma, matching_pma_bits_range, bits_of_physaddr, zero]
  split
  · exact Or.inl rfl
  split
  · rename_i inside
    refine Or.inr (Or.inr ⟨rfl, ?_⟩)
    change range_subset a 2#64 0x80000000#64 0xFFFFFFFF80000000#64 = true at inside
    simp only [range_subset, zopz0zIzJ_u, Sail.BitVec.toNatInt, Bool.and_eq_true,
      decide_eq_true_eq, Int.ofNat_eq_natCast, Int.ofNat_le, BitVec.toNat_sub, BitVec.toNat_add,
      BitVec.toNat_ofNat] at inside
    simp only [JoltISA.RAM_START_ADDRESS]
    omega
  · exact Or.inr (Or.inl rfl)

open Sail.ConcurrencyInterfaceV1.PreSail in
/-- A successful instruction parcel read depends only on memory. The other outcomes are an
access or alignment fault, or a missing byte in Sail's memory map. -/
private theorem parcel_cases {w : Window K} {σ : State K} {s t : SailState}
    (hs : StateAgrees w σ s) (ht : StateAgrees w σ t) (mem : t.mem = s.mem) (a : Word) :
    let read := mem_read (.InstructionFetch ()) (.Physaddr a) 2 false false false
    (∃ v, read s = .ok (.Ok v) s ∧ read t = .ok (.Ok v) t) ∨
      (∃ e, read s = .ok (.Err e) s) ∨ ∃ e, read s = .error e s := by
  dsimp only
  obtain ⟨ms, hms⟩ := Step.readReg_present Register.mstatus s (hs.inv.present _)
  have hp := readReg_eq_of_get? Register.cur_privilege s _ hs.inv.machine
  have heff : effectivePrivilege (.InstructionFetch ()) ms .Machine s = .ok .Machine s := rfl
  have pma := readReg_eq_of_get? Register.pma_regions s _ hs.pma
  rcases regions a with io | absent | ⟨ram, lower⟩
  · right; left
    cases aligned : is_aligned_paddr (.Physaddr a) 2 <;>
      simp [mem_read, heff, hms, hp, mem_read_priv, mem_read_priv_meta, checked_mem_read,
        phys_access_check, HartConfig.pmpCheck_run, pmaCheck, pma, io, ioRegion, aligned,
        Functions.not, alignmentFaultFromAccessType, accessFaultFromAccessType,
        MemoryOpResult_drop_meta, bind, EStateM.bind, pure, EStateM.pure]
  · right; left
    simp [mem_read, heff, hms, hp, mem_read_priv, mem_read_priv_meta, checked_mem_read,
      phys_access_check, HartConfig.pmpCheck_run, pmaCheck, pma, absent, accessFaultFromAccessType,
      MemoryOpResult_drop_meta, bind, EStateM.bind, pure, EStateM.pure]
  · by_cases bytes : ∀ i < 2, ∃ b, s.mem.get? (a.toNat + i) = some b
    · refine Or.inl ⟨_, WholeRun.mem_read_fetch_parcel s hs.inv.machine (hs.inv.present _)
        a _ _ hs.pma ram rfl rfl lower hs.htif bytes, ?_⟩
      simpa only [memParcel, WholeRun.memByte, mem] using
        WholeRun.mem_read_fetch_parcel t ht.inv.machine (ht.inv.present _) a _ _ ht.pma ram
          rfl rfl lower ht.htif (by rw [mem]; exact bytes)
    right; right
    have missing : s.mem.get? a.toNat = none ∨ s.mem.get? (a.toNat + 1) = none := by
      by_contra! present
      apply bytes
      intro j hj
      interval_cases j
      · exact Option.ne_none_iff_exists'.mp present.1
      · exact Option.ne_none_iff_exists'.mp present.2
    have bad : ∃ e, LeanRV64D.Functions.read_ram .Read_plain (.Physaddr a) 2 false s =
        .error e s := by
      dsimp [LeanRV64D.Functions.read_ram, LeanRV64D.ConcurrencyInterfaceV1.sail_mem_read,
        Sail.ConcurrencyInterfaceV1.PreSail.sail_mem_read, default_meta]
      cases lo : s.mem.get? a.toNat
      · refine ⟨.OutOfMemoryRange a.toNat, ?_⟩
        simp only [bind, EStateM.bind, pure, EStateM.pure, readBytes, readByte,
          MonadStateOf.get, EStateM.get, getThe, get, lo, throw, throwThe,
          MonadExceptOf.throw, EStateM.throw]
      · have hi := missing.resolve_left (by rw [lo]; simp)
        refine ⟨.OutOfMemoryRange (a.toNat + 1), ?_⟩
        simp only [bind, EStateM.bind, pure, EStateM.pure, readBytes, readByte,
          MonadStateOf.get, EStateM.get, getThe, get, lo, hi, throw, throwThe,
          MonadExceptOf.throw, EStateM.throw]
    obtain ⟨e, bad⟩ := bad
    exact ⟨e, by simp [mem_read, heff, hms, hp, mem_read_priv, mem_read_priv_meta,
      checked_mem_read, phys_access_check, HartConfig.pmpCheck_run, pmaCheck, pma, ram,
      ramRegion, WholeRun.not_mmio_ram s a lower hs.htif, read_kind_of_flags, bad,
      bind, EStateM.bind, pure, EStateM.pure]⟩

/-- Two Sail states that agree with the same machine state and have the same memory fetch the
same word. Read `fetch_same hs ht mem fetches` as: if `s` fetches `bits` at `σ.pc`, so does `t`.
`t` typically differs from `s` only in auxiliary registers, such as the retirement flag that
`try_step` sets before it fetches. -/
theorem fetch_same {w : Window K} {σ : State K} {s t : SailState} {bits : BitVec 32}
    (hs : StateAgrees w σ s) (ht : StateAgrees w σ t) (mem : t.mem = s.mem)
    (fetches : FetchesWord s σ.pc bits) : fetch () t = .ok (.F_Base bits) t := by
  have hf := fetches.2
  have read := parcel_cases hs ht mem
  have pcS := readReg_eq_of_get? Register.PC s _ hs.pc
  have pcT := readReg_eq_of_get? Register.PC t _ ht.pc
  have transS := fun a => WholeRun.translateAddr_fetch_of_machine a s hs.inv.machine (hs.inv.present _)
  have transT := fun a => WholeRun.translateAddr_fetch_of_machine a t ht.inv.machine (ht.inv.present _)
  unfold fetch SailME.run Sail.ConcurrencyInterfaceV1.PreSail.PreSailME.run at hf ⊢
  cases h0 : σ.pc.getLsbD 0 <;> cases h1 : σ.pc.getLsbD 1 <;>
    simp [h0, h1, get_config_rvfi, pcS, pcT, ext_fetch_check_pc, Step.currentlyEnabled_Zca_run s hs.inv,
      Step.currentlyEnabled_Zca_run t ht.inv, Sail.BitVec.access, ← BitVec.getLsbD_eq_getElem,
      transS, transT, bind, EStateM.bind, pure, EStateM.pure, EStateM.map,
      ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift,
      MonadLift.monadLift, liftM, monadLift, Functor.map, orM, andM, toBool, bne, BEq.beq,
      Functions.not] at hf ⊢
  all_goals
    rcases read σ.pc with ⟨lo, low, low'⟩ | ⟨e, fault⟩ | ⟨e, fault⟩
    case inr.inl => simp [fault, pcS, EStateM.bind, EStateM.map, EStateM.pure, ExceptT.bindCont] at hf
    case inr.inr => simp [fault] at hf
    cases compressed : isRVC lo <;>
      simp [low, low', compressed, pcS, pcT, transS, transT, EStateM.bind, EStateM.map,
        EStateM.pure, ExceptT.bindCont] at hf ⊢
    rcases read (Sail.BitVec.addInt σ.pc 2) with ⟨hi, high, high'⟩ | ⟨e, fault⟩ | ⟨e, fault⟩
    · simpa [high, high', EStateM.pure, ExceptT.bindCont] using hf
    · simp [fault, EStateM.pure] at hf
    · simp [fault] at hf

end BinaryJoltQed.Full
