import BinaryJoltQed.Spec.Full.Epoch1.Instance

/-!
# No input or advice word lies above the RAM start

A run's initial RAM word is the image word XOR the input word XOR the advice word. The memory
layout puts the advice, input and output segments below `RAM_START_ADDRESS`. So at every RAM
word at or above the RAM start's word, the initial word is the image word.

A committed key's image starts at or above that word: Rust's `ImageInsideIo` check. This module
proves the layout half. `Program/Proofs/Run.lean` uses it to show that the run reads the
committed code.

## Main results

* `chainSegments_bounds`: every segment a contiguity chain accepts ends by its last end.
* `ioSegments_below_ramStart`: the output and untrusted advice segments end by the RAM start.
* `inputWord_eq_zero`: no input word lies at or above the RAM start's word.
* `adviceWord_eq_zero`: no advice word lies at or above the RAM start's word.
* `initialRam_memoryOf`: at or above the RAM start's word, the initial word is the image
  word.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Program

open BinaryJoltQed.Verifier (ramStart PublicIo wordCount)
open BinaryJoltQed.Spec.Full.Epoch1 (Frame AdviceShape AdviceBytes adviceWord adviceByte memoryOf)

/-! ### The I/O segments end by the RAM start -/

/-- **A contiguity chain bounds its segments.** Let `chainSegments prev l` accept with last end
`last`. Then `prev ≤ last`. Each segment `(s, e, z)` of `l` has a size `z` that is a multiple of
8, spans `[s, e)` with `e - s = z`, and ends by `last`.
`common/src/jolt_device.rs::validate_io_segments` -/
theorem chainSegments_bounds : ∀ {prev last : ℕ} (l : List (ℕ × ℕ × ℕ)),
    Verifier.Transcript.MemoryLayout.chainSegments prev l = .ok last →
    prev ≤ last ∧ ∀ s e z, (s, e, z) ∈ l → z % 8 = 0 ∧ s ≤ e ∧ e - s = z ∧ e ≤ last
  | prev, last, [], h => by
    rw [Verifier.Transcript.MemoryLayout.chainSegments] at h
    cases h
    exact ⟨le_rfl, by simp⟩
  | prev, last, (s, e, z) :: l, h => by
    rw [Verifier.Transcript.MemoryLayout.chainSegments] at h
    split at h
    · cases h
    · rename_i hc
      push_neg at hc
      obtain ⟨hp, hl⟩ := chainSegments_bounds l h
      refine ⟨by omega, ?_⟩
      intro s' e' z' hmem
      rcases List.mem_cons.1 hmem with heq | hmem
      · simp only [Prod.mk.injEq] at heq
        obtain ⟨rfl, rfl, rfl⟩ := heq
        omega
      · exact hl s' e' z' hmem

/-- An accepted `validate_io_segments` ran its chain to an end `last` at or below the RAM
start. That end is `io_end`, and Rust rejects `io_end > RAM_START_ADDRESS`.
`common/src/jolt_device.rs::validate_io_segments` -/
theorem validateIoSegments_end {m : BinaryJoltQed.Verifier.Transcript.MemoryLayout}
    (h : m.validateIoSegments = .ok ()) :
    ∃ last, Verifier.Transcript.MemoryLayout.chainSegments m.lowestAddress (m.adviceSegments ++
      [(m.inputStart.toNat, m.inputEnd.toNat, m.maxInputSize.toNat),
        (m.outputStart.toNat, m.outputEnd.toNat, m.maxOutputSize.toNat)]) = .ok last ∧
      last ≤ ramStart := by
  unfold Verifier.Transcript.MemoryLayout.validateIoSegments at h
  cases hv : Verifier.validateAdviceSizes m.maxTrustedAdviceSize.toNat
      m.maxUntrustedAdviceSize.toNat with
  | error e => simp [hv, bind, Except.bind] at h
  | ok u =>
  cases hc : Verifier.Transcript.MemoryLayout.chainSegments m.lowestAddress (m.adviceSegments ++
      [(m.inputStart.toNat, m.inputEnd.toNat, m.maxInputSize.toNat),
        (m.outputStart.toNat, m.outputEnd.toNat, m.maxOutputSize.toNat)]) with
  | error e => simp [hv, hc, bind, Except.bind] at h
  | ok last =>
  refine ⟨last, rfl, ?_⟩
  by_cases h1 : m.ioEnd.toNat = last
  · subst h1
    by_cases h2 : ramStart < m.ioEnd.toNat
    · simp [hv, hc, h2, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
    · omega
  · simp [hv, hc, h1, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h

/-- `PublicIo.of` accepts only a layout whose segments `validate_io_segments` accepts. -/
theorem validateIoSegments_of_publicIo {m : BinaryJoltQed.Verifier.Transcript.MemoryLayout}
    {inputs outputs : ByteArray}
    {io : PublicIo} (h : Verifier.PublicIo.of m inputs outputs = .ok io) :
    m.validateIoSegments = .ok () := by
  unfold Verifier.PublicIo.of at h
  cases hv : m.validateIoSegments with
  | error e => simp [hv, bind, Except.bind] at h
  | ok u => rfl

/-- **The output and untrusted advice segments end by the RAM start.** For a layout that
`validate_io_segments` accepts, the output segment starts at or below `RAM_START_ADDRESS`. The
untrusted advice segment of `max_untrusted_advice_size` bytes ends there too, and that size is a
multiple of 8.
`common/src/jolt_device.rs::validate_io_segments` -/
theorem ioSegments_below_ramStart {m : BinaryJoltQed.Verifier.Transcript.MemoryLayout}
    (h : m.validateIoSegments = .ok ()) :
    m.outputStart.toNat ≤ ramStart ∧
      m.untrustedAdviceStart.toNat + m.maxUntrustedAdviceSize.toNat ≤ ramStart ∧
      m.maxUntrustedAdviceSize.toNat % 8 = 0 := by
  obtain ⟨last, hc, hle⟩ := validateIoSegments_end h
  have hb := (chainSegments_bounds _ hc).2
  have ho := hb m.outputStart.toNat m.outputEnd.toNat m.maxOutputSize.toNat (by simp)
  have hu := hb m.untrustedAdviceStart.toNat m.untrustedAdviceEnd.toNat
    m.maxUntrustedAdviceSize.toNat (List.mem_append_left _ (by
      unfold Verifier.Transcript.MemoryLayout.adviceSegments
      dsimp only
      split <;> simp))
  omega

/-! ### The initial RAM above the RAM start -/

/-- **No input word lies at or above the RAM start's word.** Let `floor` be the RAM word of
`RAM_START_ADDRESS`. The input segment ends by the output start, which is at or below the RAM
start. So every input word at index `k ≥ floor` is zero.
`common/src/jolt_device.rs::validate_io_segments`,
`crates/binary-jolt-verifier/src/statement.rs::CheckedInputs::check_finish` -/
theorem inputWord_eq_zero (frame : Frame) {floor k : ℕ}
    (hfloor : frame.memoryLayout.remapped ramStart = .ok floor) (hk : floor ≤ k) :
    frame.inputWord k = 0 := by
  obtain ⟨-, hin, -, -, -⟩ := Verifier.PublicIo.of_facts frame.ioOf
  obtain ⟨-, hf⟩ := Verifier.Transcript.MemoryLayout.remapped_ok hfloor
  obtain ⟨hos, -, -⟩ := ioSegments_below_ramStart (validateIoSegments_of_publicIo frame.ioOf)
  unfold Spec.Full.Epoch1.Frame.inputWord
  split_ifs with inside
  · exfalso
    by_cases hi : frame.inputs.size = 0
    · unfold wordCount at inside
      rw [hi] at inside
      omega
    · have := (hin hi).2
      omega
  · rfl

/-- **No advice word lies at or above the RAM start's word.** Let the advice region start at the
remapped untrusted advice start and have the layout's untrusted capacity, as the instance says.
That segment ends by the RAM start, and the advice bytes fill at most the capacity. So every
advice word at index `k ≥ floor` is zero.
`common/src/jolt_device.rs::validate_io_segments`,
`crates/binary-jolt-verifier/src/advice/mod.rs::AdviceRegion::new` -/
theorem adviceWord_eq_zero {m : BinaryJoltQed.Verifier.Transcript.MemoryLayout}
    (valid : m.validateIoSegments = .ok ())
    {advice : AdviceShape} (bytes : AdviceBytes (some advice)) {floor k : ℕ}
    (start : m.remapped m.untrustedAdviceStart.toNat = .ok advice.startWord.toNat)
    (capacity : advice.capacityBytes = m.maxUntrustedAdviceSize)
    (hfloor : m.remapped ramStart = .ok floor) (hk : floor ≤ k) :
    adviceWord advice bytes k = 0 := by
  obtain ⟨-, hu, h8⟩ := ioSegments_below_ramStart valid
  obtain ⟨hls, hs⟩ := Verifier.Transcript.MemoryLayout.remapped_ok start
  obtain ⟨-, hf⟩ := Verifier.Transcript.MemoryLayout.remapped_ok hfloor
  have hcap : advice.capacityBytes.toNat = m.maxUntrustedAdviceSize.toNat := by rw [capacity]
  have hlen := advice.within
  unfold adviceWord
  split_ifs with hstart
  · show BitVec.ofNat 64 (∑ b : Fin 8,
      (adviceByte advice bytes (8 * (k - advice.startWord.toNat) + b.val)).toNat * 256 ^ b.val) = 0
    have hz : ∀ b : Fin 8,
        adviceByte advice bytes (8 * (k - advice.startWord.toNat) + b.val) = 0 := by
      intro b
      unfold adviceByte
      split_ifs with hlt
      · exfalso
        omega
      · rfl
    have hsum : (∑ b : Fin 8,
        (adviceByte advice bytes (8 * (k - advice.startWord.toNat) + b.val)).toNat *
          256 ^ b.val) = 0 :=
      Finset.sum_eq_zero fun b _ => by
        rw [hz b]
        simp
    rw [hsum]
    rfl
  · rfl

/-- **At or above the RAM start's word, the initial word is the image word.** The run's initial
RAM word `k` is `image k` XOR the advice word XOR the input word. When `k` is at or above the
word of `RAM_START_ADDRESS`, the input and advice words are zero.

Why the premises are there: `hfloor` names the RAM start's word, which admission computes.
`hadvice` places the advice region as `Instance.adviceMatches` does.
`crates/binary-jolt-verifier/src/stages/memory/value/val_evaluation.rs::RamValEvaluation::with_advice_eval` -/
theorem initialRam_memoryOf (frame : Frame) {advice : Option AdviceShape}
    (bytes : AdviceBytes advice) (image : ℕ → BitVec 64) {floor : ℕ}
    (hfloor : frame.memoryLayout.remapped ramStart = .ok floor)
    (hadvice : ∀ a, advice = some a →
      frame.memoryLayout.remapped frame.memoryLayout.untrustedAdviceStart.toNat =
        .ok a.startWord.toNat ∧ a.capacityBytes = frame.memoryLayout.maxUntrustedAdviceSize)
    (k : Fin (2 ^ frame.logKRam)) (hk : floor ≤ k.val) :
    frame.initialRam (memoryOf advice image bytes) k = image k.val := by
  unfold Spec.Full.Epoch1.Frame.initialRam
  rw [inputWord_eq_zero frame hfloor hk]
  cases advice with
  | none => simp [memoryOf]
  | some a =>
    obtain ⟨hs, hc⟩ := hadvice a rfl
    simp [memoryOf, adviceWord_eq_zero (validateIoSegments_of_publicIo frame.ioOf) bytes hs hc
      hfloor hk]

end BinaryJoltQed.Piop.Composition.Full.Program
