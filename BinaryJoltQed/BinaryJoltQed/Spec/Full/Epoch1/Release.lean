import BinaryJoltQed.Spec.Full.Epoch1.Admission

/-!
# Release admission of an epoch-1 registration

The release policy admits a registration row only inside the soundness certificate. The
certificate lists, for each configuration mask, hash suite, program mode and route, the domains
whose rows the security analysis covers. A domain bounds the six size masks, four statement caps,
one record bound per record partition and two M bounds. A row is covered when its backend is WHIR,
its parameter set is the registered set 5, and some domain of its key contains it.

Release admission is narrower than header admission. `Shape.ReleaseAdmitted` adds release
admission of the registration to `Shape.HeaderAdmitted`, so every release-admitted shape is
header admitted.

The certificate table below is a transcription of the generated Rust table, written by a script
that compresses each arm. Lean does not check the transcription against Rust.

## Main definitions

* `RecordBound`, `CertifiedDomain`: the bounds of one certificate domain.
* `recordBounds`, `mBounds`: the bounds that a registration offers.
* `CertifiedDomain.contains`: a domain contains a registration.
* `certificateArms`, `certifiedDomains`: the certificate table.
* `covered`, `releaseAdmitted`: Rust's release admission of a registration.
* `Shape.ReleaseAdmitted`: header admission and release admission.

## Main results

* `releaseAdmitted_valid`, `releaseAdmitted_registeredSet`: release admission implies validity
  and the registered WHIR set.
* `Shape.ReleaseAdmitted.headerAdmitted`, `Shape.ReleaseAdmitted.admitted`: release admission
  implies header admission.
-/

namespace BinaryJoltQed.Spec.Full.Epoch1

open Bytecode

/-! ### Domains of the certificate -/

/-- One record bound: the largest capacity and record exponent, whether absence is allowed, and
the bit width of the largest capacity within the trace.
`crates/binary-jolt-verifier/src/admission/descriptor/soundness.rs::RecordBound` -/
structure RecordBound where
  /-- The largest capacity. -/
  capacity : ℕ
  /-- The largest record exponent. -/
  exponent : ℕ
  /-- The type may be absent. -/
  absent : Bool
  /-- The bit width of the capacity, capped by the largest trace. -/
  tiles : ℕ
  deriving DecidableEq, Repr

/-- The certificate's bound `bound` covers the offered bound: each number is at most the
certificate's, and absence needs a certificate bound that allows it.
`crates/binary-jolt-verifier/src/admission/descriptor/soundness.rs::RecordBound::covers` -/
def RecordBound.covers (bound offered : RecordBound) : Bool :=
  offered.capacity ≤ bound.capacity && offered.exponent ≤ bound.exponent &&
    (!offered.absent || bound.absent) && offered.tiles ≤ bound.tiles

/-- One domain of the certificate: size masks, statement caps, the record bounds in descriptor
order and the two M bounds.
`crates/binary-jolt-verifier/src/admission/descriptor/soundness.rs::Domain` -/
structure CertifiedDomain where
  /-- The largest size masks. -/
  sizes : Full.SizeMasks
  /-- The largest statement caps. -/
  caps : Full.StatementCaps
  /-- One bound per record partition, in descriptor order. -/
  records : List RecordBound
  /-- The bound on the shared M ranks. -/
  mShared : ℕ
  /-- The bound on the wide M records. -/
  mWide : ℕ
  deriving DecidableEq, Repr

/-! ### The bounds a registration offers -/

/-- The largest trace of a registration, `2^⌊log₂ traceBits⌋` cycles, and one for an empty mask.
`descriptor/soundness.rs::DescriptorFields::max_cycles` -/
def maxCycles (r : Full.Epoch1.Registration) : ℕ :=
  2 ^ Nat.log2 r.sizes.traceBits

/-- The record bounds of a registration: one per record partition of each domain key, in
descriptor order. The two Keccak partitions repeat the Keccak domain's bound.
`descriptor/soundness.rs::DescriptorFields::bounds` -/
def recordBounds (r : Full.Epoch1.Registration) : List RecordBound :=
  (Full.Epoch1.domainKeys r.configuration).flatMap fun key =>
    let domain := r.domain key
    key.recordTypes.map fun _ =>
      { capacity := domain.maxRealRecords
        exponent := domain.keyLogRowsMax
        absent := domain.allowAbsent
        tiles := Full.bitWidth (min domain.maxRealRecords (maxCycles r)) }

/-- The M bounds of a registration, `(0, 0)` without M. The first is the sum of the M capacities
within the trace, rounded up to a power of two. The second is the sum of the capacities of the
wide M classes within the trace. A class is wide when its advice width exceeds the narrowest
width, 32 bits.
`descriptor/soundness.rs::DescriptorFields::m_bounds` -/
def mBounds (r : Full.Epoch1.Registration) : ℕ × ℕ :=
  if !r.configuration.m then (0, 0)
  else
    let keys := Full.Epoch1.domainKeys r.configuration
    let total := (keys.map fun key => match key with
      | .m _ => (r.domain key).maxRealRecords
      | _ => 0).sum
    let wide := (keys.map fun key => match key with
      | .m opcode => if 32 < Full.mAdviceWidth opcode then (r.domain key).maxRealRecords else 0
      | _ => 0).sum
    (2 ^ Full.clog2 (min total (maxCycles r)), min wide (maxCycles r))

/-- The mask `mask` sets no bit outside `allowed`. Rust writes `mask & !allowed == 0` on 64-bit
words. -/
def maskSubset (mask allowed : ℕ) : Bool :=
  mask &&& allowed == mask

/-- The domain contains the registration: each size mask is a subset of the domain's, each cap is
at most the domain's, the record bounds pair up and are covered, and the M bounds are within the
domain's.
`crates/binary-jolt-verifier/src/admission/descriptor/soundness.rs::Domain::contains`,
`crates/binary-jolt-verifier/src/admission/descriptor/soundness.rs::Domain::covers_records` -/
def CertifiedDomain.contains (domain : CertifiedDomain) (r : Full.Epoch1.Registration) : Bool :=
  let sizes := r.sizes
  let caps := r.statementCaps
  let offered := recordBounds r
  maskSubset sizes.traceBits domain.sizes.traceBits &&
    maskSubset sizes.ramBits domain.sizes.ramBits &&
    maskSubset sizes.bytecodeBits domain.sizes.bytecodeBits &&
    maskSubset sizes.imageBits domain.sizes.imageBits &&
    maskSubset sizes.staticRowBits domain.sizes.staticRowBits &&
    maskSubset sizes.committedRowBits domain.sizes.committedRowBits &&
    caps.chunkCountMax ≤ domain.caps.chunkCountMax &&
    caps.snapshotBitsMax ≤ domain.caps.snapshotBitsMax &&
    caps.adviceBytesMax ≤ domain.caps.adviceBytesMax &&
    caps.publicIoWordsMax ≤ domain.caps.publicIoWordsMax &&
    domain.records.length == offered.length &&
    (domain.records.zip offered).all (fun pair => pair.1.covers pair.2) &&
    (mBounds r).1 ≤ domain.mShared && (mBounds r).2 ≤ domain.mWide

/-! ### The certificate table -/

/-- The size masks of every domain except one Node domain: traces and program tables from
`2^1` to `2^28`, RAM from `2^5` to `2^31` words, images from `2^2` to `2^26`, static rows from
`2^2` to `2^29` and committed rows from `2^1` to `2^32`. -/
def standardSizes : Full.SizeMasks :=
  { traceBits := 536870910, ramBits := 4294967264, bytecodeBits := 536870910,
    imageBits := 134217724, staticRowBits := 1073741820, committedRowBits := 8589934590 }

/-- The statement caps of every domain except one Node domain. -/
def standardCaps : Full.StatementCaps :=
  { snapshotBitsMax := 31, chunkCountMax := 1048576, publicIoWordsMax := 4194304,
    adviceBytesMax := 33554432 }

/-- A domain with the standard sizes and caps, `count` record bounds of `2^28` records and the M
bounds `m`. -/
def standardDomain (count m : ℕ) : CertifiedDomain :=
  { sizes := standardSizes
    caps := standardCaps
    records := List.replicate count ⟨268435456, 28, true, 29⟩
    mShared := m
    mWide := m }

/-- The Node domain of the advised single route: traces up to `2^26`, one chunk and
`2^23` advice bytes, and 68 record bounds of `2^26` records. -/
def nodeDomain : CertifiedDomain :=
  { sizes :=
      { traceBits := 134217726, ramBits := 33554400, bytecodeBits := 33554430,
        imageBits := 8388604, staticRowBits := 67108860, committedRowBits := 268435454 }
    caps :=
      { snapshotBitsMax := 31, chunkCountMax := 1, publicIoWordsMax := 4194304,
        adviceBytesMax := 8388608 }
    records := List.replicate 68 ⟨67108864, 26, true, 27⟩
    mShared := 67108864
    mWide := 67108864 }

/-- A certificate key without its mask: the hash suite, the program mode and the route. Suite 1
is SHA3-256 and suite 2 Keccak-256. Mode 1 is public and mode 2 committed. -/
abbrev CertificateKey : Type := ℕ × ℕ × Full.Route

/-- The single-execution keys: both suites and both modes. -/
def singleKeys : List CertificateKey :=
  [(1, 1, .single), (1, 2, .single), (2, 1, .single), (2, 2, .single)]

/-- The keys of advised continuation chunks, committed under both suites. -/
def chunkKeys : List CertificateKey :=
  [(1, 2, .advisedChunks), (2, 2, .advisedChunks)]

/-- The keys of the Node route `AdvisedSingle`, committed under both suites. -/
def advisedSingleKeys : List CertificateKey :=
  [(1, 2, .advisedSingle), (2, 2, .advisedSingle)]

/-- The keys of one advised execution, committed under both suites. -/
def singleAdviceKeys : List CertificateKey :=
  [(1, 2, .singleAdvice), (2, 2, .singleAdvice)]

/-- The arms of the certificate: the masks, the keys and the domains. Every mask under every key
of an arm has the domains of the arm.
`crates/binary-jolt-verifier/src/admission/descriptor/soundness_generated.rs::domains` -/
def certificateArms : List (List ℕ × List CertificateKey × List CertifiedDomain) := [
  ([63], [(1, 2, .advisedSingle)], [nodeDomain, standardDomain 68 268435456]),
  ([63], singleKeys ++ chunkKeys ++ [(2, 2, .advisedSingle)], [standardDomain 68 268435456]),
  ([47], singleKeys ++ chunkKeys ++ advisedSingleKeys, [standardDomain 66 268435456]),
  ([55, 59], singleKeys ++ chunkKeys ++ advisedSingleKeys, [standardDomain 65 268435456]),
  ([39, 43], singleKeys ++ chunkKeys ++ advisedSingleKeys, [standardDomain 63 268435456]),
  ([51], singleKeys ++ chunkKeys ++ advisedSingleKeys, [standardDomain 62 268435456]),
  ([35], singleKeys ++ chunkKeys ++ advisedSingleKeys, [standardDomain 60 268435456]),
  ([31], singleKeys ++ chunkKeys ++ singleAdviceKeys, [standardDomain 58 268435456]),
  ([15], singleKeys ++ chunkKeys ++ singleAdviceKeys, [standardDomain 56 268435456]),
  ([62], singleKeys ++ chunkKeys ++ advisedSingleKeys, [standardDomain 55 0]),
  ([23, 27], singleKeys ++ chunkKeys ++ singleAdviceKeys, [standardDomain 55 268435456]),
  ([46], singleKeys ++ chunkKeys ++ advisedSingleKeys, [standardDomain 53 0]),
  ([7, 11], singleKeys ++ chunkKeys ++ singleAdviceKeys, [standardDomain 53 268435456]),
  ([54, 58], singleKeys ++ chunkKeys ++ advisedSingleKeys, [standardDomain 52 0]),
  ([19], singleKeys ++ chunkKeys ++ singleAdviceKeys, [standardDomain 52 268435456]),
  ([38, 42], singleKeys ++ chunkKeys ++ advisedSingleKeys, [standardDomain 50 0]),
  ([3], singleKeys ++ chunkKeys ++ singleAdviceKeys, [standardDomain 50 268435456]),
  ([50], singleKeys ++ chunkKeys ++ advisedSingleKeys, [standardDomain 49 0]),
  ([34], singleKeys ++ chunkKeys ++ advisedSingleKeys, [standardDomain 47 0]),
  ([30], singleKeys ++ chunkKeys ++ singleAdviceKeys, [standardDomain 45 0]),
  ([14], singleKeys ++ chunkKeys ++ singleAdviceKeys, [standardDomain 43 0]),
  ([22, 26], singleKeys ++ chunkKeys ++ singleAdviceKeys, [standardDomain 42 0]),
  ([6, 10], singleKeys ++ chunkKeys ++ singleAdviceKeys, [standardDomain 40 0]),
  ([18], singleKeys ++ chunkKeys ++ singleAdviceKeys, [standardDomain 39 0]),
  ([2], singleKeys ++ chunkKeys ++ singleAdviceKeys, [standardDomain 37 0]),
  ([61], singleKeys ++ advisedSingleKeys, [standardDomain 31 268435456]),
  ([45], singleKeys ++ advisedSingleKeys, [standardDomain 29 268435456]),
  ([53, 57], singleKeys ++ advisedSingleKeys, [standardDomain 28 268435456]),
  ([37, 41], singleKeys ++ advisedSingleKeys, [standardDomain 26 268435456]),
  ([49], singleKeys ++ advisedSingleKeys, [standardDomain 25 268435456]),
  ([33], singleKeys ++ advisedSingleKeys, [standardDomain 23 268435456]),
  ([29], singleKeys ++ singleAdviceKeys, [standardDomain 21 268435456]),
  ([13], singleKeys ++ singleAdviceKeys, [standardDomain 19 268435456]),
  ([60], singleKeys ++ advisedSingleKeys, [standardDomain 18 0]),
  ([21, 25], singleKeys ++ singleAdviceKeys, [standardDomain 18 268435456]),
  ([44], singleKeys ++ advisedSingleKeys, [standardDomain 16 0]),
  ([5, 9], singleKeys ++ singleAdviceKeys, [standardDomain 16 268435456]),
  ([52, 56], singleKeys ++ advisedSingleKeys, [standardDomain 15 0]),
  ([17], singleKeys ++ singleAdviceKeys, [standardDomain 15 268435456]),
  ([36, 40], singleKeys ++ advisedSingleKeys, [standardDomain 13 0]),
  ([1], singleKeys ++ singleAdviceKeys, [standardDomain 13 268435456]),
  ([48], singleKeys ++ advisedSingleKeys, [standardDomain 12 0]),
  ([32], singleKeys ++ advisedSingleKeys, [standardDomain 10 0]),
  ([28], singleKeys ++ singleAdviceKeys, [standardDomain 8 0]),
  ([12], singleKeys ++ singleAdviceKeys, [standardDomain 6 0]),
  ([20, 24], singleKeys ++ singleAdviceKeys, [standardDomain 5 0]),
  ([4, 8], singleKeys ++ singleAdviceKeys, [standardDomain 3 0]),
  ([16], singleKeys ++ singleAdviceKeys, [standardDomain 2 0]),
  ([0], singleKeys ++ singleAdviceKeys, [standardDomain 0 0])

]

/-- The domains of a key, empty outside the certificate.
`crates/binary-jolt-verifier/src/admission/descriptor/soundness_generated.rs::domains` -/
def certifiedDomains (mask : ℕ) (key : CertificateKey) : List CertifiedDomain :=
  ((certificateArms.find? fun arm => decide (mask ∈ arm.1 ∧ key ∈ arm.2.1)).map
    (·.2.2)).getD []

-- keep: the table has the 448 keys of the Rust table, and every one of the 64 masks has keys.
example : (certificateArms.map fun arm => arm.1.length * arm.2.1.length).sum = 448 ∧
    (List.range 64).all (fun mask => certificateArms.any fun arm => decide (mask ∈ arm.1)) =
      true := by
  decide +kernel

/-! ### Release admission -/

/-- `PLACEMENT_RULE_VERSION`, the placement rule of epoch 1.
`crates/binary-jolt-arith/src/family/planner.rs::PLACEMENT_RULE_VERSION` -/
def placementRuleVersion : ℕ := 1

/-- The placement rule version the certificate was generated for.
`soundness_generated.rs::SOUNDNESS_CERTIFICATE` -/
def certificatePlacementRuleVersion : ℕ := 1

/-- The suite number of a hash suite: 1 for SHA3-256, 2 for Keccak-256. -/
def suiteCode : Full.HashSuite → ℕ
  | .sha3_256 => 1
  | .keccak256 => 2

/-- The program-mode number of a descriptor: 1 for public, 2 for committed. -/
def modeCode : Full.ProgramMode → ℕ
  | .publicProgram => 1
  | .committed => 2

/-- The certificate covers the registration on `route`. The backend is WHIR, the parameter set is
the registered set 5, the certificate is for this placement rule, and some domain of the key
contains the registration.
`crates/binary-jolt-verifier/src/admission/descriptor/soundness.rs::Certificate::covers` -/
def covered (r : Full.Epoch1.Registration) (route : Full.Route) : Bool :=
  r.commitmentBackend == 1 && r.parameterSet == Full.registeredSet &&
    certificatePlacementRuleVersion == placementRuleVersion &&
    (certifiedDomains r.configuration.mask
      (suiteCode r.hashSuite, modeCode r.programMode, route)).any (·.contains r)

/-- The release policy admits the registration: it passes the parameter checks, it has a route,
and the certificate covers it on that route. An advised chunked row also needs a certified
continuation profile, which this model omits because it has no continuations.

Read `releaseAdmitted r`.

`descriptor/policy.rs::DescriptorPolicy::admit_row` -/
def releaseAdmitted (r : Full.Epoch1.Registration) : Bool :=
  r.valid &&
    match r.route with
    | some route => covered r route
    | none => false

/-- A shape passes header admission, and its registration passes release admission. Read
`s.ReleaseAdmitted mirrors`. -/
structure Shape.ReleaseAdmitted (mirrors : Full.Epoch1.Mirrors) (s : Shape) : Prop where
  /-- The shape passes header admission. -/
  header : s.HeaderAdmitted mirrors
  /-- The registration passes release admission. -/
  release : releaseAdmitted s.registration = true

/-! ### Release admission implies header admission -/

/-- A release-admitted registration is valid. -/
theorem releaseAdmitted_valid {r : Full.Epoch1.Registration} (h : releaseAdmitted r = true) :
    r.Valid := by
  simp only [releaseAdmitted, Bool.and_eq_true] at h
  exact h.1

/-- A release-admitted registration has the WHIR backend and the registered parameter set. -/
theorem releaseAdmitted_registeredSet {r : Full.Epoch1.Registration}
    (h : releaseAdmitted r = true) :
    r.commitmentBackend = 1 ∧ r.parameterSet = Full.registeredSet := by
  simp only [releaseAdmitted, Bool.and_eq_true] at h
  obtain ⟨-, h⟩ := h
  split at h
  · simp only [covered, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨h.1.1.1, h.1.1.2⟩
  · simp at h

/-- A release-admitted shape passes header admission. -/
theorem Shape.ReleaseAdmitted.headerAdmitted {mirrors : Full.Epoch1.Mirrors} {s : Shape}
    (h : s.ReleaseAdmitted mirrors) : s.HeaderAdmitted mirrors :=
  h.header

/-- A release-admitted shape passes the checks on its own data. -/
theorem Shape.ReleaseAdmitted.admitted {mirrors : Full.Epoch1.Mirrors} {s : Shape}
    (h : s.ReleaseAdmitted mirrors) : s.Admitted :=
  h.header.toIndexCompatible

-- keep: the epoch-1 Node row is release admitted.
example : releaseAdmitted Full.Epoch1.nodeFields = true := by
  decide +kernel

end BinaryJoltQed.Spec.Full.Epoch1
