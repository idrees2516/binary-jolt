use std::{convert::Infallible, env, fs, path::PathBuf, process::Command, thread};

use rayon::iter::ParallelIterator;

use binary_jolt_arith::{
    family::capacity::RecordType, Addon, Configuration, Layout, PortBytecode, PortFixture,
};
use binary_jolt_isa::{
    decode_elf, BigintFlavour, DecodeMode, KeccakCall, PortCall, PortCounts, PortCycle,
    SourceTraceRow,
};
use binary_jolt_trace::preprocess_with_configuration;
use common::constants::RAM_START_ADDRESS;
use jolt_program::execution::ExecutionDimensions;
use jolt_riscv::JOLT_SUCCESS_WORD;

use tracer::emulator::elf_analyzer::test_elf::{build_elf64, StrtabOrder};

use super::AccessWidth;
use crate::segment::{RecordDomains, ScoutProducer, PAGE_WORDS};
use crate::{
    source_trace::MALFORM_PORT,
    transpile::{
        create_temp_dir,
        tests::{
            base_packets::{registers, scout_cuts, word_at},
            immediate, store, Fixture,
        },
        NativeBasePlan, NativeBaseProgram, NativeSegmentOptions, NativeSegmentProgram,
    },
    BinaryJoltProgram, SourceChunk, SourceChunkSink, SourceTracerBackend,
};

#[derive(Default)]
struct SourcePorts {
    rows: Vec<SourceTraceRow>,
    facts: Vec<PortCycle>,
    counts: PortCounts,
}

impl SourceChunkSink for SourcePorts {
    type Output = Self;
    type Error = Infallible;

    fn push(&mut self, _: SourceChunk) -> Result<(), Self::Error> {
        unreachable!()
    }

    fn push_with_ports(
        &mut self,
        chunk: SourceChunk,
        facts: Vec<PortCycle>,
        counts: PortCounts,
    ) -> Result<(), Self::Error> {
        self.rows.extend(chunk.rows);
        self.facts.extend(facts);
        self.counts = counts;
        Ok(())
    }

    fn finish(self, _: ExecutionDimensions) -> Result<Self::Output, Self::Error> {
        Ok(self)
    }
}

// keep: (d) packet boundaries and scout checkpoints agree with the source port ABI.
#[test]
fn port_call_native_packets() {
    let mut inputs = Fixture::new().inputs;
    inputs.memory_config.heap_size = 1 << 16;
    let page = RAM_START_ADDRESS + PAGE_WORDS * 8;
    let output = page - 8;
    let words = [
        (PAGE_WORDS as u32 * 8) | (10 << 7) | 0x17, // auipc x10, end of first page
        immediate(0x13, 0, 10, 10, -8),
        immediate(0x13, 0, 11, 10, 16),
        immediate(0x13, 0, 12, 10, 8),
        store(3, 10, 10, 0),
        KeccakCall::KeccakF.word(),
        BigintFlavour::from_index(0).unwrap().word(),
        KeccakCall::KeccakF.word(),
        JOLT_SUCCESS_WORD,
    ];
    let seam = words.len() - 3;
    let configuration = Configuration::RV64I
        .with(Addon::Xkeccak)
        .with(Addon::Xbigint);
    let fixture = PortFixture::new(configuration).unwrap();
    let mode = DecodeMode::Strict;
    let elf = build_elf64(&words, &[], StrtabOrder::GnuLd);
    let registered =
        preprocess_with_configuration(&elf, inputs.memory_config, mode, configuration).unwrap();
    inputs.memory_config = registered.memory_config;
    let program =
        BinaryJoltProgram::from_elf_bytes_with_profile(elf, configuration.source_profile());
    let image = decode_elf(program.elf_bytes(), &configuration.source_profile()).unwrap();
    let layout = Layout::new_with_configuration(
        registered.bytecode.log_K(),
        configuration.min_log_ram(),
        registered.bytecode.lowest_address(),
        configuration,
    )
    .unwrap();
    let bytecode = PortBytecode::preprocess(&image.instructions, &layout, fixture).unwrap();
    let plan = NativeBasePlan::Fixture(&bytecode);
    let source = SourceTracerBackend::default()
        .trace_ports_into(
            &program,
            inputs.clone(),
            fixture.decoder(),
            SourcePorts::default(),
        )
        .unwrap();
    let artifact = NativeBaseProgram::compile_binary(&program, mode, plan).unwrap();
    assert_eq!(
        artifact.key,
        NativeBaseProgram::binary_key(&program, mode, &registered.bytecode).unwrap()
    );
    let memory = inputs.memory_config;
    // SAFETY: the local compiler produced this artifact for the selected plan.
    let (native, _) =
        unsafe { NativeBaseProgram::preload(&program, mode, plan, memory, None, &artifact.bytes) }
            .unwrap();
    let mutations: [fn(&mut PortCycle); 3] = [
        |facts| {
            let _ = facts.ports[0].pre_words.pop();
        },
        |facts| facts.ports[0].xor_deltas.as_mut().unwrap().push(0),
        |facts| facts.call = PortCall::Keccak(KeccakCall::KeccakFXor),
    ];
    for mutation in mutations {
        let mut invalid = native.start_preloaded(inputs.clone(), seam + 4).unwrap();
        let _ = invalid.next_packet(seam - 1).unwrap().unwrap();
        MALFORM_PORT.set(Some(mutation));
        assert!(invalid.next_packet(1).is_err());
        assert!(MALFORM_PORT.take().is_none());
        assert_eq!(invalid.execution.dimensions.trace_length, seam - 1);
        let destination = &mut invalid.execution.cpu.ram;
        for (lane, &expected) in source.trace.facts[0].ports[0].pre_words.iter().enumerate() {
            let (_, old) =
                destination.load_observed(output + 8 * lane as u64, AccessWidth::Doubleword);
            assert_eq!(old.value, expected);
        }
    }
    let bases = [output, output + 16, page];
    let mut capture = native.start_preloaded(inputs.clone(), seam + 4).unwrap();
    let (_, [prefix, terminal], scout) = scout_cuts(
        &program,
        mode,
        &registered.bytecode,
        inputs,
        [seam, source.dimensions.trace_length],
    );

    assert_eq!(prefix.port_cursor, 1);
    assert_eq!(terminal.port_cursor as usize, source.trace.facts.len());
    let [first, last] = std::array::from_fn(|_| capture.next_packet(seam).unwrap().unwrap());
    assert_eq!(first.end(), last.start());
    assert!(last.reached_guest_end());
    assert_eq!(last.end().source_row, source.dimensions.trace_length);

    let mut counts = PortCounts::default();
    for (packet, expected, cut) in [
        (&first, &source.trace.facts[..1], &prefix),
        (&last, &source.trace.facts[1..], &terminal),
    ] {
        let end = packet.end();
        let boundary = cut.checkpoint;
        assert_eq!(end.pc, source.trace.rows[end.source_row - 1].next_pc());
        assert_eq!(boundary.pc, end.pc);
        assert_eq!(boundary.row as usize, end.source_row);
        assert_eq!(registers(&boundary), end.registers);
        assert_eq!(&end.registers[10..13], &bases);
        assert_eq!(packet.port_calls(), expected);
        let packet_counts = packet.port_counts().unwrap();
        counts.rows += packet_counts.rows;
        counts.words += packet_counts.words;
        counts.writes += packet_counts.writes;
        for address in [output, page] {
            let port = &expected.last().unwrap().ports[0];
            let lane = ((address - output) / 8) as usize;
            let new_word = port.pre_words[lane] ^ port.xor_deltas.as_ref().unwrap()[lane];
            assert_eq!(
                word_at(cut, registered.bytecode.lowest_address(), address),
                new_word
            );
        }
    }
    assert_eq!(counts, source.trace.counts);
    let result = capture.finish().unwrap();
    assert_eq!(result.dimensions, source.dimensions);
    assert_eq!(result.final_memory, source.final_memory);
    assert_eq!(scout.device(), &source.device);
    // The scout also observes the zero-row halt after the final packet.
    assert_eq!(
        scout.dimensions(),
        ExecutionDimensions {
            ends_in_halt: last.reached_guest_end(),
            ..source.dimensions
        }
    );
    let lowest = registered.bytecode.lowest_address();
    let io_end = source.device.memory_layout.io_end;
    let bytes: Vec<_> = terminal
        .ram
        .nonzero_words()
        .flat_map(|(word, value)| {
            value
                .to_le_bytes()
                .into_iter()
                .enumerate()
                .filter_map(move |(i, byte)| {
                    let address = lowest + 8 * word + i as u64;
                    (address >= io_end && byte != 0).then_some((address, byte))
                })
        })
        .collect();
    assert_eq!(bytes, source.final_memory.unwrap().bytes);
}

// keep: (b) a selected cut after a registered port call replays to the live checkpoint.
#[test]
fn registered_port_call_checkpoint_replays_the_captured_record() {
    let mut inputs = Fixture::new().inputs;
    inputs.memory_config.heap_size = 1 << 16;
    let output = RAM_START_ADDRESS + PAGE_WORDS * 8 - 8;
    let words = [
        (PAGE_WORDS as u32 * 8) | (10 << 7) | 0x17, // auipc x10, end of first page
        immediate(0x13, 0, 10, 10, -8),
        store(3, 10, 10, 0),
        KeccakCall::KeccakF.word(),
        immediate(0x13, 0, 13, 0, 5),
        JOLT_SUCCESS_WORD,
    ];
    let call_row = 3;
    let configuration = Configuration::RV64I.with(Addon::Xkeccak);
    let mode = DecodeMode::Strict;
    let elf = build_elf64(&words, &[], StrtabOrder::GnuLd);
    let registered =
        preprocess_with_configuration(&elf, inputs.memory_config, mode, configuration).unwrap();
    inputs.memory_config = registered.memory_config;
    let program =
        BinaryJoltProgram::from_elf_bytes_with_profile(elf, configuration.source_profile());
    let native = NativeBaseProgram::compile(&program, mode, &registered.bytecode, None).unwrap();
    let rows = words.len();

    let mut whole = native
        .start_capture(&program, inputs.clone(), rows)
        .unwrap();
    let packet = whole.next_packet(rows).unwrap().unwrap();
    assert_eq!(packet.port_calls().len(), 1);
    assert_eq!(packet.port_calls()[0].cycle, call_row);
    assert_eq!(packet.port_calls()[0].ports[0].first_address, output);
    let mut found = None;
    native
        .visit_cut_facts(&packet, |_, cursor| {
            if let Some(cursor) = cursor.filter(|cursor| cursor.source_row == call_row + 1) {
                found = Some(cursor);
            }
            Ok(())
        })
        .unwrap();
    let reconstructed = native.cut_checkpoint(&packet, found.unwrap()).unwrap();

    let mut split = native.start_capture(&program, inputs, rows).unwrap();
    let prefix = split.next_packet(call_row + 1).unwrap().unwrap();
    assert_eq!(prefix.end().source_row, call_row + 1);
    assert_eq!(reconstructed, split.checkpoint().unwrap());
    assert_eq!(reconstructed.registers[10], output);
}

// keep: (e) prebuilt scout dir loads without a compiler, matches interpreter, and fails closed on tampering or mismatch
#[test]
fn native_segment_invmod_and_prebuilt_dir_match_interpreter() {
    const DIR_ENV: &str = "BINARY_JOLT_TEST_PREBUILT_SCOUT_DIR";
    let mut inputs = Fixture::new().inputs;
    inputs.memory_config.heap_size = 1 << 16;
    let inv = BigintFlavour::from_slot(0, true).unwrap();
    let mul = BigintFlavour::from_slot(0, false).unwrap();
    let words = [
        (PAGE_WORDS as u32 * 8) | (10 << 7) | 0x17, // auipc x10, page
        immediate(0x13, 0, 11, 10, 64),             // x11 = b
        immediate(0x13, 0, 12, 10, 128),            // x12 = out
        immediate(0x13, 0, 5, 0, 7),
        store(3, 10, 5, 0),
        inv.word(),
        mul.word(),
        JOLT_SUCCESS_WORD,
    ];
    let configuration = Configuration::RV64I.with(Addon::Xbigint);
    let mode = DecodeMode::Strict;
    let elf = build_elf64(&words, &[], StrtabOrder::GnuLd);
    let registered =
        preprocess_with_configuration(&elf, inputs.memory_config, mode, configuration).unwrap();
    inputs.memory_config = registered.memory_config;
    let program =
        BinaryJoltProgram::from_elf_bytes_with_profile(elf, configuration.source_profile());
    let domains = RecordDomains::new(Vec::new(), [0; RecordType::STRADDLE_CLASSES], 1).unwrap();

    let Ok(prebuilt_dir) = env::var(DIR_ENV) else {
        let root = create_temp_dir(&env::temp_dir(), "prebuilt-scout").unwrap();
        let scout_dir = root.0.join("scout");
        let artifact = NativeSegmentProgram::build_prebuilt_dir(
            &scout_dir,
            &program,
            mode,
            &registered.bytecode,
            None,
            &domains,
            NativeSegmentOptions::default(),
        )
        .unwrap();
        assert!(artifact.manifest_path.is_file());
        assert!(artifact.object_path.is_file());
        assert!(artifact.object_bytes > 0);

        let test = thread::current();
        let status = Command::new(env::current_exe().unwrap())
            .args(["--exact", test.name().unwrap()])
            .env("PATH", "/nonexistent")
            .env(DIR_ENV, &scout_dir)
            .status()
            .unwrap();
        assert!(status.success());

        // Missing directory fails closed.
        let missing = root.0.join("missing");
        let err = NativeSegmentProgram::load_prebuilt_dir(
            &missing,
            &program,
            mode,
            &registered.bytecode,
            None,
            &domains,
            NativeSegmentOptions::default(),
        )
        .err()
        .unwrap();
        assert!(err.to_string().contains("missing or unreadable"), "{err}");

        // Domain mismatch fails closed.
        let other_domains =
            RecordDomains::new(Vec::new(), [0; RecordType::STRADDLE_CLASSES], 2).unwrap();
        let err = NativeSegmentProgram::load_prebuilt_dir(
            &scout_dir,
            &program,
            mode,
            &registered.bytecode,
            None,
            &other_domains,
            NativeSegmentOptions::default(),
        )
        .err()
        .unwrap();
        assert!(err.to_string().contains("capture digest mismatch"), "{err}");

        // Tampered object fails closed even if already loaded in process.
        let mut bytes = fs::read(&artifact.object_path).unwrap();
        bytes[0] ^= 0xff;
        fs::write(&artifact.object_path, &bytes).unwrap();
        let err = NativeSegmentProgram::load_prebuilt_dir(
            &scout_dir,
            &program,
            mode,
            &registered.bytecode,
            None,
            &domains,
            NativeSegmentOptions::default(),
        )
        .err()
        .unwrap();
        assert!(err.to_string().contains("SHA-256 mismatch"), "{err}");
        return;
    };

    let scout_dir = PathBuf::from(prebuilt_dir);
    let native = NativeSegmentProgram::load_prebuilt_dir(
        &scout_dir,
        &program,
        mode,
        &registered.bytecode,
        None,
        &domains,
        NativeSegmentOptions::default(),
    )
    .unwrap();
    assert!(native.timings().compile.is_zero());
    let mut native_scout = native.start(inputs.clone()).unwrap();
    assert_eq!(native_scout.producer(), ScoutProducer::Native);
    let mut interp_scout = SourceTracerBackend::for_bytecode(&registered.bytecode, mode)
        .start_interpreter_scout(&program, inputs, domains, Some(&registered.image))
        .unwrap();
    assert_eq!(interp_scout.producer(), ScoutProducer::Interpreter);
    let n_seg = native_scout.next_segment().unwrap().unwrap();
    let i_seg = interp_scout.next_segment().unwrap().unwrap();
    for scout in [&mut native_scout, &mut interp_scout] {
        assert!(scout.next_segment().unwrap().is_none());
        assert!(scout.dimensions().ends_in_halt && !scout.panicked());
        assert_eq!(registers(&scout.checkpoint())[5], 7);
        assert_eq!(scout.bigint_calls(), 2);
        assert_eq!(&scout.data().post_words[4..], &[1, 0, 0, 0]);
    }
    assert_eq!(n_seg.census.rows, i_seg.census.rows);
    assert_eq!(native_scout.checkpoint(), interp_scout.checkpoint());
    assert_eq!(native_scout.data().tape, interp_scout.data().tape);
    assert_eq!(
        native_scout.data().post_words,
        interp_scout.data().post_words
    );
    let words_len = 1 << 14;
    let mut zeroed = vec![0_u64; words_len];
    native_scout.copy_final_ram_into_zeroed(&mut zeroed);
    let expected: Vec<u64> = interp_scout.final_ram(words_len).collect();
    assert_eq!(zeroed, expected);
}

// keep: (e) prebuilt scout rejects writable or symlink paths, preserves dir mode, and binds cache to verified bytes
#[test]
fn prebuilt_dir_enforces_trust_and_verified_object_bytes() {
    use sha2::{Digest, Sha256};
    use std::{
        fmt::Write as _,
        fs::{DirBuilder, Permissions},
        os::unix::fs::{symlink, DirBuilderExt, MetadataExt, PermissionsExt},
        path::Path,
    };

    let mut inputs = Fixture::new().inputs;
    inputs.memory_config.heap_size = 1 << 16;
    let words = [immediate(0x13, 0, 5, 0, 7), JOLT_SUCCESS_WORD];
    let configuration = Configuration::RV64I;
    let mode = DecodeMode::Strict;
    let elf = build_elf64(&words, &[], StrtabOrder::GnuLd);
    let registered =
        preprocess_with_configuration(&elf, inputs.memory_config, mode, configuration).unwrap();
    let program =
        BinaryJoltProgram::from_elf_bytes_with_profile(elf, configuration.source_profile());
    let domains = RecordDomains::new(Vec::new(), [0; RecordType::STRADDLE_CLASSES], 1).unwrap();
    let opts = NativeSegmentOptions::default();

    let root = create_temp_dir(&env::temp_dir(), "prebuilt-trust").unwrap();
    let scout_dir = root.0.join("scout");
    DirBuilder::new().mode(0o700).create(&scout_dir).unwrap();
    let artifact = NativeSegmentProgram::build_prebuilt_dir(
        &scout_dir,
        &program,
        mode,
        &registered.bytecode,
        None,
        &domains,
        opts,
    )
    .unwrap();
    let dir_mode = fs::symlink_metadata(&scout_dir).unwrap().mode() & 0o777;
    assert_eq!(dir_mode, 0o700);

    let load = |dir: &Path| {
        NativeSegmentProgram::load_prebuilt_dir(
            dir,
            &program,
            mode,
            &registered.bytecode,
            None,
            &domains,
            opts,
        )
    };

    for (target, bad_mode, restore_mode) in [
        (&scout_dir, 0o775, 0o700),
        (&artifact.manifest_path, 0o664, 0o644),
        (&artifact.object_path, 0o775, 0o755),
    ] {
        fs::set_permissions(target, Permissions::from_mode(bad_mode)).unwrap();
        let err = load(&scout_dir).err().unwrap();
        fs::set_permissions(target, Permissions::from_mode(restore_mode)).unwrap();
        let msg = err.to_string();
        assert!(msg.contains("writable by group or others"), "{msg}");
    }

    let link_dir = root.0.join("scout-link");
    symlink(&scout_dir, &link_dir).unwrap();
    let err = load(&link_dir).err().unwrap();
    assert!(err.to_string().contains("not a real directory"), "{err}");

    assert!(load(&scout_dir).is_ok());

    let bad_dir = root.0.join("bad-object");
    DirBuilder::new().mode(0o700).create(&bad_dir).unwrap();
    let bad_bytes = b"not an elf shared object";
    let bad_obj = bad_dir.join(&artifact.manifest.object);
    fs::write(&bad_obj, bad_bytes).unwrap();
    fs::set_permissions(&bad_obj, Permissions::from_mode(0o644)).unwrap();
    let mut bad_sha256 = String::with_capacity(64);
    for byte in Sha256::digest(bad_bytes) {
        let _ = write!(bad_sha256, "{byte:02x}");
    }
    let bad_manifest_text = fs::read_to_string(&artifact.manifest_path)
        .unwrap()
        .replace(&artifact.manifest.object_sha256, &bad_sha256);
    let bad_manifest = bad_dir.join("manifest");
    fs::write(&bad_manifest, bad_manifest_text).unwrap();
    fs::set_permissions(&bad_manifest, Permissions::from_mode(0o644)).unwrap();

    let err = load(&bad_dir).err().unwrap();
    let msg = err.to_string();
    assert!(msg.contains("native library load failed"), "{msg}");
}
