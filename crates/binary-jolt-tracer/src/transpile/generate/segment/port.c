SEGMENT_COLD_CALL
int jolt_segment_port_slow(BaseMemory *mem, uint64_t pc, uint64_t row,
                                  const uint64_t *bases, PortInput inputs[3],
                                  size_t *writer, uint64_t *post_out) {
    BaseLog *base = mem->log;
    SegmentLog *log = base->segment;
    SegmentPort sp = {0};
    if (log->port(mem->ctx, log->scratch, pc, row, bases, &sp, &base->common.ram)) {
        return 1;
    }
    inputs[0] = sp.input[0];
    inputs[1] = sp.input[1];
    inputs[2] = sp.input[2];
    *writer = sp.writer;
    const size_t count = sp.input[sp.writer].len;
    __builtin_memcpy(post_out, sp.post, count * sizeof(uint64_t));
    return 0;
}

int jolt_segment_port(BaseMemory *mem, uint64_t pc, uint64_t row,
                      const uint64_t *bases, unsigned call) {
    BaseLog *base = mem->log;
    SegmentLog *log = base->segment;
    PortInput inputs[3] = {{0}, {0}, {0}};
    size_t writer = 0;
    uint64_t io_buf[25];
    uint64_t *const post_out = log->post;
    const int fast = segment_fast_port(base, bases, call, inputs, &writer, post_out, io_buf);
    if (__builtin_expect(!fast, 0)) {
        if (jolt_segment_port_slow(mem, pc, row, bases, inputs, &writer, post_out)) {
            return 1;
        }
    }
    Census *census = log->census;
    const uint64_t lowest = base->lowest;
    for (size_t index = 0; index < 3; ++index) {
        const PortInput input = inputs[index];
        if (!input.len) continue;
        observe_ram(&base->common, input.address, input.address + 8 * (input.len - 1));
        const uint64_t first_word = (input.address - lowest) >> 3;
        const uint64_t last_word = first_word + input.len - 1;
        if (last_word > census->highest_word) census->highest_word = last_word;
        if (index != writer) {
            __builtin_memcpy(log->tape, input.words, input.len * sizeof(uint64_t));
            log->tape += input.len;
            continue;
        }
        uint64_t *tape = log->tape;
        Undo *undo = log->undo;
        const size_t tape_idx = (size_t)(tape - log->tape_start);
        const uint64_t *pre = input.words;
        const unsigned first_width = first_word ? 64 - __builtin_clzll(first_word) : 0;
        const unsigned last_width = last_word ? 64 - __builtin_clzll(last_word) : 0;
        if (__builtin_expect(first_width == last_width, 1)) {
            int64_t delta = 0;
            for (size_t lane = 0; lane < input.len; ++lane) {
                const uint64_t before = pre[lane];
                const uint64_t after = post_out[lane];
                undo[lane] = (Undo){first_word + lane, tape_idx + lane};
                tape[lane] = before;
                delta += (int64_t)(after != 0) - (int64_t)(before != 0);
            }
            if (delta) census->nonzero_delta[first_width] += delta;
        } else {
            for (size_t lane = 0; lane < input.len; ++lane) {
                const uint64_t word = first_word + lane;
                const uint64_t before = pre[lane];
                const uint64_t after = post_out[lane];
                undo[lane] = (Undo){word, tape_idx + lane};
                tape[lane] = before;
                if (__builtin_expect((before == 0) != (after == 0), 0)) {
                    const unsigned width = word ? 64 - __builtin_clzll(word) : 0;
                    census->nonzero_delta[width] += (after != 0) ? 1 : -1;
                }
            }
        }
        log->tape = tape + input.len;
        log->undo = undo + input.len;
    }
    if (__builtin_expect(fast, 1)) {
        const PortInput output = inputs[writer];
        __builtin_memcpy(base->common.ram + ((output.address - BASE_RAM_START) >> 3),
                         post_out, output.len * sizeof(uint64_t));
    }
    const uint64_t count = inputs[writer].len;
    *log->ports++ = (PortRecord){row, log->post_origin + (uint64_t)(post_out - log->post_start), count};
    log->post = post_out + count;
    ++census->ports;
    return 0;
}
