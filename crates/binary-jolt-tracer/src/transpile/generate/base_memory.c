int jolt_base_access(BaseMemory *mem, uint64_t site, uint64_t a, uint64_t b,
                     uint64_t imm, uint64_t row, uint64_t metadata, uint64_t *loaded) {
    return jolt_base_access_inline(mem, site, a, b, imm, row, metadata, loaded);
}

#ifdef JOLT_SEGMENT
SEGMENT_PRESERVE_CALL
int jolt_segment_access_cold(BaseMemory *mem, uint64_t site, uint64_t a, uint64_t b,
                             uint64_t imm, uint64_t row, uint64_t metadata, uint64_t *loaded) {
    return jolt_base_access_inline(mem, site, a, b, imm, row, metadata, loaded);
}

SEGMENT_COLD_CALL
void jolt_segment_observe_cold(BaseLog *base, uint64_t idx) {
    NodeLog *node = &base->common;
    const uint64_t addr = BASE_RAM_START + (idx << 3);
    if (addr < node->min_address) node->min_address = addr;
    if (addr > node->max_address) node->max_address = addr;
    if (node->min_address >= BASE_RAM_START) {
        base->segment->obs_min_idx = (node->min_address - BASE_RAM_START) >> 3;
        base->segment->obs_span_idx = (node->max_address - node->min_address) >> 3;
    } else {
        base->segment->obs_min_idx = 0;
        base->segment->obs_span_idx = (node->max_address - BASE_RAM_START) >> 3;
    }
}

SEGMENT_PRESERVE_CALL
void jolt_segment_nz_cold(SegmentLog *segment, uint64_t word, uint64_t after) {
    segment->census->nonzero_delta[segment_word_width(word)] += (after != 0) ? 1 : -1;
}
#endif

static inline int finish_straddle(BaseLog *base, const Mem *m, int store, uint64_t ea,
                                  uint64_t row, uint64_t metadata) {
#ifdef JOLT_SEGMENT
    (void)row;
    segment_word(base, m->address, m->pre, m->post, store);
    segment_word(base, m->address + 8, m->second_pre, m->second_post, store);
    ++base->segment->census->straddles;
    segment_count(base->segment, straddle_domains[metadata >> 32][ea & 7]);
    return 0;
#else
    (void)metadata;
    *base->next_second++ = (SecondWord){base->source_row + row, m->second_pre, 0};
    *base->next_straddle++ = (CutStraddle){.address = ea, .second_post = m->second_post};
    return finish_access(base, m, store, 0);
#endif
}

int jolt_base_access_straddle(BaseMemory *mem, uint64_t site, uint64_t a, uint64_t b,
                             uint64_t ea, uint64_t row, uint64_t metadata, uint64_t *loaded) {
    // The inline caller admits the first word and guarantees a nonzero shift.
    BaseLog *base = mem->log;
    NodeLog *node = &base->common;
    const unsigned width = 1U << ((site >> 32) & 3);
    const int store = (site >> 35) & 1;
    const unsigned shift = (ea & 7) * 8;
    const unsigned rest = 64 - shift;
    if (node->ram_end - ea < width) {
        return jolt_base_access_slow(mem, site, a, b, ea, row, metadata, loaded);
    }

    uint64_t *words = node->ram + (ea - BASE_RAM_START) / 8;
    Mem m;
    m.address = ea & ~UINT64_C(7);
    m.pre = words[0];
    m.second_pre = words[1];
    const uint64_t mask = UINT64_MAX >> (64 - width * 8);
    if (store) {
        const uint64_t value = b & mask;
        m.post = (m.pre & ~(mask << shift)) | (value << shift);
        m.second_post = (m.second_pre & ~(mask >> rest)) | (value >> rest);
        words[0] = m.post;
        words[1] = m.second_post;
    } else {
        m.post = m.pre;
        m.second_post = m.second_pre;
        *loaded = load_value(site, (m.pre >> shift) | (m.second_pre << rest), mask, width);
    }
    observe_ram(node, m.address, m.address + 8);
    return finish_straddle(base, &m, store, ea, row, metadata);
}

int jolt_base_access_slow(BaseMemory *mem, uint64_t site, uint64_t a, uint64_t b,
                          uint64_t ea, uint64_t row, uint64_t metadata, uint64_t *loaded) {
    BaseLog *base = mem->log;
    NodeLog *node = &base->common;
    const unsigned width = 1U << ((site >> 32) & 3);
    const int store = (site >> 35) & 1;
    const unsigned lane = ea & 7;
    const uint64_t address = ea & ~UINT64_C(7);
#ifdef JOLT_SEGMENT
    if (BASE_MISALIGNED || !(ea & (width - 1))) {
        SegmentLog *seg = base->segment;
        const uint64_t mask = UINT64_MAX >> (64 - width * 8);
        const unsigned shift = lane * 8;
        if (store) {
            if (ea >= seg->data_store_lo && ea < seg->data_store_hi) {
                if (lane <= 8 - width) {
                    uint64_t *word = node->ram + ((ea - BASE_RAM_START) >> 3);
                    Mem m;
                    m.address = address;
                    m.pre = *word;
                    m.post = (m.pre & ~(mask << shift)) | ((b & mask) << shift);
                    *word = m.post;
                    observe_ram(node, address, address);
                    return finish_access(base, &m, 1, metadata);
                }
                if (seg->data_store_hi - ea >= width) {
                    const unsigned rest = 64 - shift;
                    uint64_t *words = node->ram + ((ea - BASE_RAM_START) >> 3);
                    const uint64_t value = b & mask;
                    Mem m;
                    m.address = address;
                    m.pre = words[0];
                    m.second_pre = words[1];
                    m.post = (m.pre & ~(mask << shift)) | (value << shift);
                    m.second_post = (m.second_pre & ~(mask >> rest)) | (value >> rest);
                    words[0] = m.post;
                    words[1] = m.second_post;
                    observe_ram(node, address, address + 8);
                    return finish_straddle(base, &m, 1, ea, row, metadata);
                }
            }
        } else {
            for (unsigned r = 0; r < 3; ++r) {
                const SegmentIoRegion *reg = &seg->io_regions[r];
                if (ea >= reg->start && ea < reg->end) {
                    if (lane <= 8 - width) {
                        const uint64_t word = segment_io_load_word(reg, address);
                        *loaded = load_value(site, word >> shift, mask, width);
                        const Mem io = {.address = address, .pre = word, .post = word};
                        observe_ram(node, address, address);
                        return finish_access(base, &io, 0, metadata);
                    }
                    if (reg->end - ea >= width) {
                        const uint64_t w0 = segment_io_load_word(reg, address);
                        const uint64_t w1 = segment_io_load_word(reg, address + 8);
                        *loaded = load_value(site, (w0 >> shift) | (w1 << (64 - shift)), mask, width);
                        const Mem io = {
                            .address = address, .pre = w0, .post = w0,
                            .second_pre = w1, .second_post = w1,
                        };
                        observe_ram(node, address, address + 8);
                        return finish_straddle(base, &io, 0, ea, row, metadata);
                    }
                    break;
                }
            }
        }
    }
#else
    const uint64_t advice_offset = address - base->advice.start;
    if (!store && (BASE_MISALIGNED || !(ea & (width - 1))) && lane <= 8 - width &&
        base->advice.len >= 8 && advice_offset <= base->advice.len - 8) {
        uint64_t word;
        __builtin_memcpy(&word, base->advice.bytes + advice_offset, sizeof(word));
#if __BYTE_ORDER__ == __ORDER_BIG_ENDIAN__
        word = __builtin_bswap64(word);
#endif
        const uint64_t mask = UINT64_MAX >> (64 - width * 8);
        *loaded = load_value(site, word >> (lane * 8), mask, width);
        const Mem advice = {.address = address, .pre = word, .post = word};
        observe_ram(node, address, address);
        return finish_access(base, &advice, 0, metadata);
    }
#endif
    Mem m = {0};
    if (mem->callback(mem->ctx, (uint32_t)site, a, b, &m)) return 1;
    node->ram = m.ram;
    *loaded = m.loaded;
    if (lane > 8 - width) {
        return finish_straddle(base, &m, store, ea, row, metadata);
    } else {
        return finish_access(base, &m, store, metadata);
    }
}
