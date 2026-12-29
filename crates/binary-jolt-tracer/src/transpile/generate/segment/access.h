typedef struct {
    uint64_t rows, ports, straddles, tape_words, highest_word, record_start;
    int64_t nonzero_delta[65];
} Census;
typedef struct { uint64_t word; size_t tape_index; } Undo;
typedef struct { uint64_t cycle, post_start, post_count; } PortRecord;
typedef struct { uint64_t address; const uint64_t *words; size_t len; } PortInput;
typedef struct { PortInput input[3]; size_t writer; uint64_t post[25]; } SegmentPort;

typedef struct { const uint8_t *bytes; uint64_t start, len, end; } SegmentIoRegion;
typedef struct { uint64_t keccak[4], bigint; } CallCounts;
typedef struct SegmentLog {
    uint64_t ram_words, ram_span, obs_min_idx, obs_span_idx;
    uint64_t store_lo, store_words, store_span;
    const uint64_t *tape_start;
    uint64_t store_bias, store_word_bias, ram_word_bias;
    uint64_t *counts;
    uint64_t *tape;
    Undo *undo;
    Census *census;
    CallCounts *calls;
    PortRecord *ports;
    uint64_t *post, *dirty_pages, *dirty_bits;
    uint64_t post_origin;
    const uint64_t *post_start;
    int (*port)(void*,void*,uint64_t,size_t,const uint64_t*,SegmentPort*,uint64_t**);
    void *scratch;
    uint64_t data_store_lo, data_store_hi;
    SegmentIoRegion io_regions[3];
} SegmentLog;

_Static_assert(sizeof(Census)==568 && sizeof(SegmentIoRegion)==32 &&
               sizeof(SegmentLog)==304 && sizeof(SegmentPort)==280 &&
               sizeof(Undo)==16 && sizeof(PortRecord)==24, "native segment ABI");

static inline void segment_count(SegmentLog *log, unsigned domain) {
    if (domain != NO_DOMAIN) ++log->counts[domain];
}

static inline unsigned segment_word_width(uint64_t word) {
#if defined(__LZCNT__)
    return 64U - (unsigned)__builtin_ia32_lzcnt_u64(word);
#else
    return word ? 64U - (unsigned)__builtin_clzll(word) : 0U;
#endif
}

static inline void segment_word(BaseLog *base, uint64_t address, uint64_t before,
                                uint64_t after, int store) {
    SegmentLog *log = base->segment;
    const uint64_t word = (address - base->lowest) >> 3;
    Census *census = log->census;
    if (word > census->highest_word) census->highest_word = word;
    if (store) {
        *log->undo++ = (Undo){word, (uint64_t)(log->tape - log->tape_start)};
        if (__builtin_expect((before == 0) != (after == 0), 0)) {
            census->nonzero_delta[segment_word_width(word)] += (after != 0) ? 1 : -1;
        }
    }
    *log->tape++ = before;
}

#if defined(__clang__) && defined(__x86_64__) && __has_attribute(preserve_most)
#define SEGMENT_COLD_CALL __attribute__((visibility("hidden"), cold, noinline, preserve_most))
#define SEGMENT_PRESERVE_CALL __attribute__((visibility("hidden"), noinline, preserve_most))
#else
#define SEGMENT_COLD_CALL __attribute__((visibility("hidden"), cold, noinline))
#define SEGMENT_PRESERVE_CALL __attribute__((visibility("hidden"), noinline))
#endif

#if defined(__clang__) && __has_attribute(minsize)
#define SEGMENT_STEP_FN static __attribute__((cold, noinline, minsize))
#else
#define SEGMENT_STEP_FN static __attribute__((cold, noinline))
#endif

#if defined(__clang__) && __has_attribute(musttail)
#define JOLT_MUSTTAIL 1
#define JOLT_TAIL_CALL(fn, s, rem, out, ctx, mem) \
    __attribute__((musttail)) return (fn)((s), (rem), (out), (ctx), (mem))
#else
#define JOLT_MUSTTAIL 0
#endif

SEGMENT_PRESERVE_CALL
int jolt_segment_access_cold(BaseMemory*,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t*);
SEGMENT_COLD_CALL
void jolt_segment_observe_cold(BaseLog*,uint64_t);
SEGMENT_PRESERVE_CALL
void jolt_segment_nz_cold(SegmentLog*,uint64_t,uint64_t);

static inline __attribute__((always_inline))
uint64_t segment_extract_load(uint64_t pre, unsigned shift, unsigned width, int is_signed) {
    if (width == 8) return pre;
    const uint64_t shifted = pre >> shift;
    if (width == 4) {
        return is_signed ? (uint64_t)(int64_t)(int32_t)shifted : (uint64_t)(uint32_t)shifted;
    }
    if (width == 2) {
        return is_signed ? (uint64_t)(int64_t)(int16_t)shifted : (uint64_t)(uint16_t)shifted;
    }
    return is_signed ? (uint64_t)(int64_t)(int8_t)shifted : (uint64_t)(uint8_t)shifted;
}

#define SEGMENT_LOAD(W, SIGNED, SITE, A, IMM, PC, META, ROW_OFF) do { \
    const uint64_t _ea = (A) + (IMM); \
    const uint64_t _off = _ea - BASE_RAM_START; \
    uint64_t _idx; \
    int _miss; \
    if ((W) == 8) { \
        _idx = (_off >> 3) | (_off << 61); \
        _miss = (_idx >= segment->ram_words); \
    } else { \
        const int _bad = ((W) == 1) ? 0 \
            : BASE_MISALIGNED ? ((_ea & 7) > (8 - (W))) \
            : ((_ea & ((W) - 1)) != 0); \
        _idx = _off >> 3; \
        _miss = (_off >= segment->ram_span || _bad); \
    } \
    if (__builtin_expect(_miss, 0)) { \
        segment->tape = tape; \
        const int _rc = jolt_segment_access_cold( \
            &base_mem, (SITE), (A), UINT64_C(0), (IMM), (base->source_row - rem) + (ROW_OFF), (META), &m.loaded); \
        ram = node->ram; \
        tape = segment->tape; \
        if (__builtin_expect(_rc != 0, 0)) { rem -= (ROW_OFF); ip = (PC); RETURN(BASE_ACCESS_ERROR); } \
    } else { \
        if (__builtin_expect(_idx - segment->obs_min_idx > segment->obs_span_idx, 0)) { \
            jolt_segment_observe_cold(base, _idx); \
        } \
        const uint64_t _pre = ram[_idx]; \
        *tape++ = _pre; \
        m.loaded = segment_extract_load(_pre, (unsigned)(_off & 7) * 8, (W), (SIGNED)); \
        if ((unsigned)(META) != NO_DOMAIN) { \
            ++segment->counts[(unsigned)(META)]; \
        } \
    } \
} while (0)

#define SEGMENT_STORE(W, SITE, A, B, IMM, PC, META, ROW_OFF) do { \
    const uint64_t _ea = (A) + (IMM); \
    uint64_t _idx, _word; \
    int _miss; \
    if ((W) == 8) { \
        const uint64_t _soff = _ea - segment->store_lo; \
        const uint64_t _sidx = (_soff >> 3) | (_soff << 61); \
        _miss = (_sidx >= segment->store_words); \
        _idx = _sidx + segment->store_bias; \
        _word = _sidx + segment->store_word_bias; \
    } else { \
        const int _bad = ((W) == 1) ? 0 \
            : BASE_MISALIGNED ? ((_ea & 7) > (8 - (W))) \
            : ((_ea & ((W) - 1)) != 0); \
        _miss = (_ea - segment->store_lo >= segment->store_span || _bad); \
        _idx = (_ea - BASE_RAM_START) >> 3; \
        _word = _idx + segment->ram_word_bias; \
    } \
    if (__builtin_expect(_miss, 0)) { \
        segment->tape = tape; \
        segment->undo = undo; \
        const int _rc = jolt_segment_access_cold( \
            &base_mem, (SITE), (A), (B), (IMM), (base->source_row - rem) + (ROW_OFF), (META), &m.loaded); \
        ram = node->ram; \
        tape = segment->tape; \
        undo = segment->undo; \
        if (__builtin_expect(_rc != 0, 0)) { rem -= (ROW_OFF); ip = (PC); RETURN(BASE_ACCESS_ERROR); } \
    } else { \
        if (__builtin_expect(_idx - segment->obs_min_idx > segment->obs_span_idx, 0)) { \
            jolt_segment_observe_cold(base, _idx); \
        } \
        uint64_t *const _slot = ram + _idx; \
        const uint64_t _pre = *_slot; \
        uint64_t _post; \
        if ((W) == 8) { \
            _post = (B); \
        } else { \
            const unsigned _shift = (unsigned)(_ea & 7) * 8; \
            const uint64_t _mask = UINT64_MAX >> (64 - (W) * 8); \
            _post = (_pre & ~(_mask << _shift)) | (((B) & _mask) << _shift); \
        } \
        *_slot = _post; \
        const size_t _tidx = (size_t)(tape - segment->tape_start); \
        *tape++ = _pre; \
        *undo++ = (Undo){_word, _tidx}; \
        if (__builtin_expect((_pre == 0) != (_post == 0), 0)) { \
            jolt_segment_nz_cold(segment, _word, _post); \
        } \
        if ((unsigned)(META) != NO_DOMAIN) { \
            ++segment->counts[(unsigned)(META)]; \
        } \
    } \
} while (0)

__attribute__((visibility("hidden")))
int jolt_segment_port(BaseMemory*,uint64_t,uint64_t,const uint64_t*,unsigned);

static inline uint64_t segment_io_load_word(const SegmentIoRegion *r, uint64_t address) {
    const uint64_t off = address - r->start;
    if (__builtin_expect(r->len >= 8 && off <= r->len - 8, 1)) {
        uint64_t word;
        __builtin_memcpy(&word, r->bytes + off, sizeof(word));
#if __BYTE_ORDER__ == __ORDER_BIG_ENDIAN__
        word = __builtin_bswap64(word);
#endif
        return word;
    }
    if (off >= r->len) return 0;
    uint64_t word = 0;
    const uint64_t avail = r->len - off;
#if __BYTE_ORDER__ == __ORDER_BIG_ENDIAN__
    for (uint64_t i = 0; i < avail; ++i) word |= (uint64_t)r->bytes[off + i] << (i * 8);
#else
    __builtin_memcpy(&word, r->bytes + off, avail);
#endif
    return word;
}

static inline const uint64_t *segment_port_write_words(BaseLog *base, uint64_t address,
                                                       size_t words) {
    if (address & 7) return NULL;
    NodeLog *node = &base->common;
    if ((address >= node->store_floor && address <= node->ram_end &&
         8 * words <= node->ram_end - address) ||
        (address >= base->segment->data_store_lo && address <= base->segment->data_store_hi &&
         8 * words <= base->segment->data_store_hi - address)) {
        return node->ram + ((address - BASE_RAM_START) >> 3);
    }
    return NULL;
}

static inline const uint64_t *segment_port_read_words(BaseLog *base, uint64_t address,
                                                      size_t words, uint64_t *io_buf,
                                                      size_t *io_used) {
    if (address & 7) return NULL;
    NodeLog *node = &base->common;
    if (__builtin_expect(address >= BASE_RAM_START && address <= node->ram_end &&
                             8 * words <= node->ram_end - address, 1)) {
        return node->ram + ((address - BASE_RAM_START) >> 3);
    }
    SegmentLog *seg = base->segment;
    for (unsigned r = 0; r < 3; ++r) {
        const SegmentIoRegion *reg = &seg->io_regions[r];
        if (address >= reg->start && address <= reg->end && 8 * words <= reg->end - address) {
            if (*io_used + words > 25) return NULL;
            uint64_t *dst = io_buf + *io_used;
            *io_used += words;
            for (size_t i = 0; i < words; ++i) {
                dst[i] = segment_io_load_word(reg, address + 8 * i);
            }
            return dst;
        }
    }
    return NULL;
}
