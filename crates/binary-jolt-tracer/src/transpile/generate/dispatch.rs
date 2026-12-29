use std::fmt::Write;

use super::{literal, REGION_PARAMETERS, SHARD_LINKAGE, TEXT_ALIGN_MASK};

#[expect(clippy::unwrap_used, reason = "writing into a String cannot fail")]
pub(super) fn write_base_dispatch(output: &mut String, ids: &[u64], shift: u32, segment: bool) {
    writeln!(output, "typedef int (*Region)({REGION_PARAMETERS});").unwrap();
    match ids {
        [first, .., last] if last - first < 2 * ids.len() as u64 => {
            let width = last - first + 1;
            writeln!(output, "static Region const regions[{width}]={{").unwrap();
            for id in ids {
                writeln!(output, "[{}]=jolt_region_{id},", id - first).unwrap();
            }
            writeln!(
                output,
                "}};\nstatic Region find_region(uint64_t id){{\n\
                 uint64_t offset=id-{};\n\
                 return offset<{width}?regions[offset]:NULL;\n}}",
                literal(*first)
            )
            .unwrap();
        }
        [] => output.push_str("static Region find_region(uint64_t id){(void)id;return NULL;}\n"),
        _ => {
            output.push_str("static const struct { uint64_t id; Region run; } regions[]={\n");
            for id in ids {
                writeln!(output, "{{{},jolt_region_{id}}},", literal(*id)).unwrap();
            }
            output.push_str(
                "};\nstatic Region find_region(uint64_t id){\n\
                 size_t lo=0,hi=sizeof(regions)/sizeof(regions[0]);\n\
                 while(lo<hi){\n\
                 size_t mid=lo+(hi-lo)/2;\n\
                 if(id==regions[mid].id)return regions[mid].run;\n\
                 if(id<regions[mid].id)hi=mid;else lo=mid+1;\n}\n\
                 return NULL;\n}\n",
            );
        }
    }
    if segment {
        writeln!(
            output,
            "{SHARD_LINKAGE}int jolt_segment_dispatch({REGION_PARAMETERS}){{\n\
             Region run=find_region(s->pc>>{shift});\n\
             if(__builtin_expect(!run,0)){{\n\
             s->count=budget;return budget==0&&!(s->pc&{TEXT_ALIGN_MASK})?1:2;\n}}\n\
             #if JOLT_MUSTTAIL\n\
             JOLT_TAIL_CALL(run,s,budget,out,ctx,memory);\n\
             #else\n\
             return run(s,budget,out,ctx,memory);\n\
             #endif\n}}\n\
             int jolt_execute({REGION_PARAMETERS}){{\n\
             BaseLog *const base=(BaseLog*)(void*)out;\n\
             NodeLog *const node=&base->common;\n\
             SegmentLog *const seg=base->segment;\n\
             const Undo *const undo_start=seg->undo;\n\
             const uint64_t start_row=base->source_row;\n\
             base->source_row=start_row+budget;\n\
             uint64_t rem=budget;\n\
             int status;\n\
             for(;;){{\n\
             status=jolt_segment_dispatch(s,rem,out,ctx,memory);\n\
             rem=s->count;\n\
             if(status!=5)break;\n}}\n\
             const uint64_t count=budget-rem;\n\
             base->source_row=start_row+count;\n\
             const Undo *const undo_end=seg->undo;\n\
             if(undo_start<undo_end){{\n\
             uint64_t *const bits=seg->dirty_bits;\n\
             uint64_t *pages=seg->dirty_pages;\n\
             const Undo *u=undo_start;\n\
             for(;(size_t)(undo_end-u)>=4;u+=4){{\n\
             const uint64_t p0=u[0].word>>SCOUT_PAGE_WORD_SHIFT;\n\
             const uint64_t p1=u[1].word>>SCOUT_PAGE_WORD_SHIFT;\n\
             const uint64_t p2=u[2].word>>SCOUT_PAGE_WORD_SHIFT;\n\
             const uint64_t p3=u[3].word>>SCOUT_PAGE_WORD_SHIFT;\n\
             const uint64_t hit=(bits[p0>>6]>>(p0&63))&(bits[p1>>6]>>(p1&63))\n\
             &(bits[p2>>6]>>(p2&63))&(bits[p3>>6]>>(p3&63));\n\
             if(__builtin_expect(!(hit&1),0)){{\n\
             for(int k=0;k<4;++k){{\n\
             const uint64_t page=u[k].word>>SCOUT_PAGE_WORD_SHIFT;\n\
             const uint64_t mask=UINT64_C(1)<<(page&63);\n\
             uint64_t *const slot=bits+(page>>6);\n\
             if(!(*slot&mask)){{*slot|=mask;*pages++=page;}}\n}}\n}}\n}}\n\
             for(;u<undo_end;++u){{\n\
             const uint64_t page=u->word>>SCOUT_PAGE_WORD_SHIFT;\n\
             const uint64_t mask=UINT64_C(1)<<(page&63);\n\
             uint64_t *const slot=bits+(page>>6);\n\
             if(__builtin_expect(!(*slot&mask),0)){{*slot|=mask;*pages++=page;}}\n}}\n\
             seg->dirty_pages=pages;\n}}\n\
             if(node->max_address!=0&&node->max_address>=base->lowest){{\n\
             const uint64_t hi_word=(node->max_address-base->lowest)>>3;\n\
             if(hi_word>seg->census->highest_word)seg->census->highest_word=hi_word;\n}}\n\
             s->count=count;return status;\n}}"
        )
        .unwrap();
    } else {
        writeln!(
            output,
            "int jolt_execute({REGION_PARAMETERS}){{\n\
             uint64_t count=0;\n\
             for(;;){{\n\
             Region run=find_region(s->pc>>{shift});\n\
             if(!run){{s->count=count;return count>=budget?1:2;}}\n\
             int status=run(s,count<budget?budget-count:0,out,ctx,memory);\n\
             count+=s->count;\n\
             if(status!=5){{s->count=count;return status;}}\n}}\n}}"
        )
        .unwrap();
    }
}
