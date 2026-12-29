#pragma once

// A graph node borrows the replay owner's packet. The writer records the
// generation, operation and index before releasing each dependent node.
enum class ResidentOp : unsigned { Statistics, Columns, Roots, Round, Compile, Project, Normalize, PrepareStatistics, QueryColumns };

struct ResidentBlock {
  BJC_BATCH unsigned rank() const { return forest_rank(); }
  BJC_BATCH unsigned size() const { return forest_size(); }
  BJC_BATCH void sync() const { forest_sync(); }
};

#include "statistics.cuh"

struct ResidentNode {
  bjc_bitz::Arithmetic* front;
  uint64_t generation, index;
  ResidentOp op;
  bjc_bitz::FqTiles statistics;
  StatisticsSource source;
  BatchCursor* cursor;
  ForestBank* banks;
  const ForestLease* leases;
  unsigned lease_count;
  bool accepted;
  F128* output;
  unsigned capacity;
  BatchReplies replies;
  BatchReceipt receipts[2];
  bjc_bitz::Compiled* compiled;
  bjc_projection::Args projection;
  uint64_t descriptor_words, scratch_fields;
  unsigned split_table;

  BJC_BATCH bool attach(unsigned i, unsigned columns) {
    if (!leases || i >= lease_count) return false;
    if (!forest_rank()) accepted = banks[i].attach(leases[i],columns);
    forest_sync();
    const bool ok = accepted;
    forest_sync();
    return ok;
  }

  BJC_BATCH bool admit(unsigned* fault, unsigned requested) const {
    if (*fault) return false;
    if (front && front->input.fault == fault && unsigned(op) == requested && leases &&
        lease_count + 1 == 2*front->input.shape.levels) return true;
    bjc_records::latch(fault,unsigned(bjc_bitz::Status::Order));
    return false;
  }

  BJC_BATCH unsigned complete(unsigned result) {
    if (result || op != ResidentOp::Columns) return result;
    return unsigned(front->advance(front->pending_rows,
        reinterpret_cast<const bjc::PrimeWord*>(front->pending),front->column_packet.columns));
  }

  BJC_BATCH unsigned validate() const {
    using bjc_bitz::Status;
    if (!forest_block() || !front || !banks) return unsigned(Status::BadPlan);
    if (generation != front->input.expected.generation) return unsigned(Status::Stale);
    return unsigned(front->input.check());
  }

  BJC_BATCH unsigned issue_project() {
    if (index != front->completed) return unsigned(bjc_bitz::Status::Order);
    return unsigned(front->split(projection,descriptor_words,scratch_fields,split_table));
  }

  BJC_BATCH unsigned finish_project() {
    return unsigned(front->reduced(projection.replies(),projection.jobs));
  }

  template<ResidentOp Op>
  __device__ __forceinline__ unsigned run_op() {
    using bjc_bitz::Status;
    ResidentBlock block;
    if (const auto status = validate()) return status;
    if constexpr (Op == ResidentOp::Columns) {
      if (index != front->level || index >= front->input.shape.levels)
        return unsigned(Status::Order);
      if (leases && !attach(2*index,front->dimensions-front->pending_rows))
        return unsigned(Status::BadPlan);
      return unsigned(front->run_partials(front->subset_packet,front->column_packet,
                                           banks[2*index].initial,block));
    } else {
      return unsigned(Status::BadPlan);
    }
  }

  template<ResidentOp Op>
  __device__ __forceinline__ unsigned run_forest_op() {
    using bjc_bitz::Status;
    if (!cursor || cursor->generation != generation || !batch_matches(*cursor,*front))
      return unsigned(BatchStatus::Stale);
    auto& b = *cursor;
    if constexpr (Op == ResidentOp::Roots) {
      if (!output || capacity < b.forests || b.stage != BatchStage::Fresh || b.native_roots)
        return unsigned(BatchStatus::Geometry);
      for (unsigned i = 0; i < b.forests; ++i) {
        if (!attach(i,b.shapes[i].columns)) return unsigned(BatchStatus::Geometry);
        const auto status = banks[i].start(b,*front,i,output+i);
        if (status != BatchStatus::Ok) return unsigned(status);
      }
      const auto ready = front->check(bjc_bitz::Step::Forest);
      if (ready != Status::Ok) return unsigned(ready);
      if (!batch_matches(b,*front)) return unsigned(BatchStatus::Stale);
      forest_sync();
      if (!forest_rank()) {
        b.producer_status = batch_pack_roots(b,output);
        if (b.producer_status == BatchStatus::Ok) {
          b.front = front;
          b.replay = front->input.expected;
          for (unsigned i = 0; i < front->input.shape.levels; ++i)
            b.sources[i] = front->aux[i].data;
        }
      }
      forest_sync();
      return unsigned(b.producer_status);
    } else {
      if (b.front != front || !batch_live(b)) return unsigned(BatchStatus::Stale);
      if (!compiled || index != b.sequence) return unsigned(BatchStatus::Order);
      if constexpr (Op == ResidentOp::Compile)
        return unsigned(batch_start_splits(b,*front,output,capacity,receipts,*compiled));
      else if constexpr (Op == ResidentOp::Normalize)
        return unsigned(batch_bind_arithmetic(b,*front,*compiled,receipts));
      else
        return unsigned(Status::BadPlan);
    }
  }
};

#include "front_writer.cuh"
#include "completion.cuh"
