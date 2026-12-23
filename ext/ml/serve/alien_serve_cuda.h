#ifndef ALIEN_SERVE_CUDA_H
#define ALIEN_SERVE_CUDA_H

#include <stdint.h>
#include <stddef.h>

#ifdef __cplusplus
extern "C" {
#endif

/* ============================================================================
 * AlienServe Direct CUDA Engine C-ABI (Zero-Copy In-Process Interface)
 * Called directly from compiled Pure-Alien (.aln) via extern-c FFI.
 * ============================================================================ */

#define AS_MAX_BATCH         256
#define AS_MAX_TOKENS       4096
#define AS_BLOCK_SIZE         16
#define AS_MAX_BLOCKS_PER_SEQ 2560  /* 40,960 max context / 16 */
#define AS_MAX_BLOCK_DELTAS   8192
#define AS_PIPELINE_SLOTS        2
#define AS_SPEC_MAX_K            8  /* Max draft tokens per in-graph speculative verify step */

/* Quantization modes */
#define AS_QUANT_BF16          0
#define AS_QUANT_AWQ_INT4      1
#define AS_QUANT_FP8_E4M3      2  /* Reserved in v1; rejected fail-closed */

/* Tensor-Parallel (AlienServe-Scale) ABI constants */
#define AS_TP_ABI_VERSION               1
#define AS_TP_MAX_RANKS                 8
#define AS_TP_MAX_FUSED_ROWS           64

/* TP transport modes */
#define AS_TP_TRANSPORT_AUTO            0
#define AS_TP_TRANSPORT_P2P             1
#define AS_TP_TRANSPORT_HOST            2
#define AS_TP_TRANSPORT_DMA             3

/* TP CUDA Graph capture modes */
#define AS_TP_GRAPH_NONE                0
#define AS_TP_GRAPH_FUSED_PER_RANK      1
#define AS_TP_GRAPH_MB2_PER_RANK        2
#define AS_TP_GRAPH_DMA_SINGLE_PER_RANK 3

/* Per-step executed collective schedule */
#define AS_TP_SCHED_NONE                0
#define AS_TP_SCHED_FUSED               1
#define AS_TP_SCHED_DMA_SINGLE          2
#define AS_TP_SCHED_DMA_MB2             3
#define AS_TP_SCHED_HOST_DMA            4

/* Model architectures */
#define AS_ARCH_LLAMA3         0
#define AS_ARCH_QWEN3          1

/* Model metadata returned to Pure-Alien control plane */
typedef struct {
    int32_t arch;               /* AS_ARCH_LLAMA3 or AS_ARCH_QWEN3 */
    int32_t quant_mode;         /* AS_QUANT_BF16 or AS_QUANT_AWQ_INT4 */
    int32_t hidden_size;        /* 4096 */
    int32_t intermediate_size;  /* 14336 (Llama3) or 12288 (Qwen3) */
    int32_t num_hidden_layers;  /* 32 (Llama3) or 36 (Qwen3) */
    int32_t num_attention_heads;/* 32 */
    int32_t num_kv_heads;       /* 8 */
    int32_t head_dim;           /* 128 */
    int32_t vocab_size;         /* 128256 (Llama3) or 151936 (Qwen3) */
    int32_t max_position_emb;   /* 131072 / 40960 */
    int32_t num_kv_blocks;      /* Total physical KV blocks allocated on GPU */
    int32_t kv_capacity_tokens; /* num_kv_blocks * AS_BLOCK_SIZE */
    int32_t has_qk_norm;        /* 1 for Qwen3, 0 for Llama3 */
    int32_t eos_ids[4];         /* Up to 4 EOS token IDs (-1 unused) */
    int32_t num_eos_ids;
    float   rms_norm_eps;
    float   rope_theta;
    int64_t weight_bytes;       /* GPU bytes used by model weights */
    int64_t kv_cache_bytes;     /* GPU bytes used by paged KV cache */
    int64_t scratch_bytes;      /* GPU bytes used by activations + workspaces */
    double  load_time_ms;       /* Time to mmap + upload + repack weights */
    double  graph_capture_ms;   /* Time to capture CUDA graphs */
} AsModelInfo;

/* Incremental GPU block-table update entry */
typedef struct {
    int32_t seq_slot;           /* Persistent request slot in [0, AS_MAX_BATCH) */
    int32_t logical_block;      /* Block index in [0, AS_MAX_BLOCKS_PER_SEQ) */
    int32_t physical_block;     /* Physical KV block ID in [0, num_kv_blocks) */
} AsBlockDelta;

/* Stream-ordered GPU FSM slot binding update (applied inside CUDA stream before forward pass) */
typedef struct {
    int16_t seq_slot;           /* Persistent request slot in [0, AS_MAX_BATCH) */
    int16_t schema_id;          /* Compiled schema id in [0, AS_FSM_MAX_SCHEMAS), or -1 to unbind */
    int32_t init_state;         /* Initial DFA state (>= 0, -1 DEAD, -2 DONE, or AS_FSM_INIT_START (-3) for schema start_state) */
} AsFsmBind;

/* Per-step execution descriptor (~179 KiB pinned-host struct, copied H2D async
 * into slot = step_id & 1; ~8 us on PCIe Gen4). All counts/indices validated before launch. */
typedef struct {
    int32_t slot;                       /* 0 or 1 (step_id & 1) */
    int32_t is_pure_decode;             /* 1 if all rows are single-token decode */
    int32_t num_tokens;                 /* Total tokens in this step (<= AS_MAX_TOKENS) */
    int32_t num_decode_rows;            /* Decode rows [0, num_decode_rows) */
    int32_t num_prefill_seqs;           /* Prefill sequences in this step */
    int32_t num_logits_rows;            /* Rows requiring LM head + sampling (<= AS_MAX_BATCH) */
    int32_t num_block_deltas;           /* Incremental block-table updates (<= AS_MAX_BLOCK_DELTAS) */
    int32_t max_kv_len;                 /* Max KV length across decode rows (for Split-K sizing) */
    int32_t num_fsm_binds;              /* Stream-ordered FSM slot bind/unbind updates (<= AS_MAX_BATCH) */
    int32_t fsm_active;                 /* 1 if any active sequence holds a GPU-resident FSM schema */
    int32_t spec_k;                     /* 0 = normal; 1..AS_SPEC_MAX_K = in-graph spec verify (K draft + 1 bonus) */
    int32_t spec_draft_tokens[AS_SPEC_MAX_K]; /* Proposed draft tokens d_0..d_{K-1} */
    float   spec_draft_probs[AS_SPEC_MAX_K];  /* Proposal q(d_j) in (0, 1] (1.0f for deterministic lookup) */

    /* Token-level inputs (for [0, num_tokens)) */
    int32_t token_ids[AS_MAX_TOKENS];       /* Input token IDs (ignored if prev_out_idx >= 0) */
    int32_t token_pos[AS_MAX_TOKENS];       /* Absolute position in sequence */
    int32_t token_seq_slot[AS_MAX_TOKENS];  /* Persistent seq_slot in [0, AS_MAX_BATCH) */
    int32_t token_prev_out[AS_MAX_TOKENS];  /* >= 0: read token from prev slot's d_sampled_tokens[idx] */

    /* Decode row metadata (for [0, num_decode_rows)) */
    int32_t decode_seq_slot[AS_MAX_BATCH];  /* Persistent seq_slot */
    int32_t decode_kv_len[AS_MAX_BATCH];    /* Total KV length INCLUDING current token */

    /* Prefill sequence metadata (for [0, num_prefill_seqs)) */
    int32_t prefill_seq_slot[AS_MAX_BATCH]; /* Persistent seq_slot */
    int32_t prefill_tok_off[AS_MAX_BATCH];  /* Start offset in [0, num_tokens) */
    int32_t prefill_tok_len[AS_MAX_BATCH];  /* Number of query tokens in this chunk */
    int32_t prefill_kv_len[AS_MAX_BATCH];   /* Total KV length INCLUDING this chunk */

    /* Logits & sampling metadata (for [0, num_logits_rows)) */
    int32_t logits_tok_idx[AS_MAX_BATCH];   /* Which token index in [0, num_tokens) feeds LM head */
    float   sample_temp[AS_MAX_BATCH];      /* 0.0 => greedy argmax */
    float   sample_top_p[AS_MAX_BATCH];     /* (0, 1] */
    int32_t sample_top_k[AS_MAX_BATCH];     /* <= 0 => disabled */
    uint64_t sample_seed[AS_MAX_BATCH];     /* Per-request RNG seed */
    int32_t sample_abs_pos[AS_MAX_BATCH];   /* Absolute position for deterministic Philox key */

    /* Incremental block-table updates */
    AsBlockDelta block_deltas[AS_MAX_BLOCK_DELTAS];

    /* Stream-ordered GPU FSM slot bindings */
    AsFsmBind fsm_binds[AS_MAX_BATCH];
} AsStepDesc;

/* Per-step output harvested asynchronously via ev_done[slot] */
typedef struct {
    int32_t num_outputs;
    int32_t sampled_tokens[AS_MAX_BATCH];
    int32_t spec_accepted_cnt;                  /* [1 .. K+1] when spec_k > 0 */
    int32_t spec_accepted_tokens[AS_SPEC_MAX_K + 1]; /* Exact lossless emitted tokens */
} AsStepResult;

/* Opaque engine handle */
typedef struct AsEngine AsEngine;

/* Lifecycle */
AsEngine* as_engine_create(
    const char* model_dir,
    float       gpu_mem_util,     /* e.g. 0.90 */
    int32_t     max_kv_blocks,    /* 0 = auto from gpu_mem_util */
    int32_t     enable_graphs,    /* must be 0: != 0 is rejected (NULL) until graph-capture certification */
    AsModelInfo* out_info
);
void as_engine_destroy(AsEngine* eng);

/* Pinned host descriptor access (for zero-copy fills from .aln / C) */
AsStepDesc*   as_engine_get_desc_buf(AsEngine* eng, int32_t slot);
AsStepResult* as_engine_get_result_buf(AsEngine* eng, int32_t slot);

/* Launch step asynchronously on stream_compute (returns 0 on success) */
int32_t as_engine_launch_step(AsEngine* eng, int32_t slot);

/* Wait for slot's ev_done and harvest sampled tokens into result buf */
int32_t as_engine_wait_step(AsEngine* eng, int32_t slot);

/* Non-blocking poll: returns 1 if slot complete, 0 if still running, <0 error */
int32_t as_engine_poll_step(AsEngine* eng, int32_t slot);

/* Gate A diagnostic: last waited step's FP32 logits row (-12: slot in flight again) */
int32_t as_engine_copy_logits_fp32(
    AsEngine* eng,
    int32_t   logit_row,
    float*    dst_host_fp32,
    int32_t   vocab_size
);

/* Gate A diagnostic: verify AWQ dequantization for one layer (returns max_abs_err or -1) */
float as_engine_verify_awq_dequant(
    AsEngine* eng,
    int32_t   layer_idx,
    const float* ref_fp32_q_weight,
    int32_t   rows,
    int32_t   cols
);

/* Gate A diagnostic: bit-for-bit equality check of all 3 fused split-K epilogues
 * (RMSNorm H=4096/8192 BF16/FP16, SwiGLU BF16/FP16, RoPE+KV scatter w/ and w/o QK-Norm).
 * Returns 0 on exact bit equality, non-zero error code otherwise. */
int32_t as_engine_verify_fused_epilogues(void);

/* Query current GPU memory used in bytes */
int64_t as_engine_gpu_mem_used(AsEngine* eng);

/* Flat-int64 FFI helpers for Pure-Alien (.aln) direct calls without C struct layout glue */
int64_t as_ffi_create(const char* model_dir, int64_t mem_util_milli, int64_t max_kv_blocks, int64_t enable_graphs);
void    as_ffi_destroy(int64_t handle);
int64_t as_ffi_get_info(int64_t handle, int64_t field_idx);
void    as_ffi_reset_step(int64_t handle, int64_t slot, int64_t is_pure_decode);
void    as_ffi_set_pure_decode(int64_t handle, int64_t slot, int64_t is_pure_decode);
int64_t as_ffi_unix_time_sec(void);
int64_t as_ffi_add_block_delta(int64_t handle, int64_t slot, int64_t seq_slot, int64_t logical_blk, int64_t phys_blk);
int64_t as_ffi_add_token(int64_t handle, int64_t slot, int64_t tok_id, int64_t pos, int64_t seq_slot, int64_t prev_out_idx);
int64_t as_ffi_add_decode_row(int64_t handle, int64_t slot, int64_t seq_slot, int64_t kv_len);
int64_t as_ffi_add_prefill_seq(int64_t handle, int64_t slot, int64_t seq_slot, int64_t tok_off, int64_t tok_len, int64_t kv_len);
int64_t as_ffi_add_logits_row(int64_t handle, int64_t slot, int64_t tok_idx, int64_t temp_milli, int64_t top_p_milli, int64_t top_k, int64_t seed, int64_t abs_pos);
int64_t as_ffi_launch(int64_t handle, int64_t slot);
int64_t as_ffi_wait(int64_t handle, int64_t slot);
int64_t as_ffi_get_sampled(int64_t handle, int64_t slot, int64_t out_idx);
int64_t as_ffi_gpu_mem_used(int64_t handle);
int64_t as_ffi_max_block_deltas(void);
int64_t as_ffi_max_blocks_per_seq(void);

/* GPU-Resident AlienFSM Structured-Output Decoding FFI (0 host syncs per token!) */
int64_t as_ffi_compile_fsm(int64_t handle, const char* schema_json);
void    as_ffi_fsm_release(int64_t handle, int64_t schema_id);
int64_t as_ffi_bind_fsm(int64_t handle, int64_t slot, int64_t seq_slot, int64_t schema_id, int64_t init_state);
int64_t as_ffi_fsm_start_state(int64_t handle, int64_t schema_id);
int64_t as_ffi_fsm_advance_host(int64_t handle, int64_t schema_id, int64_t cur_state, int64_t tok_id);

/* In-Graph Lossless Speculative Decoding Verification FFI (CUDA-Graph captured!) */
int64_t as_ffi_spec_add_draft(int64_t handle, int64_t slot, int64_t draft_tok, int64_t prob_milli);
int64_t as_ffi_spec_get_accepted_cnt(int64_t handle, int64_t slot);
int64_t as_ffi_spec_get_accepted_tok(int64_t handle, int64_t slot, int64_t idx);

/* ============================================================================
 * AlienServe-Scale Additive Multi-GPU Tensor-Parallel C-ABI (v1)
 * Legacy structs and functions above remain byte-for-byte frozen.
 * ============================================================================ */

typedef struct {
    uint32_t struct_size;          /* Must equal sizeof(AsTpConfig) */
    uint32_t abi_version;          /* Must equal AS_TP_ABI_VERSION (1) */
    int32_t  tp_size;              /* Pure-Alien engine: strictly 1 */
    int32_t  transport_mode;       /* AS_TP_TRANSPORT_{AUTO,P2P,HOST,DMA} */
    int32_t  enable_mb_overlap;    /* Tri-state: -1=auto, 0=disabled, 1=enabled */
    int32_t  num_device_ids;       /* 0 = auto [0..tp_size-1], else must equal tp_size */
    int32_t  device_ids[AS_TP_MAX_RANKS];
    int32_t  ar_cutoff_bytes;      /* 0 = default 102400 (Wave 2A empirically calibrated) */
    int32_t  timeout_ms;           /* 0 = env ALIEN_SERVE_TP_TIMEOUT_MS or 5000 ms */
} AsTpConfig;

typedef struct {
    uint32_t struct_size;            /* Caller sets sizeof(AsTpInfo) before call */
    uint32_t abi_version;            /* Filled with AS_TP_ABI_VERSION (1) */
    int32_t  tp_size;
    int32_t  requested_transport;
    int32_t  active_small_transport;
    int32_t  tp_graph_mode;
    int32_t  mb_overlap_enabled;
    int32_t  ar_cutoff_bytes;
    int32_t  p2p_all_pairs;
    int32_t  poisoned;               /* Lock-free atomic read */
    int32_t  last_step_transport;    /* Observed transport of most recent step */
    int32_t  last_step_schedule;     /* AS_TP_SCHED_* of most recent step */
    int64_t  total_gpu_mem_bytes;
} AsTpInfo;

/* Extended multi-GPU creation */
AsEngine* as_engine_create_ex(
    const char*       model_dir,
    float             gpu_mem_util,
    int32_t           max_kv_blocks,
    int32_t           enable_graphs,
    const AsTpConfig* tp_cfg,       /* NULL => TP=1 defaults */
    AsModelInfo*      out_info,
    AsTpInfo*         out_tp_info   /* Optional; if non-NULL, caller sets struct_size */
);

/* Lock-free TP status query (safe during CUDA execution & drain) */
int32_t as_engine_get_tp_info(AsEngine* eng, AsTpInfo* out_tp_info);

/* Quiescent diagnostic: inter-rank parity + non-finite count (-12 unless quiescent) */
int32_t as_engine_verify_tp_parity(
    AsEngine* eng,
    int32_t   num_hidden_rows,
    int32_t   num_logits_rows,
    int32_t*  out_mismatch_bits,
    int32_t*  out_nonfinite_count
);

/* Quiescent diagnostic: verify AWQ dequant for any projection (0=qkv,1=o,2=gate_up,3=down) across all ranks */
float as_engine_verify_awq_proj(
    AsEngine*    eng,
    int32_t      layer_idx,
    int32_t      proj_id,
    const float* ref_fp32,
    int32_t      rows,
    int32_t      cols
);

/* Quiescent diagnostic: production AWQ GEMM dispatch (GEMV / Marlin V4 / dequant+cuBLASLt) for M rows,
 * x_fp32 [M, K_full] -> y_out [M, N_full] (full unsharded TP=1 layout); returns 0 on success. M in [1, 512]. */
int32_t as_engine_verify_awq_gemm(
    AsEngine*    eng,
    int32_t      layer_idx,
    int32_t      proj_id,
    int32_t      M,
    const float* x_fp32,
    float*       y_out
);

/* Additive diagnostic: self-test outcomes; all 0 (not run) while tp_size is fail-closed to 1 */
int32_t as_engine_get_tp_selftest_info(
    AsEngine* eng,
    int32_t*  out_u64_atomic_ok,
    int32_t*  out_peer_dma_qualified,
    int32_t*  out_max_fused_rows
);

/* Additive diagnostic: 1 if the last launched step replayed a CUDA graph, else 0 (-1 on error) */
int32_t as_engine_last_step_used_graph(AsEngine* eng);

/* Additive diagnostic: invoke unified finite-only k_sample_rows directly on synthetic raw BF16 bit patterns
 * [num_rows, vocab_size] for Gate A adversarial sampler certification (returns 0 on success). */
int32_t as_engine_test_sample_rows(
    const uint16_t* logits_bf16_bits,
    int32_t         num_rows,
    int32_t         vocab_size,
    const float*    sample_temp,
    const float*    sample_top_p,
    const int32_t*  sample_top_k,
    const uint64_t* sample_seed,
    const int32_t*  sample_abs_pos,
    int32_t*        out_sampled_tokens
);

/* Clear a retired/preempted/aborted seq_slot from host block-table mirror & decrement phys_ref */
int32_t as_engine_clear_seq_slot(AsEngine* eng, int32_t seq_slot);

/* Flat-int64 FFI helpers for the Pure-Alien (.aln) TP control plane (tp_size 1) */
int64_t as_ffi_create_tp(
    const char* model_dir,
    int64_t     mem_util_milli,
    int64_t     max_kv_blocks,
    int64_t     enable_graphs,
    int64_t     tp_size,
    int64_t     transport_mode,
    int64_t     enable_mb_overlap,
    const char* devices_csv
);
/* field_idx: 0=tp_size, 1=requested_transport, 2=active_small_transport, 3=tp_graph_mode,
 * 4=mb_overlap_enabled, 5=ar_cutoff_bytes, 6=p2p_all_pairs, 7=poisoned,
 * 8=total_gpu_mem_bytes, 9=last_step_transport, 10=last_step_schedule */
int64_t as_ffi_get_tp_info(int64_t handle, int64_t field_idx);
int64_t as_ffi_clear_seq_slot(int64_t handle, int64_t seq_slot);

#ifdef __cplusplus
}
#endif

#endif /* ALIEN_SERVE_CUDA_H */
